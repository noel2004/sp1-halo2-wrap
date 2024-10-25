use p3_field::{AbstractField, PrimeField32};
use sp1_halo2_wrap::{
    build_wrap_circuit_adapter, builder_param, keygen as snark_keygen, mock, prove as snark_prove,
};
use sp1_prover::{utils as prover_utils, SP1CoreProof, SP1CoreProofData, SP1Prover};
use sp1_recursion_circuit::witness::Witnessable;
use sp1_recursion_compiler::ir::Witness;
use sp1_recursion_core::air::RecursionPublicValues;
use sp1_sdk::{utils, HashableKey, SP1ProofWithPublicValues};
use sp1_stark::MachineProver;

use std::borrow::Borrow;
use std::fs::File;
use std::io::Read;

use clap::Parser;
/// Simple args
#[derive(Parser, Debug)]
#[command(version)]
struct Args {
    #[arg(long)]
    preprocess: bool,
    #[arg(long)]
    prove: bool,
    #[arg(long)]
    evm_verifier: bool,
}

fn main() {
    utils::setup_logger();
    let args = Args::parse();

    tracing::info!("read proof");
    let mut file = File::open("proof-with-pis.bin").unwrap();
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes).unwrap();

    file = File::open("riscv32im-succinct-zkvm-elf").unwrap();
    let mut elf = Vec::new();
    file.read_to_end(&mut elf).unwrap();
    // import: sp1 would load predefined vk map if this flag has been set
    // and not accept our vk (changed since being hacked) even embedded in snark
    std::env::set_var("VERIFY_VK", "false");
    let mut prover: SP1Prover = SP1Prover::new();

    prover.vk_verification = false;

    tracing::info!("setup elf");
    let (_, vk) = prover.setup(&elf);

    let wrapped_bn254_proof = if !args.preprocess {
        bincode::deserialize(&bytes).unwrap()
    } else {
        let sp1_proof: SP1ProofWithPublicValues = bincode::deserialize(&bytes).unwrap();
        tracing::info!("detect sp1 proof {}", sp1_proof.sp1_version);
        // disassemble the proof
        let stdin = sp1_proof.stdin;
        let public_values = sp1_proof.public_values;
        let proof = sp1_proof.proof;

        let compressed_proof = match proof {
            sp1_sdk::SP1Proof::Compressed(proof) => proof.as_ref().clone(),
            sp1_sdk::SP1Proof::Core(proof) => {
                tracing::info!("compress sp1 core proof");
                let rewrap_core_proof = SP1CoreProof {
                    proof: SP1CoreProofData(proof),
                    stdin,
                    public_values,
                    cycles: 0, // should not be used ...
                };
                prover
                    .compress(&vk, rewrap_core_proof, Vec::new(), Default::default())
                    .unwrap()
            }
            _ => panic!("unexpected proof type"),
        };

        tracing::info!("verify compressed proof");
        prover.verify_compressed(&compressed_proof, &vk).unwrap();

        tracing::info!("shrink");
        let shrink_proof = prover.shrink(compressed_proof, Default::default()).unwrap();

        tracing::info!("verify shrink");
        prover.verify_shrink(&shrink_proof, &vk).unwrap();

        tracing::info!("wrap bn254");
        prover.wrap_bn254(shrink_proof, Default::default()).unwrap()
    };

    bincode::serialize_into(
        File::create("proof-processed.bin").expect("failed to open file"),
        &wrapped_bn254_proof,
    )
    .expect("saving proof failed");

    tracing::info!("verify wrap bn254");
    if prover.wrap_vk.get().is_none() {
        prover.wrap_vk.set(wrapped_bn254_proof.vk.clone()).unwrap();
    }
    prover.verify_wrap_bn254(&wrapped_bn254_proof, &vk).unwrap();

    let pv: &RecursionPublicValues<_> = wrapped_bn254_proof.proof.public_values.as_slice().borrow();

    tracing::info!("checking vkey hash babybear");
    assert_eq!(pv.sp1_vk_digest, vk.hash_babybear());

    tracing::info!("checking vkey hash bn254");
    let vk_digest_bn254 = prover_utils::babybears_to_bn254(&pv.sp1_vk_digest);
    assert_eq!(vk_digest_bn254, vk.hash_bn254());

    tracing::info!("init witness");
    let mut witness = Witness::default();
    // must prepare vars for pv/vk first
    let wrap_vk = wrapped_bn254_proof.vk;
    let vkey_digest = vk.hash_bn254();
    let committed_values_digest_bytes = prover_utils::words_to_bytes(&pv.committed_value_digest);
    let committed_values_digest_bytes: Vec<_> = committed_values_digest_bytes
        .into_iter()
        .map(|f| f.as_canonical_u32())
        .collect();

    let proof = wrapped_bn254_proof.proof;
    proof.write(&mut witness);
    // this is the index of var which pv starting being written into
    tracing::info!(
        "var index to pv digest {} after witness proof",
        witness.vars.len()
    );

    for bv in committed_values_digest_bytes.iter() {
        // note the commited_values_digest in Witness is useless
        witness.write_committed_values_digest(p3_bn254_fr::Bn254Fr::from_canonical_u32(*bv));
    }
    witness.write_vkey_hash(vkey_digest);

    tracing::info!("build operations");
    let operations = build_wrap_circuit_adapter(
        &wrap_vk,
        proof,
        prover.wrap_prover.machine().contains_global_bus(),
    );
    builder_param(24, Some("setup.json")).apply();

    tracing::info!("run halo2 bn254 mock prover");
    mock(
        operations.clone(),
        witness.clone(),
        &committed_values_digest_bytes,
    );
    tracing::info!("congratulations, mock done!");

    if args.prove {
        use halo2_base::halo2_proofs::SerdeFormat;

        tracing::info!("start proving");
        let pk = snark_keygen(operations.clone(), witness.clone());

        let mut fd = File::create("sp1.vk").unwrap();
        pk.get_vk().write(&mut fd, SerdeFormat::Processed).unwrap();
        tracing::info!("dumped vk as sp1.vk (format: Processed)");

        let snark = snark_prove(&pk, operations, witness, &committed_values_digest_bytes);

        let mut fd = File::create("snark_proof.json").unwrap();
        serde_json::to_writer(&mut fd, &snark).unwrap();
    }
}
