use sp1_sdk::{utils, HashableKey};
use sp1_prover::SP1Prover;
use sp1_halo2_wrap::{mock, build_wrap_circuit_adapter};
use sp1_recursion_compiler::ir::Witness;
use sp1_recursion_circuit::witness::Witnessable;

use std::fs::File;
use std::io::Read;

fn main() {
    utils::setup_logger();

    tracing::info!("read proof");
    let mut file = File::open("proof-with-pis.bin").unwrap();
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes).unwrap();

    let wrapped_bn254_proof = bincode::deserialize(&bytes).unwrap();

    file = File::open("riscv32im-succinct-zkvm-elf").unwrap();
    let mut elf = Vec::new();
    file.read_to_end(&mut elf).unwrap();    
    let prover : SP1Prover = SP1Prover::new();

    tracing::info!("setup elf");
    let (_, vk) = prover.setup(&elf);

    tracing::info!("verify wrap bn254");
    prover.verify_wrap_bn254(&wrapped_bn254_proof, &vk).unwrap();    

    tracing::info!("checking vkey hash babybear");
    let vk_digest_babybear = wrapped_bn254_proof.sp1_vkey_digest_babybear();
    assert_eq!(vk_digest_babybear, vk.hash_babybear());

    tracing::info!("checking vkey hash bn254");
    let vk_digest_bn254 = wrapped_bn254_proof.sp1_vkey_digest_bn254();
    assert_eq!(vk_digest_bn254, vk.hash_bn254());

    tracing::info!("init witness");
    let mut witness = Witness::default();
    let vkey_digest = wrapped_bn254_proof.sp1_vkey_digest_bn254();
    let commited_values_digest = wrapped_bn254_proof.sp1_commited_values_digest_bn254();
    let proof = wrapped_bn254_proof.proof;
    proof.write(&mut witness);
    let (_, wrap_vk) = prover.wrap_keys();

    tracing::info!("build operations");
    let operations = build_wrap_circuit_adapter(wrap_vk, proof);
    witness.write_commited_values_digest(commited_values_digest);
    witness.write_vkey_hash(vkey_digest);

    tracing::info!("run halo2 bn254 mock prover");
    mock(22, operations.clone(), witness.clone());
    tracing::info!("congratulations, mock done!");
}