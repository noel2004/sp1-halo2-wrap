use sp1_halo2_wrap::{BaseConfigParams, Prover as Halo2Prover};
use sp1_prover::SP1Prover;
use sp1_sdk::{utils, SP1ProofWithPublicValues};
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

fn gen_rng() -> impl rand::Rng + Send {
    use rand::SeedableRng;
    let seed = [0u8; 16];
    rand_xorshift::XorShiftRng::from_seed(seed)
}

fn main() {
    utils::setup_logger();
    let args = Args::parse();

    tracing::info!("read elf");
    let mut file = File::open("riscv32im-succinct-zkvm-elf").unwrap();
    let mut elf = Vec::new();
    file.read_to_end(&mut elf).unwrap();
    // import: sp1 would load predefined vk map if this flag has been set
    // and not accept our vk (changed since being hacked) even embedded in snark
    std::env::set_var("VERIFY_VK", "false");
    let sp1_prover: SP1Prover = SP1Prover::new();
    assert!(!sp1_prover.vk_verification);

    tracing::info!("setup elf");
    let (_, vk) = sp1_prover.setup(&elf);

    let halo2_prover = File::open("setup.json")
        .and_then(|f| serde_json::from_reader::<_, BaseConfigParams>(f).map_err(|e| e.into()))
        .inspect(|param| tracing::info!("load stored param with k = {}", param.k))
        .map(|param| Halo2Prover::new(param, None))
        .unwrap_or_else(|_| Halo2Prover::new_test(24));

    tracing::info!("read proof");
    let sp1_proof_path = "proof-with-pis.bin";
    let wrapped_bn254_proof = if !args.preprocess {
        let mut bytes = Vec::new();
        File::open("proof-with-pis.bin")
            .unwrap()
            .read_to_end(&mut bytes)
            .unwrap();
        bincode::deserialize(&bytes).unwrap()
    } else {
        halo2_prover
            .preprocess(
                &sp1_prover,
                &vk,
                SP1ProofWithPublicValues::load(sp1_proof_path).unwrap(),
            )
            .unwrap()
    };

    bincode::serialize_into(
        File::create("proof-processed.bin").expect("failed to open file"),
        &wrapped_bn254_proof,
    )
    .expect("saving proof failed");

    halo2_prover.mock(&wrapped_bn254_proof);

    if args.prove {
        use halo2_base::halo2_proofs::SerdeFormat;
        let mut rng = gen_rng();
        tracing::info!("start proving");
        let snark = halo2_prover
            .prove(None, &mut rng, &wrapped_bn254_proof)
            .unwrap();

        let mut fd = File::create("sp1.vk").unwrap();
        halo2_prover
            .get_vk()
            .expect("has prove succefully")
            .write(&mut fd, SerdeFormat::Processed)
            .unwrap();
        tracing::info!("dumped vk as sp1.vk (format: Processed)");

        let mut fd = File::create("snark_proof.json").unwrap();
        serde_json::to_writer(&mut fd, &snark).unwrap();
    }
}
