mod circuit;
#[allow(dead_code)]
mod constraint;
mod stark;
pub use constraint::{constrain_halo2, BabyBearChip, Halo2State};
pub use stark::build_wrap_circuit as build_wrap_circuit_adapter;

use halo2_base::{
    gates::{
        circuit::{builder::BaseCircuitBuilder, BaseCircuitParams, CircuitBuilderStage},
        flex_gate::MultiPhaseThreadBreakPoints,
    },
    halo2_proofs::{
        dev::MockProver,
        halo2curves::bn256::{Fr, G1Affine},
        plonk::ProvingKey,
    },
    utils::fs::read_params,
};
use p3_baby_bear::BabyBear;
use p3_bn254_fr::Bn254Fr;
use p3_field::extension::BinomialExtensionField;
use snark_verifier_sdk::{gen_pk, gen_snark_shplonk, Snark};
use sp1_recursion_compiler::ir::{Config, DslIr, TracedVec, Witness};
use std::{fmt::Debug, fs::File, path::Path};

fn builder(stage: CircuitBuilderStage, k: usize) -> BaseCircuitBuilder<Fr> {
    BaseCircuitBuilder::from_stage(stage)
        .use_k(k)
        .use_lookup_bits(k - 1)
        .use_instance_columns(1)
}

// the core entry to generate halo2 circuit for sp1 proof
fn populate<
    C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug,
>(
    builder: BaseCircuitBuilder<Fr>,
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
) -> BaseCircuitBuilder<Fr> {
    let mut state = Halo2State {
        builder,
        ..Default::default()
    };
    state.load_witness(witness);

    constrain_halo2(&mut state, operations);

    state.builder
}

fn gen_rng() -> impl rand::Rng + Send {
    use rand::SeedableRng;
    let seed = [0u8; 16];
    rand_xorshift::XorShiftRng::from_seed(seed)
}

/// Executes the prover in testing mode with a circuit definition and witness.
pub fn mock<
    C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug,
>(
    k: usize,
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
) {
    let builder = builder(CircuitBuilderStage::Mock, k);
    let mut builder = populate(builder, operations, witness);

    let public_instances = builder.instances();
    println!("Public instances: {:?}", public_instances);

    builder.calculate_params(Some(20));

    MockProver::run(k as u32, &builder, public_instances)
        .unwrap()
        .assert_satisfied();
}

/// gen pk and other required parameters from stark's constraints
pub fn keygen<
    C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug,
>(
    k: usize,
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
) -> (
    ProvingKey<G1Affine>,
    BaseCircuitParams,
    MultiPhaseThreadBreakPoints,
) {
    let builder = builder(CircuitBuilderStage::Keygen, k);
    let mut builder = populate(builder, operations, witness);
    builder.calculate_params(Some(20));

    let params = read_params(k as u32);
    let break_points;
    // if pk already exists, read break points from file
    let pk = if Path::new("halo2_final.pk").exists() {
        let file = File::open("halo2_final.json").unwrap();
        break_points = serde_json::from_reader(file).unwrap();
        gen_pk(&params, &builder, Some(Path::new("halo2_final.pk")))
    } else {
        let pk = gen_pk(&params, &builder, Some(Path::new("halo2_final.pk")));
        break_points = builder.break_points();
        pk
    };
    let config_params = builder.config_params.clone();

    let file = File::create("halo2_final.json").unwrap();
    serde_json::to_writer(file, &break_points).unwrap();
    (pk, config_params, break_points)
}

/// prove
pub fn prove<
    C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug,
>(
    config_params: BaseCircuitParams,
    break_points: MultiPhaseThreadBreakPoints,
    pk: &ProvingKey<G1Affine>,
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
) -> Snark {
    let k = config_params.k;
    let builder = builder(CircuitBuilderStage::Prover, k)
        .use_params(config_params)
        .use_break_points(break_points);
    let builder = populate(builder, operations, witness);

    let params = read_params(k as u32);
    let mut rng = gen_rng();
    gen_snark_shplonk(&params, pk, builder, &mut rng, None::<&str>)
        .expect("gen_snark_shplonk: should be OK")
}
