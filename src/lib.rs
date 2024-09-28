mod circuit;
mod constraint;
mod stark;

pub use circuit::{BaseCircuit, BaseCircuitParams};
pub use constraint::BabyBearChip;
pub use stark::build_wrap_circuit as build_wrap_circuit_adapter;

use halo2_base::{
    halo2_proofs::{
        dev::MockProver,
        halo2curves::bn256::G1Affine,
        plonk::{Circuit, ProvingKey},
    },
    utils::fs::read_params,
};
use p3_baby_bear::BabyBear;
use p3_bn254_fr::Bn254Fr;
use p3_field::extension::BinomialExtensionField;
use snark_verifier_sdk::{gen_pk, gen_snark_shplonk, CircuitExt, Snark};
use sp1_recursion_compiler::ir::{Config, DslIr, TracedVec, Witness};
use std::{fmt::Debug, path::Path};

fn gen_rng() -> impl rand::Rng + Send {
    use rand::SeedableRng;
    let seed = [0u8; 16];
    rand_xorshift::XorShiftRng::from_seed(seed)
}

/// The core entry to generate halo2 circuit for sp1 proof
fn setup<C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug>(
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
    public_inputs: &[BabyBear],
) -> BaseCircuit<C> {
    // TODO: get from JSON
    let config_params = BaseCircuitParams {
        degree: 22,
        num_fixed: 2,
        num_advice: vec![50],
        num_lookup_advice: vec![10],
        lookup_bits: 21,
    };

    BaseCircuit::new(operations)
        .with_params(config_params)
        .with_witness(witness)
        .with_instances(public_inputs)
}

/// Executes the prover in testing mode with a circuit definition and witness.
pub fn mock<
    C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug,
>(
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
    public_inputs: &[BabyBear],
) {
    let base_circuit = setup(operations, witness, public_inputs);
    let instances = base_circuit.instances();
    MockProver::run(
        base_circuit.params().degree as u32,
        &base_circuit,
        instances,
    )
    .unwrap()
    .assert_satisfied();
}

/// Gen pk and other required parameters from stark's constraints
pub fn keygen<
    C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug,
>(
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
) -> ProvingKey<G1Affine> {
    let base_circuit = setup(operations, witness, &[]);
    let kzg_params = read_params(base_circuit.params().degree as u32);
    gen_pk(
        &kzg_params,
        &base_circuit,
        Some(Path::new("halo2_final.pk")),
    )
}

/// prove
pub fn prove<
    C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug,
>(
    pk: &ProvingKey<G1Affine>,
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
    public_inputs: &[BabyBear],
) -> Snark {
    let base_circuit = setup(operations, witness, public_inputs);
    let kzg_params = read_params(base_circuit.params().degree as u32);
    let mut rng = gen_rng();
    gen_snark_shplonk(&kzg_params, pk, base_circuit, &mut rng, None::<&str>)
        .expect("gen_snark_shplonk: should be OK")
}
