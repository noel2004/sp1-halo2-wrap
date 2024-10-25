mod circuit;
mod constraint;
mod stark;

use circuit::{BaseCircuit, BaseConfigParams};
pub use constraint::{constrain_halo2, Halo2State};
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
use std::{fmt::Debug, fs::File, path::Path};

fn gen_rng() -> impl rand::Rng + Send {
    use rand::SeedableRng;
    let seed = [0u8; 16];
    rand_xorshift::XorShiftRng::from_seed(seed)
}

pub fn builder_param(k: usize, path: Option<&str>) -> BaseConfigParams {
    // read from file
    if let Some(path) = path {
        if let Ok(f) = File::open(path) {
            if let Ok(param) = serde_json::from_reader::<_, BaseConfigParams>(f) {
                if param.k == k {
                    return param;
                }
                tracing::warn!(
                    "unmatched k for stored params: expect {} but we have {}",
                    k,
                    param.k
                );
            }
        }
    }

    BaseConfigParams::default()
        .use_k(k)
        .use_lookup_bits(if k < 24 { k - 1 } else { k - 2 }) // no too many reasons, just more compatible with some other circuits' setups
}

/// The core entry to generate halo2 circuit for sp1 proof
fn setup<C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug>(
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
    public_inputs: Option<&[u32]>,
) -> BaseCircuit<C> {
    let config_params = BaseConfigParams::load().unwrap();
    if config_params.num_advice_per_phase.is_empty() {
        tracing::info!("uninited param, start testing for suitable params");

        let test_params = config_params.setup_for_test();

        let mut state = Halo2State {
            operations: operations.clone(),
            ..Default::default()
        };
        state.load_witness(witness.clone());

        let test_circuit = BaseCircuit::new(state).with_params(test_params);

        let ret = MockProver::run(
            test_circuit.params().k as u32,
            &test_circuit,
            test_circuit.instances(),
        );

        // expected to fail while synthesis
        assert!(ret.is_err());
    }

    let config_params = BaseConfigParams::load().unwrap();
    println!("{}", serde_json::to_string_pretty(&config_params).unwrap());

    let mut state = Halo2State {
        operations,
        ..Default::default()
    };
    state.load_witness(witness);

    let circuit = BaseCircuit::new(state).with_params(config_params);

    if let Some(pi) = public_inputs {
        circuit.with_instances(pi)
    } else {
        circuit
    }
}

/// Executes the prover in testing mode with a circuit definition and witness.
pub fn mock<
    C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug,
>(
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
    public_inputs: &[u32],
) {
    let base_circuit = setup(operations, witness, Some(public_inputs));
    let instances = base_circuit.instances();
    MockProver::run(base_circuit.params().k as u32, &base_circuit, instances)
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
    let base_circuit = setup(operations, witness, None);
    let kzg_params = read_params(base_circuit.params().k as u32);
    let pk_file = Path::new("halo2_final.pk");
    let pk = gen_pk(&kzg_params, &base_circuit, Some(pk_file));

    // move the file so to avoiding unexpected use of a pk file stored before
    std::fs::rename(pk_file, Path::new("halo2_final_bak.pk")).unwrap();
    pk
}

/// prove
pub fn prove<
    C: Config<N = Bn254Fr, F = BabyBear, EF = BinomialExtensionField<BabyBear, 4>> + Debug,
>(
    pk: &ProvingKey<G1Affine>,
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
    public_inputs: &[u32],
) -> Snark {
    let base_circuit = setup(operations, witness, Some(public_inputs));
    let kzg_params = read_params(base_circuit.params().k as u32);
    let mut rng = gen_rng();
    gen_snark_shplonk(
        &kzg_params,
        pk,
        base_circuit,
        &mut rng,
        Some(Path::new("snark_proof")),
    )
    .expect("gen_snark_shplonk: should be OK")
}
