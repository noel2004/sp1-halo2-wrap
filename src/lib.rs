mod circuit;
mod constraint;
mod stark;

pub use circuit::{BaseCircuit, BaseConfigParams};
pub use constraint::{constrain_halo2, Halo2State};
pub use stark::build_wrap_circuit as build_wrap_circuit_adapter;

use halo2_base::{
    halo2_proofs::{
        dev::MockProver,
        halo2curves::bn256::{Bn256, G1Affine},
        plonk::{Circuit, Error, ProvingKey, VerifyingKey},
        poly::kzg::commitment::ParamsKZG,
    },
    utils::fs::read_params,
};
use p3_baby_bear::BabyBear;
use p3_bn254_fr::Bn254Fr;
use p3_field::{extension::BinomialExtensionField, AbstractField, PrimeField32};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use snark_verifier_sdk::{gen_pk, gen_snark_shplonk, CircuitExt, Snark};
use sp1_prover::{
    utils as prover_utils, SP1CoreProof, SP1CoreProofData, SP1Prover, SP1RecursionProverError,
    SP1VerifyingKey,
};
use sp1_recursion_circuit::witness::Witnessable;
use sp1_recursion_compiler::{
    config::OuterConfig,
    ir::{Config, DslIr, TracedVec, Witness},
};
use sp1_recursion_core::air::RecursionPublicValues;
use sp1_sdk::{HashableKey, SP1ProofWithPublicValues};
use sp1_stark::{Dom, ShardProof, StarkVerifyingKey};
use std::{borrow::Borrow, cell::OnceCell, fmt::Debug, fs::File, path::Path};

/// The preset config for wrap bn254 sp1 proof (Bn254 represent of Babyear)
pub type OuterSC = sp1_recursion_core::stark::BabyBearPoseidon2Outer;

/// The preset config in sp1 for outer backend
pub type OuterC = OuterConfig;

/// Have to re-induce SP1ReduceProof
#[derive(Serialize, Deserialize, Clone)]
#[serde(bound(serialize = "ShardProof<OuterSC>: Serialize, Dom<OuterSC>: Serialize"))]
#[serde(bound(
    deserialize = "ShardProof<OuterSC>: Deserialize<'de>, Dom<OuterSC>: DeserializeOwned"
))]
pub struct SP1ReduceProof {
    /// The compress verifying key associated with the proof.
    pub vk: StarkVerifyingKey<OuterSC>,
    /// The shard proof representing the compressed proof.
    pub proof: ShardProof<OuterSC>,
}

/// Helper struct to make using of exported APIs more convenient
pub struct Prover {
    halo2_config: BaseConfigParams,
    zkvm_digest: Option<Bn254Fr>, // this is digest of zkvm, passed along with pv in recursion circuits

    with_global_bus: OnceCell<bool>, // would be set if we have handled a compressed proof, or false default
    operations: OnceCell<TracedVec<DslIr<OuterC>>>,
    pk: OnceCell<ProvingKey<G1Affine>>,
}

impl Prover {
    /// create a prover
    pub fn new(param: BaseConfigParams, zkvm_digest: Option<Bn254Fr>) -> Self {
        Self {
            halo2_config: param,
            zkvm_digest,
            with_global_bus: OnceCell::new(),
            operations: OnceCell::new(),
            pk: OnceCell::new(),
        }
    }

    /// create a test prover to decide suitable config params with specify k
    pub fn new_test(k: usize) -> Self {
        Self {
            halo2_config: builder_param(k, None).setup_for_test(),
            zkvm_digest: None,
            with_global_bus: OnceCell::new(),
            operations: OnceCell::new(),
            pk: OnceCell::new(),
        }
    }

    pub fn attath_pk(self, pk: ProvingKey<G1Affine>) -> Result<Self, ProvingKey<G1Affine>> {
        self.pk.set(pk)?;
        Ok(self)
    }

    pub fn config(&self) -> &BaseConfigParams {
        &self.halo2_config
    }

    /// get vk
    pub fn get_vk(&self) -> Option<VerifyingKey<G1Affine>> {
        self.pk.get().map(|pk| pk.get_vk().clone())
    }

    fn gen_witness_and_pv(&self, sp1_proof: &ShardProof<OuterSC>) -> (Witness<OuterC>, Vec<u32>) {
        tracing::info!("init witness");
        let mut witness = Witness::default();

        // first write the whole proof
        sp1_proof.write(&mut witness);

        // this is the index of var which pv starting being written into
        tracing::debug!(
            "var index to pv digest {} after witness proof",
            witness.vars.len()
        );

        // then pv and vk
        let pv: &RecursionPublicValues<_> = sp1_proof.public_values.as_slice().borrow();
        //let vkey_digest = wrap_vk.hash_bn254();
        let vk_digest_bn254 = prover_utils::babybears_to_bn254(&pv.sp1_vk_digest);
        let committed_values_digest_bytes =
            prover_utils::words_to_bytes(&pv.committed_value_digest);
        let committed_values_digest_bytes: Vec<_> = committed_values_digest_bytes
            .into_iter()
            .map(|f| f.as_canonical_u32())
            .collect();

        for bv in committed_values_digest_bytes.iter() {
            // note the commited_values_digest in Witness is useless
            witness.write_committed_values_digest(p3_bn254_fr::Bn254Fr::from_canonical_u32(*bv));
        }

        // sanity check
        if let Some(digest) = self.zkvm_digest {
            assert_eq!(digest, vk_digest_bn254)
        } else {
            tracing::warn!("write vk digest {:?} without verify", vk_digest_bn254);
        }

        witness.write_vkey_hash(vk_digest_bn254);
        (witness, committed_values_digest_bytes)
    }

    fn setup_state(&self, sp1_proof: &SP1ReduceProof) -> Halo2State<OuterC> {
        let SP1ReduceProof { vk, proof } = sp1_proof;
        let with_global_bus = *self.with_global_bus.get_or_init(|| false);
        let operations = self
            .operations
            .get_or_init(|| build_wrap_circuit_adapter(vk, proof.clone(), with_global_bus))
            .clone();
        Halo2State {
            operations,
            ..Default::default()
        }
    }

    /// preprocess the compressed proof
    pub fn preprocess(
        &self,
        prover: &SP1Prover, //upstream prover
        vk: &SP1VerifyingKey,
        sp1_proof: SP1ProofWithPublicValues,
    ) -> Result<SP1ReduceProof, SP1RecursionProverError> {
        if let Some(zkvm_digest) = &self.zkvm_digest {
            tracing::info!("checking vkey hash");
            assert_eq!(*zkvm_digest, vk.hash_bn254());
        }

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
                    .compress(vk, rewrap_core_proof, Vec::new(), Default::default())
                    .unwrap()
            }
            _ => panic!("unexpected proof type"),
        };

        tracing::info!("verify compressed proof");
        prover.verify_compressed(&compressed_proof, vk).unwrap();

        tracing::info!("shrink");
        let shrink_proof = prover.shrink(compressed_proof, Default::default())?;

        tracing::info!("verify shrink");
        prover.verify_shrink(&shrink_proof, vk).unwrap();

        tracing::info!("wrap bn254");
        let wrap_proof = prover.wrap_bn254(shrink_proof, Default::default())?;

        Ok(SP1ReduceProof {
            vk: wrap_proof.vk,
            proof: wrap_proof.proof,
        })
    }

    /// run test progress and decide the circuit's param using a sp1 proof
    pub fn test_param(&mut self, sp1_proof: &SP1ReduceProof) -> Result<(), Error> {
        if !self.halo2_config.test_only {
            tracing::warn!("test flag not test, param test would be skipped");
            return Ok(());
        }

        let mut state = self.setup_state(sp1_proof);
        let (witness, _) = self.gen_witness_and_pv(&sp1_proof.proof);
        state.load_witness(witness);

        let test_circuit = BaseCircuit::new(state).with_params(self.halo2_config.clone());

        let ret = MockProver::run(
            test_circuit.params().k as u32,
            &test_circuit,
            test_circuit.instances(),
        );

        // expected to fail while synthesis
        assert!(ret.is_err());

        let config_params = BaseConfigParams::load().unwrap();
        println!("{}", serde_json::to_string_pretty(&config_params).unwrap());

        tracing::info!("update prover's config with tested param");
        self.halo2_config = config_params;
        Ok(())
    }

    /// run a mock prove
    pub fn mock(&self, sp1_proof: &SP1ReduceProof) {
        let mut state = self.setup_state(sp1_proof);
        let (witness, pv) = self.gen_witness_and_pv(&sp1_proof.proof);
        state.load_witness(witness);

        tracing::info!("run halo2 bn254 mock prover");
        let base_circuit = BaseCircuit::new(state)
            .with_params(self.halo2_config.clone())
            .with_instances(&pv);
        let instances = base_circuit.instances();
        MockProver::run(base_circuit.params().k as u32, &base_circuit, instances)
            .unwrap()
            .assert_satisfied();
        tracing::info!("congratulations, mock done!");
    }

    fn prove_impl(
        &self,
        kzg_params: &ParamsKZG<Bn256>,
        mut rng: impl rand::Rng + Send,
        sp1_proof: &SP1ReduceProof,
    ) -> Result<Snark, Error> {
        let mut state = self.setup_state(sp1_proof);
        let (witness, pv) = self.gen_witness_and_pv(&sp1_proof.proof);
        state.load_witness(witness);

        let base_circuit = BaseCircuit::new(state)
            .with_params(self.halo2_config.clone())
            .with_instances(&pv);

        let pk = self.pk.get_or_init(|| {
            let pk_file = Path::new("halo2_final.pk");
            gen_pk(kzg_params, &base_circuit, Some(pk_file))
        });

        gen_snark_shplonk(kzg_params, pk, base_circuit, &mut rng, None::<&str>)
    }

    /// run a prove
    pub fn prove(
        &self,
        kzg_params: Option<&ParamsKZG<Bn256>>,
        rng: impl rand::Rng + Send,
        sp1_proof: &SP1ReduceProof,
    ) -> Result<Snark, Error> {
        if let Some(params) = kzg_params {
            self.prove_impl(params, rng, sp1_proof)
        } else {
            self.prove_impl(&read_params(self.halo2_config.k as u32), rng, sp1_proof)
        }
    }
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
    kzg_params: Option<ParamsKZG<Bn256>>,
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
) -> ProvingKey<G1Affine> {
    let base_circuit = setup(operations, witness, None);
    let kzg_params = kzg_params.unwrap_or_else(|| read_params(base_circuit.params().k as u32));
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
    kzg_params: Option<ParamsKZG<Bn256>>,
    mut rng: impl rand::Rng + Send,
    operations: TracedVec<DslIr<C>>,
    witness: Witness<C>,
    public_inputs: &[u32],
) -> Snark {
    let base_circuit = setup(operations, witness, Some(public_inputs));
    let kzg_params = kzg_params.unwrap_or_else(|| read_params(base_circuit.params().k as u32));
    gen_snark_shplonk(&kzg_params, pk, base_circuit, &mut rng, None::<&str>)
        .expect("gen_snark_shplonk: should be OK")
}
