use halo2_base::{
    gates::GateInstructions,
    halo2_proofs::{
        circuit::{Layouter, SimpleFloorPlanner, Value},
        halo2curves::bn256::Fr,
        plonk::{Circuit, ConstraintSystem, Error as PlonkError},
    },
    AssignedValue, Context, ContextParams,
    QuantumCell::Existing,
};
use itertools::Itertools;
use p3_baby_bear::BabyBear;
use p3_bn254_fr::Bn254Fr;
use p3_field::PrimeField64;
use snark_verifier::util::arithmetic::PrimeField as _;
use snark_verifier_sdk::CircuitExt;
use sp1_recursion_compiler::ir::{Config as IrConfig, DslIr, TracedVec, Witness};
use std::{collections::HashMap, sync::Arc};

mod config;
pub use config::{BaseCircuitParams, BaseConfig};

mod util;
use util::convert_fr;

use crate::{
    constraint::{AssignedBabyBearExt4, BabyBearExt4, BabyBearExt4Chip},
    BabyBearChip,
};

pub struct BaseCircuit<C: IrConfig> {
    pub config_params: BaseCircuitParams,
    pub operations: TracedVec<DslIr<C>>,
    pub vars: HashMap<u32, Fr>,
    pub felts: HashMap<u32, C::F>,
    pub exts: HashMap<u32, C::EF>,
    pub instances: Vec<Vec<Fr>>,
}

impl<C: IrConfig> BaseCircuit<C> {
    pub fn new(operations: TracedVec<DslIr<C>>) -> Self {
        Self {
            config_params: Default::default(),
            operations,
            vars: HashMap::new(),
            felts: HashMap::new(),
            exts: HashMap::new(),
            instances: vec![],
        }
    }

    pub fn with_params(mut self, config_params: BaseCircuitParams) -> Self {
        self.config_params = config_params;
        self
    }

    pub fn with_witness(mut self, witness: Witness<C>) -> Self {
        for (i, x) in witness.vars.iter().enumerate() {
            self.vars.insert(i as u32, convert_fr(x));
        }
        for (i, x) in witness.felts.into_iter().enumerate() {
            self.felts.insert(i as u32, x);
        }
        for (i, x) in witness.exts.into_iter().enumerate() {
            self.exts.insert(i as u32, x);
        }
        self
    }

    pub fn with_instances(mut self, public_inputs: &[BabyBear]) -> Self {
        self.instances = vec![public_inputs
            .iter()
            .map(|b| Fr::from(PrimeField64::as_canonical_u64(b)))
            .collect::<Vec<Fr>>()];
        self
    }
}

impl<C> Circuit<Fr> for BaseCircuit<C>
where
    C: IrConfig<N = Bn254Fr, F = BabyBear, EF = BabyBearExt4> + std::fmt::Debug,
{
    type Config = BaseConfig<Fr>;
    type FloorPlanner = SimpleFloorPlanner;
    type Params = BaseCircuitParams;

    fn without_witnesses(&self) -> Self {
        unimplemented!()
    }

    fn params(&self) -> Self::Params {
        self.config_params.clone()
    }

    fn configure_with_params(
        meta: &mut ConstraintSystem<Fr>,
        params: Self::Params,
    ) -> Self::Config {
        Self::Config::configure(meta, params)
    }

    fn configure(_meta: &mut ConstraintSystem<Fr>) -> Self::Config {
        unreachable!("use configure_with_params")
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fr>,
    ) -> Result<(), PlonkError> {
        config.initialize(&mut layouter)?;

        let mut first_pass = halo2_base::SKIP_FIRST_PASS;

        let (vkey_hash, committed_values) = layouter.assign_region(
            || "BaseCircuit",
            |region| -> Result<(Option<AssignedValue<Fr>>, Vec<AssignedValue<Fr>>), PlonkError> {
                // skip first pass.
                if first_pass {
                    first_pass = false;
                    return Ok((None, vec![]));
                }

                // cache variables, field elements and field extensions.
                let mut vars = HashMap::new();
                let mut felts = HashMap::new();
                let mut exts = HashMap::new();

                // eventually return the vkey hash and publicly committed values.
                let mut vkey_hash = None;
                let mut committed_values = Vec::new();

                // initialise context and the non-native field arithmetic chips.
                let mut ctx = Context::new(
                    region,
                    ContextParams {
                        max_rows: config.gate().max_rows,
                        num_context_ids: 1,
                        fixed_columns: config.gate().constants.clone(),
                    },
                );
                let range = Arc::new(config.range().clone());
                let f_chip = Arc::new(BabyBearChip::new(range));
                let ext_chip = BabyBearExt4Chip::new(Arc::clone(&f_chip));

                // iterate through intermediate instruction sets.
                for instruction in self.operations.vec.iter() {
                    match instruction {
                        DslIr::ImmV(a, b) => {
                            let x = f_chip.gate().load_constant(&mut ctx, convert_fr(b));
                            vars.insert(a.0, x);
                        }
                        DslIr::ImmF(a, b) => {
                            let x = f_chip.load_constant(&mut ctx, *b);
                            felts.insert(a.0, x);
                        }
                        DslIr::ImmE(a, b) => {
                            let x = ext_chip.load_constant(&mut ctx, *b);
                            exts.insert(a.0, x);
                        }
                        DslIr::AddV(a, b, c) => {
                            let x = f_chip.gate().add(
                                &mut ctx,
                                Existing(vars[&b.0]),
                                Existing(vars[&c.0]),
                            );
                            vars.insert(a.0, x);
                        }
                        DslIr::AddVI(a, b, c) => {
                            let tmp = f_chip.gate().load_constant(&mut ctx, convert_fr(c));
                            let x =
                                f_chip
                                    .gate()
                                    .add(&mut ctx, Existing(vars[&b.0]), Existing(tmp));
                            vars.insert(a.0, x);
                        }
                        DslIr::AddF(a, b, c) => {
                            let x = f_chip.add(&mut ctx, felts[&b.0], felts[&c.0]);
                            felts.insert(a.0, x);
                        }
                        DslIr::AddFI(a, b, c) => {
                            let tmp = f_chip.load_constant(&mut ctx, *c);
                            let x = f_chip.add(&mut ctx, felts[&b.0], tmp);
                            felts.insert(a.0, x);
                        }
                        DslIr::AddE(a, b, c) => {
                            let x = ext_chip.add(&mut ctx, exts[&b.0], exts[&c.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::AddEF(a, b, c) => {
                            let mut x = exts[&b.0];
                            x.0[0] = f_chip.add(&mut ctx, x.0[0], felts[&c.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::AddEFI(a, b, c) => {
                            let tmp = f_chip.load_constant(&mut ctx, *c);
                            let mut x = exts[&b.0];
                            x.0[0] = f_chip.add(&mut ctx, x.0[0], tmp);
                            exts.insert(a.0, x);
                        }
                        DslIr::AddEI(a, b, c) => {
                            let tmp = ext_chip.load_constant(&mut ctx, *c);
                            let x = ext_chip.add(&mut ctx, exts[&b.0], tmp);
                            exts.insert(a.0, x);
                        }
                        DslIr::AddEFFI(a, b, c) => {
                            let mut x = ext_chip.load_constant(&mut ctx, *c);
                            x.0[0] = f_chip.add(&mut ctx, x.0[0], felts[&b.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::SubV(a, b, c) => {
                            let x = f_chip.gate().sub(
                                &mut ctx,
                                Existing(vars[&b.0]),
                                Existing(vars[&c.0]),
                            );
                            vars.insert(a.0, x);
                        }
                        DslIr::SubF(a, b, c) => {
                            let x = f_chip.sub(&mut ctx, felts[&b.0], felts[&c.0]);
                            felts.insert(a.0, x);
                        }
                        DslIr::SubFI(a, b, c) => {
                            let tmp = f_chip.load_constant(&mut ctx, *c);
                            let x = f_chip.sub(&mut ctx, felts[&b.0], tmp);
                            felts.insert(a.0, x);
                        }
                        DslIr::SubE(a, b, c) => {
                            let x = ext_chip.sub(&mut ctx, exts[&b.0], exts[&c.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::SubEF(a, b, c) => {
                            let mut x = exts[&b.0];
                            x.0[0] = f_chip.sub(&mut ctx, x.0[0], felts[&c.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::SubEI(a, b, c) => {
                            let tmp = ext_chip.load_constant(&mut ctx, *c);
                            let x = ext_chip.sub(&mut ctx, exts[&b.0], tmp);
                            exts.insert(a.0, x);
                        }
                        DslIr::SubEIN(a, b, c) => {
                            let tmp = ext_chip.load_constant(&mut ctx, *b);
                            let x = ext_chip.sub(&mut ctx, tmp, exts[&c.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::MulV(a, b, c) => {
                            let x = f_chip.gate().mul(
                                &mut ctx,
                                Existing(vars[&b.0]),
                                Existing(vars[&c.0]),
                            );
                            vars.insert(a.0, x);
                        }
                        DslIr::MulVI(a, b, c) => {
                            let tmp = f_chip.gate().load_constant(&mut ctx, convert_fr(c));
                            let x =
                                f_chip
                                    .gate()
                                    .mul(&mut ctx, Existing(vars[&b.0]), Existing(tmp));
                            vars.insert(a.0, x);
                        }
                        DslIr::MulF(a, b, c) => {
                            let x = f_chip.mul(&mut ctx, felts[&b.0], felts[&c.0]);
                            felts.insert(a.0, x);
                        }
                        DslIr::MulFI(a, b, c) => {
                            let tmp = f_chip.load_constant(&mut ctx, *c);
                            let x = f_chip.mul(&mut ctx, felts[&b.0], tmp);
                            felts.insert(a.0, x);
                        }
                        DslIr::MulE(a, b, c) => {
                            let x = ext_chip.mul(&mut ctx, exts[&b.0], exts[&c.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::MulEI(a, b, c) => {
                            let tmp = ext_chip.load_constant(&mut ctx, *c);
                            let x = ext_chip.mul(&mut ctx, exts[&b.0], tmp);
                            exts.insert(a.0, x);
                        }
                        DslIr::MulEF(a, b, c) => {
                            let x = ext_chip.scalar_mul(&mut ctx, exts[&b.0], felts[&c.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::DivFIN(a, b, c) => {
                            // a = b / c
                            let tmp = f_chip.load_constant(&mut ctx, *b);
                            let x = f_chip.div(&mut ctx, tmp, felts[&c.0]);
                            felts.insert(a.0, x);
                        }
                        DslIr::DivE(a, b, c) => {
                            let x = ext_chip.div(&mut ctx, exts[&b.0], exts[&c.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::DivEIN(a, b, c) => {
                            let tmp = ext_chip.load_constant(&mut ctx, *b);
                            let x = ext_chip.div(&mut ctx, tmp, exts[&c.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::NegE(a, b) => {
                            let x = ext_chip.neg(&mut ctx, exts[&b.0]);
                            exts.insert(a.0, x);
                        }
                        DslIr::CircuitNum2BitsV(value, bits, output) => {
                            let shortened_bits = bits.min(&(Fr::NUM_BITS as usize));
                            let mut x = f_chip.gate().num_to_bits(
                                &mut ctx,
                                &vars[&value.0],
                                *shortened_bits,
                            );
                            let zero = f_chip.gate().load_zero(&mut ctx);
                            x.resize(*bits, zero);
                            for (o, x) in output.into_iter().zip_eq(x) {
                                vars.insert(o.0, x);
                            }
                        }
                        DslIr::CircuitNum2BitsF(value, output) => {
                            let val = f_chip.reduce(&mut ctx, felts[&value.0]);
                            let x = f_chip.gate().num_to_bits(&mut ctx, &val.value, 32); // C::F::bits());
                            assert!(output.len() <= x.len());
                            for (o, x) in output.into_iter().zip(x) {
                                vars.insert(o.0, x);
                            }
                        }
                        // dbg: rohit
                        /*
                        DslIr::CircuitPoseidon2Permute(state_vars) => {
                            use zkhash::ark_ff::{BigInteger, PrimeField as _};
                            use zkhash::fields::bn256::FpBN256 as ark_FpBN256;
                            use zkhash::poseidon2::poseidon2_instance_bn256::{MAT_DIAG3_M_1, RC3};

                            fn convert_fr(input: ark_FpBN256) -> Fr {
                                Fr::from_bytes_le(&input.into_bigint().to_bytes_le())
                            }
                            const T: usize = 3;
                            let rounds_f = 8;
                            let rounds_p = 56;
                            let mut round_constants: Vec<[Fr; T]> = RC3
                                .iter()
                                .map(|vec| {
                                    vec.iter()
                                        .cloned()
                                        .map(convert_fr)
                                        .collect::<Vec<_>>()
                                        .try_into()
                                        .unwrap()
                                })
                                .collect();

                            let rounds_f_beginning = rounds_f / 2;
                            let p_end = rounds_f_beginning + rounds_p;
                            let internal_round_constants = round_constants
                                .drain(rounds_f_beginning..p_end)
                                .map(|vec| vec[0])
                                .collect::<Vec<_>>();
                            let external_round_constants = round_constants;
                            let params = Poseidon2Params {
                                rounds_f,
                                rounds_p,
                                mat_internal_diag_m_1: MAT_DIAG3_M_1
                                    .iter()
                                    .copied()
                                    .map(convert_fr)
                                    .collect_vec()
                                    .try_into()
                                    .unwrap(),
                                external_rc: external_round_constants,
                                internal_rc: internal_round_constants,
                            };

                            let mut state =
                                Poseidon2State::<Fr, T>::new(state_vars.map(|x| vars[&x.0]));
                            state.permutation(ctx, gate, &params);
                            for (i, v) in state_vars.iter().enumerate() {
                                *vars.get_mut(&v.0).unwrap() = state.s[i];
                            }
                        }
                        */
                        DslIr::CircuitSelectV(cond, a, b, out) => {
                            let x = f_chip.gate().select(
                                &mut ctx,
                                Existing(vars[&a.0]),
                                Existing(vars[&b.0]),
                                Existing(vars[&cond.0]),
                            );
                            vars.insert(out.0, x);
                        }
                        DslIr::CircuitSelectF(cond, a, b, out) => {
                            let x =
                                f_chip.select(&mut ctx, vars[&cond.0], felts[&a.0], felts[&b.0]);
                            felts.insert(out.0, x);
                        }
                        DslIr::CircuitSelectE(cond, a, b, out) => {
                            let x =
                                ext_chip.select(&mut ctx, vars[&cond.0], exts[&a.0], exts[&b.0]);
                            exts.insert(out.0, x);
                        }
                        DslIr::CircuitExt2Felt(a, b) => {
                            for (i, _) in a.iter().enumerate() {
                                felts.insert(a[i].0, exts[&b.0].0[i]);
                            }
                        }
                        DslIr::AssertEqV(a, b) => {
                            ctx.constrain_equal(&vars[&a.0], &vars[&b.0]);
                        }
                        DslIr::AssertEqVI(a, b) => {
                            f_chip
                                .gate()
                                .assert_is_const(&mut ctx, &vars[&a.0], convert_fr(b));
                        }
                        DslIr::AssertEqF(a, b) => {
                            f_chip.assert_equal(&mut ctx, felts[&a.0], felts[&b.0]);
                        }
                        DslIr::AssertEqFI(a, b) => {
                            let tmp = f_chip.load_constant(&mut ctx, *b);
                            f_chip.assert_equal(&mut ctx, felts[&a.0], tmp);
                        }
                        DslIr::AssertEqE(a, b) => {
                            ext_chip.assert_equal(&mut ctx, exts[&a.0], exts[&b.0]);
                        }
                        DslIr::AssertEqEI(a, b) => {
                            let tmp = ext_chip.load_constant(&mut ctx, *b);
                            ext_chip.assert_equal(&mut ctx, exts[&a.0], tmp);
                        }
                        DslIr::PrintV(a) => {
                            println!("PrintV: {:?}", vars[&a.0].value());
                        }
                        DslIr::PrintF(a) => {
                            println!("PrintF: {:?}", felts[&a.0].value.value());
                        }
                        DslIr::PrintE(a) => {
                            println!("PrintE:");
                            for x in exts[&a.0].0.iter() {
                                println!("{:?}", x.value.value());
                            }
                        }
                        DslIr::WitnessVar(a, b) => {
                            let x = f_chip
                                .gate()
                                .load_witness(&mut ctx, Value::known(self.vars[&b]));
                            vars.insert(a.0, x);
                        }
                        DslIr::WitnessFelt(a, b) => {
                            let x = f_chip.load_witness(&mut ctx, self.felts[&b]);
                            felts.insert(a.0, x);
                        }
                        DslIr::WitnessExt(a, b) => {
                            let x = ext_chip.load_witness(&mut ctx, self.exts[&b]);
                            exts.insert(a.0, x);
                        }
                        DslIr::CircuitCommitVkeyHash(a) => {
                            assert!(vkey_hash.is_none());
                            vkey_hash.replace(vars[&a.0]);
                        }
                        DslIr::CircuitCommitCommitedValuesDigest(a) => {
                            committed_values.push(vars[&a.0]);
                        }
                        DslIr::CircuitFelts2Ext(a, b) => {
                            let x = AssignedBabyBearExt4(
                                a.iter()
                                    .map(|a| felts[&a.0])
                                    .collect_vec()
                                    .try_into()
                                    .unwrap(),
                            );
                            exts.insert(b.0, x);
                        }
                        DslIr::ReduceE(a) => {
                            // reduce each field in ext?
                            let val = AssignedBabyBearExt4(
                                exts[&a.0].0.map(|v| f_chip.reduce(&mut ctx, v)),
                            );
                            exts.insert(a.0, val);
                            //tracing::debug!("not recognized ReduceE");
                        }
                        DslIr::CycleTracker(_) => {}
                        DslIr::CircuitFelt2Var(a, b) => {
                            let val = f_chip.reduce(&mut ctx, felts[&a.0]);
                            vars.insert(b.0, val.value);
                        }
                        _ => unreachable!("unsupported {:?}", instruction),
                    }
                }

                config.finalize(&mut ctx);

                Ok((vkey_hash, committed_values))
            },
        )?;

        // sanity checks.
        assert!(vkey_hash.is_some());
        assert_eq!(committed_values.len(), 32);

        // constrain the instance column.
        for (row, committed_value) in committed_values.iter().enumerate() {
            layouter.constrain_instance(committed_value.cell(), config.instance(), row)?;
        }

        Ok(())
    }
}

impl<C> CircuitExt<Fr> for BaseCircuit<C>
where
    C: IrConfig<N = Bn254Fr, F = BabyBear, EF = BabyBearExt4> + std::fmt::Debug,
{
    fn num_instance(&self) -> Vec<usize> {
        vec![32]
    }

    fn instances(&self) -> Vec<Vec<Fr>> {
        self.instances.clone()
    }
}
