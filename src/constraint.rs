#[allow(clippy::wrong_self_convention)]
mod baby_bear;
mod poseidon2_perm;

pub use p3_baby_bear::BabyBear;
pub use p3_bn254_fr::Bn254Fr;
pub use baby_bear::BabyBearExt4;

use baby_bear::*;
use core::fmt::Debug;
use itertools::Itertools;

use p3_field::ExtensionField;
use poseidon2_perm::*;
//use p3_field::Field;
use p3_field::PrimeField;
//use serde::{Deserialize, Serialize};
//use snark_verifier_sdk::snark_verifier::halo2_base;
//use halo2_base::gates::circuit::builder::BaseCircuitBuilder;
use crate::circuit::BaseCircuitBuilder;
use halo2_base::halo2_proofs::{halo2curves::bn256::Fr, circuit::Value};
use halo2_base::utils::biguint_to_fe;
use halo2_base::utils::{ScalarField, BigPrimeField};
//use snark_verifier::util::arithmetic::PrimeField as _;
use std::collections::HashMap;
use std::sync::Arc;

use sp1_recursion_compiler::{
    ir::{Config, DslIr},
    prelude::{TracedVec, Witness},
};

#[derive(Debug, Clone, Default)]
pub struct Halo2State<C: Config> {
    /// operations
    pub operations: TracedVec<DslIr<C>>,
    /// Unassigned values: provided by the prover outside of constraint compiler
    /// map from name as string to halo2 assigned value
    pub vars: HashMap<u32, C::N>,
    pub felts: HashMap<u32, C::F>,
    pub exts: HashMap<u32, C::EF>,
}

impl<C: Config> Halo2State<C> {
    pub fn load_witness(&mut self, witness: Witness<C>) {
        for (i, x) in witness.vars.into_iter().enumerate() {
            self.vars.insert(i as u32, x);
        }
        for (i, x) in witness.felts.into_iter().enumerate() {
            self.felts.insert(i as u32, x);
        }
        for (i, x) in witness.exts.into_iter().enumerate() {
            self.exts.insert(i as u32, x);
        }
    }
}

/// Assumes F is Bn254 Fr and converts to halo2 Fr type
fn convert_fr<F: PrimeField, BF: BigPrimeField>(a: &F) -> BF {
    biguint_to_fe(&a.as_canonical_biguint())
}

fn _convert_efr<F: PrimeField, EF: ExtensionField<F>, BF: BigPrimeField>(a: &EF) -> Vec<BF> {
    let slc = a.as_base_slice();
    slc.iter()
        .map(|x| biguint_to_fe(&x.as_canonical_biguint()))
        .collect()
}

// Create halo2-lib constraints from a list of operations in the DSL.
// Assume: C::N = C::F = C::EF is type Fr
pub fn constrain_halo2<C>(builder: &mut BaseCircuitBuilder<Fr>, halo2_state: &Halo2State<C>)
where
    C: Config<N = Bn254Fr, F = BabyBear, EF = BabyBearExt4> + Debug,
{
    let range = Arc::new(builder.range_chip());
    let f_chip = Arc::new(BabyBearChip::new(range));
    let ext_chip = BabyBearExt4Chip::new(Arc::clone(&f_chip));
    let gate = f_chip.gate_chip();
    let ctx = builder.main(0);

    // Local variables for referencing during the course of constraint building
    let mut vars = HashMap::new();
    let mut felts = HashMap::<u32, AssignedBabyBear>::new();
    let mut exts = HashMap::<u32, AssignedBabyBearExt4>::new();

    let mut vkey_hash = None;
    let mut committed_values_bytes = Vec::new();

    for instruction in halo2_state.operations.vec.iter() {
        match instruction {
            DslIr::ImmV(a, b) => {
                let x = gate.load_constant(ctx, convert_fr(b));
                vars.insert(a.idx, x);
            }
            DslIr::ImmF(a, b) => {
                let x = f_chip.load_constant(ctx, b);
                felts.insert(a.idx, x);
            }
            DslIr::ImmE(a, b) => {
                let x = ext_chip.load_constant(ctx, b);
                exts.insert(a.idx, x);
            }
            DslIr::AddV(a, b, c) => {
                let x = gate.add(ctx, vars[&b.idx], vars[&c.idx]);
                vars.insert(a.idx, x);
            }
            DslIr::AddVI(a, b, c) => {
                let tmp = gate.load_constant(ctx, convert_fr(c));
                let x = gate.add(ctx, vars[&b.idx], tmp);
                vars.insert(a.idx, x);
            }
            DslIr::AddF(a, b, c) => {
                let x = f_chip.add(ctx, felts[&b.idx], felts[&c.idx]);
                felts.insert(a.idx, x);
            }
            DslIr::AddFI(a, b, c) => {
                let tmp = f_chip.load_constant(ctx, c);
                let x = f_chip.add(ctx, felts[&b.idx], tmp);
                felts.insert(a.idx, x);
            }
            DslIr::AddE(a, b, c) => {
                let x = ext_chip.add(ctx, exts[&b.idx], exts[&c.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::AddEF(a, b, c) => {
                let mut x = exts[&b.idx];
                x.0[0] = f_chip.add(ctx, x.0[0], felts[&c.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::AddEFI(a, b, c) => {
                let tmp = f_chip.load_constant(ctx, c);
                let mut x = exts[&b.idx];
                x.0[0] = f_chip.add(ctx, x.0[0], tmp);
                exts.insert(a.idx, x);
            }
            DslIr::AddEI(a, b, c) => {
                let tmp = ext_chip.load_constant(ctx, c);
                let x = ext_chip.add(ctx, exts[&b.idx], tmp);
                exts.insert(a.idx, x);
            }
            DslIr::AddEFFI(a, b, c) => {
                let mut x = ext_chip.load_constant(ctx, c);
                x.0[0] = f_chip.add(ctx, x.0[0], felts[&b.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::SubV(a, b, c) => {
                let x = gate.sub(ctx, vars[&b.idx], vars[&c.idx]);
                vars.insert(a.idx, x);
            }
            DslIr::SubF(a, b, c) => {
                let x = f_chip.sub(ctx, felts[&b.idx], felts[&c.idx]);
                felts.insert(a.idx, x);
            }
            DslIr::SubFI(a, b, c) => {
                let tmp = f_chip.load_constant(ctx, c);
                let x = f_chip.sub(ctx, felts[&b.idx], tmp);
                felts.insert(a.idx, x);
            }
            DslIr::SubE(a, b, c) => {
                let x = ext_chip.sub(ctx, exts[&b.idx], exts[&c.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::SubEF(a, b, c) => {
                let mut x = exts[&b.idx];
                x.0[0] = f_chip.sub(ctx, x.0[0], felts[&c.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::SubEI(a, b, c) => {
                let tmp = ext_chip.load_constant(ctx, c);
                let x = ext_chip.sub(ctx, exts[&b.idx], tmp);
                exts.insert(a.idx, x);
            }
            DslIr::SubEIN(a, b, c) => {
                let tmp = ext_chip.load_constant(ctx, b);
                let x = ext_chip.sub(ctx, tmp, exts[&c.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::MulV(a, b, c) => {
                let x = gate.mul(ctx, vars[&b.idx], vars[&c.idx]);
                vars.insert(a.idx, x);
            }
            DslIr::MulVI(a, b, c) => {
                let tmp = gate.load_constant(ctx, convert_fr(c));
                let x = gate.mul(ctx, vars[&b.idx], tmp);
                vars.insert(a.idx, x);
            }
            DslIr::MulF(a, b, c) => {
                let x = f_chip.mul(ctx, felts[&b.idx], felts[&c.idx]);
                felts.insert(a.idx, x);
            }
            DslIr::MulFI(a, b, c) => {
                let tmp = f_chip.load_constant(ctx, c);
                let x = f_chip.mul(ctx, felts[&b.idx], tmp);
                felts.insert(a.idx, x);
            }
            DslIr::MulE(a, b, c) => {
                let x = ext_chip.mul(ctx, exts[&b.idx], exts[&c.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::MulEI(a, b, c) => {
                let tmp = ext_chip.load_constant(ctx, c);
                let x = ext_chip.mul(ctx, exts[&b.idx], tmp);
                exts.insert(a.idx, x);
            }
            DslIr::MulEF(a, b, c) => {
                let x = ext_chip.scalar_mul(ctx, exts[&b.idx], felts[&c.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::DivFIN(a, b, c) => {
                // a = b / c
                let tmp = f_chip.load_constant(ctx, b);
                let x = f_chip.div(ctx, tmp, felts[&c.idx]);
                felts.insert(a.idx, x);
            }
            DslIr::DivE(a, b, c) => {
                let x = ext_chip.div(ctx, exts[&b.idx], exts[&c.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::DivEF(a, b, c) => {
                let x = ext_chip.scalar_div(ctx, exts[&b.idx], felts[&c.idx]);
                //println!("divef assigned result {:?}", x.0[0].value.cell);
                exts.insert(a.idx, x);
            }            
            DslIr::DivEIN(a, b, c) => {
                let tmp = ext_chip.load_constant(ctx, b);
                let x = ext_chip.div(ctx, tmp, exts[&c.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::NegE(a, b) => {
                let x = ext_chip.neg(ctx, exts[&b.idx]);
                exts.insert(a.idx, x);
            }
            DslIr::CircuitNum2BitsV(value, bits, output) => {
                let shortened_bits = (*bits).min(Fr::NUM_BITS as usize);
                let mut x = gate.num_to_bits(ctx, vars[&value.idx], shortened_bits);
                let zero = gate.load_zero(ctx);
                x.resize(*bits, zero);
                for (o, x) in output.into_iter().zip_eq(x) {
                    vars.insert(o.idx, x);
                }
            }
            DslIr::CircuitNum2BitsF(value, output) => {
                let val = f_chip.reduce(ctx, felts[&value.idx]);
                let x = gate.num_to_bits(ctx, val.value, 32); // C::F::bits());
                assert!(output.len() <= x.len());
                for (o, x) in output.into_iter().zip(x) {
                    vars.insert(o.idx, x);
                }
            }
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

                let mut state = Poseidon2State::<Fr, T>::new(state_vars.map(|x| vars[&x.idx]));
                state.permutation(ctx, gate.0, &params);
                for (i, v) in state_vars.iter().enumerate() {
                    *vars.get_mut(&v.idx).unwrap() = state.s[i];
                }
            }
            DslIr::CircuitSelectV(cond, a, b, out) => {
                let x = gate.select(ctx, vars[&a.idx], vars[&b.idx], vars[&cond.idx]);
                vars.insert(out.idx, x);
            }
            DslIr::CircuitSelectF(cond, a, b, out) => {
                let x = f_chip.select(ctx, vars[&cond.idx], felts[&a.idx], felts[&b.idx]);
                felts.insert(out.idx, x);
            }
            DslIr::CircuitSelectE(cond, a, b, out) => {
                let x = ext_chip.select(ctx, vars[&cond.idx], exts[&a.idx], exts[&b.idx]);
                exts.insert(out.idx, x);
            }
            DslIr::CircuitExt2Felt(a, b) => {
                for (i, _) in a.iter().enumerate() {
                    felts.insert(a[i].idx, exts[&b.idx].0[i]);
                }
            }
            DslIr::AssertEqV(a, b) => {
                ctx.constrain_equal(&vars[&a.idx], &vars[&b.idx]);
            }
            DslIr::AssertEqVI(a, b) => {
                gate.assert_is_const(ctx, &vars[&a.idx], &convert_fr(b));
            }
            DslIr::AssertEqF(a, b) => {
                f_chip.assert_equal(ctx, felts[&a.idx], felts[&b.idx]);
            }
            DslIr::AssertEqFI(a, b) => {
                let tmp = f_chip.load_constant(ctx, b);
                f_chip.assert_equal(ctx, felts[&a.idx], tmp);
            }
            DslIr::AssertEqE(a, b) => {
                ext_chip.assert_equal(ctx, exts[&a.idx], exts[&b.idx]);
            }
            DslIr::AssertEqEI(a, b) => {
                let tmp = ext_chip.load_constant(ctx, b);
                ext_chip.assert_equal(ctx, exts[&a.idx], tmp);
            }
            DslIr::PrintV(a) => {
                println!("PrintV: {:?}", vars[&a.idx].value());
            }
            DslIr::PrintF(a) => {
                println!("PrintF: {:?}", felts[&a.idx].value.value());
            }
            DslIr::PrintE(a) => {
                println!("PrintE:");
                for x in exts[&a.idx].0.iter() {
                    println!("{:?}", x.value.value());
                }
            }
            DslIr::WitnessVar(a, b) => {
                // println!("witness var {} at {}", b, a.idx);
                let x = gate.load_witness(ctx, convert_fr(halo2_state.vars.get(b).unwrap()));
                vars.insert(a.idx, x);
            }
            DslIr::WitnessFelt(a, b) => {
                let x = f_chip.load_witness(ctx, Value::known(halo2_state.felts.get(b).unwrap()));
                felts.insert(a.idx, x);
            }
            DslIr::WitnessExt(a, b) => {
                let x = ext_chip.load_witness(ctx, Value::known(halo2_state.exts.get(b).unwrap()));
                exts.insert(a.idx, x);
            }
            DslIr::CircuitCommitVkeyHash(a) => {
                assert!(vkey_hash.is_none());
                vkey_hash = Some(vars[&a.idx]);
            }
            DslIr::CircuitCommitCommittedValuesDigest(a) => {
                // assert!(committed_values_digest.is_none());
                // committed_values_digest = Some(vars[&a.idx]);
                // println!("commit pv {}", a.idx);
                committed_values_bytes.push(vars[&a.idx]);
            }
            DslIr::CircuitFelts2Ext(a, b) => {
                let x = AssignedBabyBearExt4(
                    a.iter()
                        .map(|a| felts[&a.idx])
                        .collect_vec()
                        .try_into()
                        .unwrap(),
                );
                exts.insert(b.idx, x);
            }
            DslIr::ReduceE(a) => {
                // reduce each field in ext?
                let val = AssignedBabyBearExt4(exts[&a.idx].0.map(|v| f_chip.reduce(ctx, v)));
                exts.insert(a.idx, val);
                //tracing::debug!("not recognized ReduceE");
            }
            DslIr::CycleTracker(_) => {}
            DslIr::CycleTrackerV2Enter(_) => {}
            DslIr::CycleTrackerV2Exit => {}
            DslIr::CircuitFelt2Var(a, b) => {
                let val = f_chip.reduce(ctx, felts[&a.idx]);
                vars.insert(b.idx, val.value);
            }
            _ => panic!("unsupported {:?}", instruction),
        };
    }

    let _vkey_hash = vkey_hash.unwrap_or_else(|| gate.load_zero(ctx));
    // TODO: constraint vk as constant
    assert_eq!(committed_values_bytes.len(), 32);    
    builder.assigned_instances = vec![committed_values_bytes];
}