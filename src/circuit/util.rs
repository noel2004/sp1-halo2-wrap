use halo2_base::{halo2_proofs::halo2curves::bn256::Fr, utils::biguint_to_fe};
use p3_field::PrimeField;

pub fn convert_fr<F: PrimeField>(a: &F) -> Fr {
    biguint_to_fe(&a.as_canonical_biguint())
}
