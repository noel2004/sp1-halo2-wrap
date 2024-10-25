use halo2_base::{
    gates::{flex_gate::FlexGateConfig, range::RangeConfig, GateInstructions, RangeInstructions},
    halo2_proofs::{circuit::Value, halo2curves::bn256::Fr},
    utils::{bigint_to_fe, biguint_to_fe, bit_length, fe_to_bigint, BigPrimeField},
    AssignedValue, Context, QuantumCell,
};
use itertools::Itertools;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use p3_baby_bear::BabyBear;
use p3_field::{
    extension::BinomialExtensionField, AbstractExtensionField, AbstractField, Field, PrimeField32,
    PrimeField64,
};
use snark_verifier::util::arithmetic::Field as _;
use std::sync::Arc;

impl From<AssignedBabyBear> for QuantumCell<Fr> {
    fn from(value: AssignedBabyBear) -> Self {
        QuantumCell::Existing(value.value)
    }
}

#[derive(Copy, Clone, Debug)]
pub struct AssignedBabyBear {
    /// The value assigned in native field Fr.
    pub value: AssignedValue<Fr>,
    /// The value is guaranteed to be less than 2^max_bits.
    pub max_bits: usize,
}

impl AssignedBabyBear {
    pub fn as_baby_bear(&self) -> Value<BabyBear> {
        self.value.value().map(|fr_value| {
            let mut b_int = fe_to_bigint(fr_value) % BabyBear::ORDER_U32;
            if b_int < BigInt::from(0) {
                b_int += BabyBear::ORDER_U32;
            }
            BabyBear::from_canonical_u32(b_int.try_into().unwrap())
        })
    }

    pub fn debug_assert_and_return(self, r: Value<BabyBear>) -> Self {
        let checked_v = self.as_baby_bear().zip(r).map(|(a, b)| {
            debug_assert_eq!(a, b);
            a
        });
        assert!(!checked_v.is_none());
        self
    }
}

/// sugar for wrapping gate which support advanced GateInstruction
pub struct GateChip<'a>(pub &'a FlexGateConfig<Fr>);

impl<'a> GateChip<'a> {
    pub fn add(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedValue<Fr>,
        b: AssignedValue<Fr>,
    ) -> AssignedValue<Fr> {
        self.0
            .add(ctx, QuantumCell::Existing(a), QuantumCell::Existing(b))
    }

    pub fn sub(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedValue<Fr>,
        b: AssignedValue<Fr>,
    ) -> AssignedValue<Fr> {
        self.0
            .sub(ctx, QuantumCell::Existing(a), QuantumCell::Existing(b))
    }

    pub fn mul(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedValue<Fr>,
        b: AssignedValue<Fr>,
    ) -> AssignedValue<Fr> {
        self.0
            .mul(ctx, QuantumCell::Existing(a), QuantumCell::Existing(b))
    }

    pub fn num_to_bits(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedValue<Fr>,
        range_bits: usize,
    ) -> Vec<AssignedValue<Fr>> {
        self.0.num_to_bits(ctx, &a, range_bits)
    }

    pub fn select(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedValue<Fr>,
        b: AssignedValue<Fr>,
        sel: AssignedValue<Fr>,
    ) -> AssignedValue<Fr> {
        self.0.select(
            ctx,
            QuantumCell::Existing(a),
            QuantumCell::Existing(b),
            QuantumCell::Existing(sel),
        )
    }

    pub fn load_witness(&self, ctx: &mut Context<Fr>, witness: Fr) -> AssignedValue<Fr> {
        self.0.load_witness(ctx, Value::known(witness))
    }

    pub fn load_constant(&self, ctx: &mut Context<Fr>, c: Fr) -> AssignedValue<Fr> {
        self.0.load_constant(ctx, c)
    }

    pub fn load_zero(&self, ctx: &mut Context<Fr>) -> AssignedValue<Fr> {
        self.0.load_zero(ctx)
    }

    pub fn assert_is_const(&self, ctx: &mut Context<Fr>, a: &AssignedValue<Fr>, constant: &Fr) {
        self.0.assert_is_const(ctx, a, *constant);
    }
}

pub struct BabyBearChip {
    pub range: Arc<RangeConfig<Fr>>,
}

impl BabyBearChip {
    pub fn new(range: Arc<RangeConfig<Fr>>) -> Self {
        BabyBearChip { range }
    }

    pub fn gate_chip(&self) -> GateChip {
        GateChip(self.gate())
    }

    pub fn gate(&self) -> &FlexGateConfig<Fr> {
        self.range.gate()
    }

    pub fn load_witness(&self, ctx: &mut Context<Fr>, value: Value<&BabyBear>) -> AssignedBabyBear {
        let witness = value.map(|value| Fr::from(PrimeField64::as_canonical_u64(value)));
        let assigned_value = self.gate().load_witness(ctx, witness);
        self.range.range_check(ctx, &assigned_value, 31);
        AssignedBabyBear {
            value: assigned_value,
            max_bits: 31,
        }
    }

    pub fn load_constant(&self, ctx: &mut Context<Fr>, value: &BabyBear) -> AssignedBabyBear {
        let max_bits = bit_length(value.as_canonical_u64());
        let constant = Fr::from(PrimeField64::as_canonical_u64(value));
        let assigned_value = self.gate().load_constant(ctx, constant);
        AssignedBabyBear {
            value: assigned_value,
            max_bits,
        }
    }

    pub fn reduce(&self, ctx: &mut Context<Fr>, a: AssignedBabyBear) -> AssignedBabyBear {
        let (_, r) = signed_div_mod(&self.range, ctx, a, BabyBear::ORDER_U32, a.max_bits);
        let r = AssignedBabyBear {
            value: r,
            max_bits: 31,
        };
        // debug_assert_eq!(a.as_baby_bear(), r.as_baby_bear());
        r.debug_assert_and_return(a.as_baby_bear())
    }

    pub fn add(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedBabyBear,
        b: AssignedBabyBear,
    ) -> AssignedBabyBear {
        let value = self.gate().add(ctx, a, b);
        let max_bits = a.max_bits.max(b.max_bits) + 1;

        let mut c = AssignedBabyBear { value, max_bits };
        if c.max_bits >= Fr::CAPACITY as usize - 1 {
            c = self.reduce(ctx, c);
        }
        c
    }

    pub fn neg(&self, ctx: &mut Context<Fr>, a: AssignedBabyBear) -> AssignedBabyBear {
        let value = self.gate().neg(ctx, a);
        AssignedBabyBear {
            value,
            max_bits: a.max_bits,
        }
    }

    pub fn sub(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedBabyBear,
        b: AssignedBabyBear,
    ) -> AssignedBabyBear {
        let value = self.gate().sub(ctx, a, b);
        let max_bits = a.max_bits.max(b.max_bits) + 1;

        let mut c = AssignedBabyBear { value, max_bits };
        if c.max_bits >= Fr::CAPACITY as usize - 1 {
            c = self.reduce(ctx, c);
        }
        c
    }

    pub fn mul(
        &self,
        ctx: &mut Context<Fr>,
        mut a: AssignedBabyBear,
        mut b: AssignedBabyBear,
    ) -> AssignedBabyBear {
        if a.max_bits < b.max_bits {
            std::mem::swap(&mut a, &mut b);
        }
        if a.max_bits + b.max_bits >= Fr::CAPACITY as usize - 1 {
            a = self.reduce(ctx, a);
            if a.max_bits + b.max_bits >= Fr::CAPACITY as usize - 1 {
                b = self.reduce(ctx, b);
            }
        }
        let value = self.gate().mul(ctx, a, b);
        let max_bits = a.max_bits + b.max_bits;

        let mut c = AssignedBabyBear { value, max_bits };
        if c.max_bits >= Fr::CAPACITY as usize - 1 {
            c = self.reduce(ctx, c);
        }
        // debug_assert_eq!(c.as_baby_bear(), a.as_baby_bear() * b.as_baby_bear());
        c.debug_assert_and_return(a.as_baby_bear() * b.as_baby_bear())
    }

    pub fn div(
        &self,
        ctx: &mut Context<Fr>,
        mut a: AssignedBabyBear,
        mut b: AssignedBabyBear,
    ) -> AssignedBabyBear {
        let b_val = b.as_baby_bear();
        let b_inv = b_val.map(|v| v.try_inverse().unwrap());
        let c = self.load_witness(ctx, (a.as_baby_bear() * b_inv).as_ref());

        // constraint a = b * c (mod p)
        if a.max_bits >= Fr::CAPACITY as usize - 1 {
            a = self.reduce(ctx, a);
        }
        if b.max_bits + c.max_bits >= Fr::CAPACITY as usize - 1 {
            b = self.reduce(ctx, b);
        }
        let product = self.gate().mul(ctx, b, c);
        let diff = self.gate().sub(ctx, a, QuantumCell::Existing(product));
        let max_bits = a.max_bits.max(b.max_bits + c.max_bits) + 1;
        let (_, r) = signed_div_mod(
            &self.range,
            ctx,
            QuantumCell::Existing(diff),
            BabyBear::ORDER_U32,
            max_bits,
        );
        self.gate().assert_is_const(ctx, &r, Fr::ZERO);
        // debug_assert_eq!(c.as_baby_bear(), a.as_baby_bear() / b.as_baby_bear());
        c.debug_assert_and_return(a.as_baby_bear().zip(b.as_baby_bear()).map(|(a, b)| a / b))
    }

    pub fn select(
        &self,
        ctx: &mut Context<Fr>,
        cond: AssignedValue<Fr>,
        a: AssignedBabyBear,
        b: AssignedBabyBear,
    ) -> AssignedBabyBear {
        let value = self.gate().select(ctx, a, b, QuantumCell::Existing(cond));
        let max_bits = a.max_bits.max(b.max_bits);
        AssignedBabyBear { value, max_bits }
    }

    pub fn assert_zero(&self, ctx: &mut Context<Fr>, a: AssignedBabyBear) {
        //debug_assert_eq!(a.as_baby_bear(), BabyBear::zero());
        let a = a.debug_assert_and_return(Value::known(BabyBear::zero()));
        assert!(a.max_bits < Fr::CAPACITY as usize);
        let (_, r) = signed_div_mod(&self.range, ctx, a, BabyBear::ORDER_U32, a.max_bits);
        self.gate().assert_is_const(ctx, &r, Fr::ZERO);
    }

    pub fn assert_equal(&self, ctx: &mut Context<Fr>, a: AssignedBabyBear, b: AssignedBabyBear) {
        // debug_assert_eq!(a.as_baby_bear(), b.as_baby_bear());
        let a = a.debug_assert_and_return(b.as_baby_bear());
        let diff = self.sub(ctx, a, b);
        self.assert_zero(ctx, diff);
    }
}

/// Constrains and returns `(c, r)` such that `a = b * c + r`.
///
/// * dividend: [QuantumCell] value to divide
/// * divisor: [BigUint] value to divide by
/// * dividend_num_bits: number of bits needed to represent the absolute value of `dividend`
///
/// ## Assumptions
/// * `divisor != 0` and that `abs(dividend) < 2^dividend_max_bits`
/// * `dividend_max_bits < F::CAPACITY = F::NUM_BITS - 1`
///   * Unsafe behavior if `dividend_max_bits >= F::CAPACITY`
///
/// The underlying [`FlexGateConfig`] uses the [`BasicGateConfig`] which is a single plonk gate:
/// q * (a + b * c - d) = 0
///
/// - `q` is enabled to enforce the above relation.
/// - `a` is in fact the `remainder`
/// - `b` is in fact the `quotient`
/// - `c` is in fact the `divisor`
/// - `d` is in fact the `dividend`
fn signed_div_mod<F>(
    range: &RangeConfig<F>,
    ctx: &mut Context<F>,
    dividend: impl Into<QuantumCell<F>>,
    divisor: impl Into<BigUint>,
    dividend_num_bits: usize,
) -> (AssignedValue<F>, AssignedValue<F>)
where
    F: BigPrimeField,
{
    let dividend: QuantumCell<F> = dividend.into();
    let divisor: BigUint = divisor.into();
    let dividend_val = dividend.value().map(fe_to_bigint);
    let (quotient, remainder) = dividend_val
        .map(|d| d.div_mod_floor(&divisor.clone().into()))
        .unzip();
    let [quotient, remainder] = [quotient, remainder].map(|v| v.map(|i| bigint_to_fe(&i)));
    let assignments = range.gate().assign_region(
        ctx,
        [
            QuantumCell::Witness(remainder),
            QuantumCell::Constant(biguint_to_fe(&divisor)),
            QuantumCell::Witness(quotient),
            dividend,
        ],
        [(0, None)],
    );
    let remainder = assignments[0];
    let quotient = assignments[2];
    // Constrain that `abs(div) <= 2 ** a_num_bits / b`.
    let bound = (BigUint::from(1u32) << (dividend_num_bits as u32)) / &divisor;
    let shifted_quotient = range.gate().add(
        ctx,
        QuantumCell::Existing(quotient),
        QuantumCell::Constant(biguint_to_fe(&bound)),
    );
    range.check_big_less_than_safe(ctx, &shifted_quotient, bound * 2u32 + 1u32);
    // Constrain that remainder is less than divisor (i.e. `r < b`).
    range.check_big_less_than_safe(ctx, &remainder, divisor);
    (quotient, remainder)
}

// irred poly is x^4 - 11
pub struct BabyBearExt4Chip {
    pub base: Arc<BabyBearChip>,
}

#[derive(Copy, Clone, Debug)]
pub struct AssignedBabyBearExt4(pub [AssignedBabyBear; 4]);

pub type BabyBearExt4 = BinomialExtensionField<BabyBear, 4>;

impl AssignedBabyBearExt4 {
    pub fn as_extension_field(&self) -> Value<BabyBearExt4> {
        let b_val = Value::<Vec<BabyBear>>::from_iter((0..4).map(|i| self.0[i].as_baby_bear()));
        b_val.map(|b_val| BabyBearExt4::from_base_slice(b_val.as_slice()))
        //BabyBearExt4::from_base_slice(&b_val)
    }

    pub fn debug_assert_and_return(self, r: Value<BabyBearExt4>) -> Self {
        let checked_v = self.as_extension_field().zip(r).map(|(a, b)| {
            debug_assert_eq!(a, b);
            a
        });
        assert!(!checked_v.is_none());
        self
    }
}

impl BabyBearExt4Chip {
    pub fn new(base: Arc<BabyBearChip>) -> Self {
        BabyBearExt4Chip { base }
    }

    pub fn load_witness(
        &self,
        ctx: &mut Context<Fr>,
        value: Value<&BabyBearExt4>,
    ) -> AssignedBabyBearExt4 {
        AssignedBabyBearExt4(
            value
                .map(|v| v.as_base_slice())
                .transpose_vec(4)
                .into_iter()
                .map(|x| self.base.load_witness(ctx, x))
                .collect_vec()
                .try_into()
                .unwrap(),
        )
    }

    pub fn load_constant(
        &self,
        ctx: &mut Context<Fr>,
        value: &BabyBearExt4,
    ) -> AssignedBabyBearExt4 {
        AssignedBabyBearExt4(
            value
                .as_base_slice()
                .iter()
                .map(|x| self.base.load_constant(ctx, x))
                .collect_vec()
                .try_into()
                .unwrap(),
        )
    }

    pub fn add(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedBabyBearExt4,
        b: AssignedBabyBearExt4,
    ) -> AssignedBabyBearExt4 {
        AssignedBabyBearExt4(
            a.0.iter()
                .zip(b.0.iter())
                .map(|(a, b)| self.base.add(ctx, *a, *b))
                .collect_vec()
                .try_into()
                .unwrap(),
        )
    }

    pub fn neg(&self, ctx: &mut Context<Fr>, a: AssignedBabyBearExt4) -> AssignedBabyBearExt4 {
        AssignedBabyBearExt4(
            a.0.iter()
                .map(|x| self.base.neg(ctx, *x))
                .collect_vec()
                .try_into()
                .unwrap(),
        )
    }

    pub fn sub(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedBabyBearExt4,
        b: AssignedBabyBearExt4,
    ) -> AssignedBabyBearExt4 {
        AssignedBabyBearExt4(
            a.0.iter()
                .zip(b.0.iter())
                .map(|(a, b)| self.base.sub(ctx, *a, *b))
                .collect_vec()
                .try_into()
                .unwrap(),
        )
    }

    pub fn scalar_mul(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedBabyBearExt4,
        b: AssignedBabyBear,
    ) -> AssignedBabyBearExt4 {
        AssignedBabyBearExt4(
            a.0.iter()
                .map(|x| self.base.mul(ctx, *x, b))
                .collect_vec()
                .try_into()
                .unwrap(),
        )
    }

    pub fn scalar_div(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedBabyBearExt4,
        b: AssignedBabyBear,
    ) -> AssignedBabyBearExt4 {
        let b_val = b.as_baby_bear();
        let b_inv = b_val.map(|b_val| b_val.try_inverse().unwrap());

        let c = self.load_witness(
            ctx,
            (a.as_extension_field()
                .zip(b_inv)
                .map(|(a, b_inv)| a * b_inv))
            .as_ref(),
        );
        // constraint a = b * c
        let prod = self.scalar_mul(ctx, c, b);
        self.assert_equal(ctx, a, prod);

        c.debug_assert_and_return(
            a.as_extension_field()
                .zip(b.as_baby_bear())
                .map(|(a, b)| a * b.try_inverse().unwrap()),
        )
    }

    pub fn select(
        &self,
        ctx: &mut Context<Fr>,
        cond: AssignedValue<Fr>,
        a: AssignedBabyBearExt4,
        b: AssignedBabyBearExt4,
    ) -> AssignedBabyBearExt4 {
        AssignedBabyBearExt4(
            a.0.iter()
                .zip(b.0.iter())
                .map(|(a, b)| self.base.select(ctx, cond, *a, *b))
                .collect_vec()
                .try_into()
                .unwrap(),
        )
    }

    pub fn assert_equal(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedBabyBearExt4,
        b: AssignedBabyBearExt4,
    ) {
        for (a, b) in a.0.iter().zip(b.0.iter()) {
            self.base.assert_equal(ctx, *a, *b);
        }
    }

    pub fn mul(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedBabyBearExt4,
        b: AssignedBabyBearExt4,
    ) -> AssignedBabyBearExt4 {
        let mut coeffs = Vec::with_capacity(7);
        for i in 0..4 {
            for j in 0..4 {
                if i + j < coeffs.len() {
                    let tmp = self.base.mul(ctx, a.0[i], b.0[j]);
                    coeffs[i + j] = self.base.add(ctx, coeffs[i + j], tmp);
                } else {
                    coeffs.push(self.base.mul(ctx, a.0[i], b.0[j]));
                }
            }
        }
        let eleven = self
            .base
            .load_constant(ctx, &BabyBear::from_canonical_u32(11));
        for i in 4..7 {
            let tmp = self.base.mul(ctx, coeffs[i], eleven);
            coeffs[i - 4] = self.base.add(ctx, coeffs[i - 4], tmp);
        }
        coeffs.truncate(4);
        let c = AssignedBabyBearExt4(coeffs.try_into().unwrap());
        // debug_assert_eq!(
        //     c.as_extension_field(),
        //     a.as_extension_field() * b.as_extension_field()
        // );
        c.debug_assert_and_return(a.as_extension_field() * b.as_extension_field())
    }

    pub fn div(
        &self,
        ctx: &mut Context<Fr>,
        a: AssignedBabyBearExt4,
        b: AssignedBabyBearExt4,
    ) -> AssignedBabyBearExt4 {
        let b_val = b.as_extension_field();
        let b_inv = b_val.map(|b_val| b_val.try_inverse().unwrap());

        let c = self.load_witness(ctx, (a.as_extension_field() * b_inv).as_ref());
        // constraint a = b * c
        let prod = self.mul(ctx, b, c);
        self.assert_equal(ctx, a, prod);

        /*         debug_assert_eq!(
            c.as_extension_field(),
            a.as_extension_field() / b.as_extension_field()
        ); */
        c.debug_assert_and_return(
            a.as_extension_field()
                .zip(b.as_extension_field())
                .map(|(a, b)| a / b),
        )
    }
}
