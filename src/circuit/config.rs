use halo2_base::{
    gates::{
        flex_gate::FlexGateConfig,
        range::{RangeConfig, RangeInstructions, RangeStrategy},
    },
    halo2_proofs::{
        circuit::Layouter,
        plonk::{Column, ConstraintSystem, Error as PlonkError, Instance},
    },
    utils::ScalarField,
    Context,
};

#[derive(Clone, Debug, Default)]
pub struct BaseCircuitParams {
    pub degree: usize,
    pub num_fixed: usize,
    pub num_advice: Vec<usize>,
    pub num_lookup_advice: Vec<usize>,
    pub lookup_bits: usize,
}

#[derive(Clone, Debug)]
pub struct BaseConfig<F: ScalarField> {
    range: RangeConfig<F>,
    instance: Column<Instance>,
}

impl<F: ScalarField> BaseConfig<F> {
    pub fn configure(meta: &mut ConstraintSystem<F>, params: BaseCircuitParams) -> Self {
        let range = RangeConfig::configure(
            meta,
            RangeStrategy::Vertical,
            &params.num_advice,
            &params.num_lookup_advice,
            params.num_fixed,
            params.lookup_bits,
            0,
            params.degree,
        );

        let instance = meta.instance_column();
        meta.enable_equality(instance);

        Self { range, instance }
    }

    pub fn initialize(&self, layouter: &mut impl Layouter<F>) -> Result<(), PlonkError> {
        self.range.load_lookup_table(layouter)
    }

    pub fn finalize(&self, ctx: &mut Context<F>) -> usize {
        self.range.finalize(ctx)
    }

    pub fn instance(&self) -> Column<Instance> {
        self.instance
    }

    pub fn range(&self) -> &RangeConfig<F> {
        &self.range
    }

    pub fn gate(&self) -> &FlexGateConfig<F> {
        self.range().gate()
    }
}
