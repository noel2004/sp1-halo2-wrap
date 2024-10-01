use halo2_base::{
    gates::range::RangeConfig,
    halo2_proofs::{
        circuit::{Layouter, SimpleFloorPlanner},
        halo2curves::bn256::Fr,
        plonk::{Circuit, ConstraintSystem, Column, Instance, Error as PlonkError},
    },
    utils::ScalarField,
    AssignedValue,
};
use snark_verifier_sdk::CircuitExt;
use sp1_recursion_compiler::ir::Config as IrConfig;

//mod config;
//pub use config::{BaseCircuitParams, BaseConfig};

//mod util;

mod builder;
pub use builder::{BaseCircuitBuilder, BaseConfigParams};
use crate::{
    constrain_halo2, Halo2State,
    constraint::{BabyBear, BabyBearExt4, Bn254Fr},
};

#[derive(Clone, Debug)]
pub struct BaseConfig<F: ScalarField> {
    range: RangeConfig<F>,
    instance: Column<Instance>,
}

impl<F: ScalarField> BaseConfig<F> {
    pub fn configure(meta: &mut ConstraintSystem<F>, params: BaseConfigParams) -> Self {
        let range = RangeConfig::configure(
            meta,
            params.strategy,
            &params.num_advice_per_phase,
            &params.num_lookup_advice_per_phase,
            params.num_fixed,
            params.lookup_bits,
            0,
            params.k,
        );

        let instance = meta.instance_column();
        meta.enable_equality(instance);

        Self { range, instance }
    }

    pub fn instance(&self) -> Column<Instance> {
        self.instance
    }

    pub fn range(&self) -> &RangeConfig<F> {
        &self.range
    }
}

pub struct BaseCircuit<C: IrConfig> {
    pub config_params: BaseConfigParams,
    pub halo2_state: Halo2State<C>,
    pub instances: Vec<Fr>,
}

impl<C: IrConfig> BaseCircuit<C> {
    pub fn new(halo2_state: Halo2State<C>) -> Self {
        Self {
            config_params: Default::default(),
            halo2_state,
            instances: Vec::new(),
        }
    }

    pub fn with_params(mut self, config_params: BaseConfigParams) -> Self {
        config_params.apply();
        self.config_params = config_params;
        self
    }

    pub fn with_instances(mut self, public_inputs: &[u32]) -> Self {
        assert_eq!(32, public_inputs.len());
        println!("PUBLIC INSTANCE: {:?}", public_inputs);
        self.instances = public_inputs
            .iter()
            .map(|b| Fr::from(*b as u64))
            .collect::<Vec<Fr>>();
        self
    }

}

impl<C> Circuit<Fr> for BaseCircuit<C>
where
    C: IrConfig<N = Bn254Fr, F = BabyBear, EF = BabyBearExt4> + std::fmt::Debug,
{
    type Config = BaseConfig<Fr>;
    type FloorPlanner = SimpleFloorPlanner;
    type Params = BaseConfigParams;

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

    fn configure(meta: &mut ConstraintSystem<Fr>) -> Self::Config {
        Self::Config::configure(meta, Self::Params::load().unwrap())
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fr>,
    ) -> Result<(), PlonkError> {
        config.range().load_lookup_table(&mut layouter)?;

        let mut first_pass = halo2_base::SKIP_FIRST_PASS;

        let assigned_instances = layouter.assign_region(
            || "BaseCircuit",
            |region| -> Result<Vec<Vec<AssignedValue<Fr>>>, PlonkError> {
                // skip first pass.
                if first_pass {
                    first_pass = false;
                    return Ok(vec![]);
                }

                let mut builder = BaseCircuitBuilder::new(config.range(), region);
                constrain_halo2(&mut builder, &self.halo2_state);

                if self.config_params.test_only {
                    let calc_param = builder.config(self.config_params.k, Some(20));
                    calc_param.apply();
                    Err(PlonkError::Synthesis)
                } else {
                    // don't call finalize in test mode or the lookup record would
                    // be erased
                    builder.finalize();
                    Ok(builder.assigned_instances)
                }
                
            },
        )?;
        // sanity checks.
        assert_eq!(assigned_instances[0].len(), 32);

        for assigned_instance in assigned_instances.into_iter().take(1) {
            // constrain the instance column.
            for (row, committed_value) in assigned_instance.into_iter().enumerate() {
                layouter.constrain_instance(committed_value.cell(), config.instance(), row)?;
            }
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
        vec![self.instances.clone()]
    }
}
