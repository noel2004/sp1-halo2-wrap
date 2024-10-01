use halo2_base::{
    gates::range::{RangeConfig, RangeInstructions, RangeStrategy},
    halo2_proofs::circuit::Region,
    AssignedValue, Context, ContextParams,
    utils::ScalarField,
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BaseConfigParams {
    #[serde(skip)]
    pub test_only: bool,
    #[serde(
        serialize_with = "serialize_strategy",
        deserialize_with = "deserialize_strategy"
    )]    
    pub strategy: RangeStrategy,
    pub k: usize,
    /// The number of advice columns per phase
    pub num_advice_per_phase: Vec<usize>,
    /// The number of fixed columns
    pub num_fixed: usize,
    /// The number of bits that can be ranged checked using a special lookup table with values [0, 2<sup>lookup_bits</sup>), if using.
    /// The number of special advice columns that have range lookup enabled per phase
    pub num_lookup_advice_per_phase: Vec<usize>,
    /// 
    pub lookup_bits: usize,
}

fn serialize_strategy<S>(strategy: &RangeStrategy, serializer: S) -> Result<S::Ok, S::Error>
where
    S: serde::Serializer,
{
    match strategy {
        RangeStrategy::Vertical => serializer.serialize_str("Vertical"),
        RangeStrategy::PlonkPlus => serializer.serialize_str("PlonkPlus"),
    }
}

fn deserialize_strategy<'de, D>(deserializer: D) -> Result<RangeStrategy, D::Error>
where
    D: serde::Deserializer<'de>,
{
    let s = String::deserialize(deserializer)?;
    match s.as_str() {
        "Vertical" => Ok(RangeStrategy::Vertical),
        "PlonkPlus" => Ok(RangeStrategy::PlonkPlus),
        _ => Err(serde::de::Error::custom("Invalid strategy value")),
    }
}

impl Default for BaseConfigParams {
    fn default() -> Self {
        Self {
            strategy: RangeStrategy::Vertical,
            k: Default::default(),
            num_advice_per_phase: Default::default(),
            num_fixed: Default::default(),
            num_lookup_advice_per_phase: Default::default(),
            lookup_bits: Default::default(),
            test_only: false,
        }
    }
}

impl BaseConfigParams {
    pub fn use_k(mut self, k: usize) -> Self {
        self.k = k;
        self
    }

    pub fn use_lookup_bits(mut self, lookup_bits: usize) -> Self {
        self.lookup_bits = lookup_bits;
        self
    }

    pub fn setup_for_test(mut self) -> Self {
        // set the value big enough for testing ...
        self.test_only = true;
        self.num_advice_per_phase = vec![30];
        self.num_fixed = 5;
        self.num_lookup_advice_per_phase = vec![10];
        self
    }

    pub fn apply(&self) {
        std::env::set_var("BASE_CONFIG_PARAMS", serde_json::to_string(self).unwrap());
    }


    pub fn load() -> Option<Self> {
        std::env::var("BASE_CONFIG_PARAMS").ok()
        .and_then(|loaded|serde_json::from_str(&loaded).ok())
    }

}

pub struct BaseCircuitBuilder<'a, 'c, F: ScalarField> {
    ctx: Context<'a, F>,
    config: &'c RangeConfig<F>,
    /// The assigned instances to expose publicly at the end of circuit synthesis
    pub assigned_instances: Vec<Vec<AssignedValue<F>>>,    
}

impl <'a, 'c, F: ScalarField> BaseCircuitBuilder<'a, 'c, F> {

    pub fn new(config: &'c RangeConfig<F>, region: Region<'a, F>) -> Self {

        Self {
            ctx: Context::new(
                region,
                ContextParams {
                    max_rows: config.gate().max_rows,
                    num_context_ids: 1,
                    fixed_columns: config.gate().constants.clone(),
                },
            ),
            config,
            assigned_instances: Vec::new(),
        }
    }

    /// Returns a mutable reference to the [Context]
    /// * `phase`: The challenge phase (as an index) of the gate thread.
    pub fn main(&mut self, phase: usize) -> &mut Context<'a, F> {
        assert_eq!(phase, 0);
        &mut self.ctx
    }

    /// Return RangeConfig
    pub fn range_chip(&self) -> RangeConfig<F> {
        self.config.clone()
    }

    /// Auto-calculate configuration parameters for the circuit
    pub fn config(&self, k: usize, minimum_rows: Option<usize>) -> BaseConfigParams {
        let max_rows = self.ctx.max_rows - minimum_rows.unwrap_or(0);
        
        let total_advice_per_phase  = vec![{
            // we should has only one context, if not, the total advice may not be
            // used to estimate the advice cols
            assert_eq!(1, self.ctx.advice_alloc.len());
            let (ind, offset) = self.ctx.advice_alloc[0];
            ind * max_rows + offset
        },];

        let num_advice_per_phase = total_advice_per_phase
            .into_iter()
            .map(|count| (count + max_rows - 1) / max_rows)
            .collect::<Vec<_>>();

        let total_lookup_advice_per_phase = vec![self.ctx.cells_to_lookup.len()];

        let num_lookup_advice_per_phase = total_lookup_advice_per_phase
            .into_iter()
            .map(|count| (count + max_rows - 1) / max_rows)
            .collect::<Vec<_>>();

        let total_fixed: usize = self.ctx.assigned_constants.len();
        let num_fixed = (total_fixed + (1 << k) - 1) >> k;

        let params = BaseConfigParams {
            strategy: RangeStrategy::Vertical,
            num_advice_per_phase,
            num_lookup_advice_per_phase,
            num_fixed,
            k,
            lookup_bits: self.config.lookup_bits(),
            test_only: false,
        };

        params
    }

    pub fn finalize(&mut self) -> usize {
        let ret = self.config.finalize(&mut self.ctx);
        let ph = self.ctx.current_phase();
        println!("stat till phase {}: ad {}, lv {}, fx {}", ph,
            self.ctx.total_advice, self.ctx.total_lookup_cells[ph], self.ctx.total_fixed);
        ret
    }    

}