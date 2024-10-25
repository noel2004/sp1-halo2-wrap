// use sp1_recursion_circuit::poseidon2::Poseidon2CircuitBuilder;
use itertools::Itertools;
use p3_baby_bear::BabyBear;
use p3_bn254_fr::Bn254Fr;
use p3_field::AbstractField;
use sp1_prover::utils::words_to_bytes;
use sp1_recursion_circuit::witness::Witnessable;
use sp1_recursion_compiler::config::OuterConfig;
use sp1_recursion_compiler::ir::{Builder, Config, DslIr, Ext, Felt, Var};
use sp1_recursion_compiler::prelude::TracedVec;
use sp1_recursion_core::air::RecursionPublicValues;
use sp1_recursion_core::machine::RecursionAir;
use sp1_recursion_core::stark::BabyBearPoseidon2Outer;
use sp1_stark::{MachineProof, ShardCommitment, ShardProof, StarkGenericConfig, StarkVerifyingKey};
use std::borrow::Borrow;

use sp1_recursion_circuit::challenger::{CanObserveVariable, MultiField32ChallengerVariable};
use sp1_recursion_circuit::{stark::StarkVerifier, VerifyingKeyVariable};

pub const DIGEST_SIZE: usize = 1;

type OuterSC = BabyBearPoseidon2Outer;
type OuterF = <BabyBearPoseidon2Outer as StarkGenericConfig>::Val;
type OuterC = OuterConfig;
type OuterDigestVariable = [Var<<OuterC as Config>::N>; DIGEST_SIZE];

fn felts_to_bn254_var(
    builder: &mut Builder<OuterConfig>,
    digest: &[Felt<BabyBear>; sp1_recursion_core::DIGEST_SIZE],
) -> Var<Bn254Fr> {
    let var_2_31: Var<_> = builder.constant(Bn254Fr::from_canonical_u32(1 << 31));
    let result = builder.constant(Bn254Fr::zero());
    for (i, word) in digest.iter().enumerate() {
        let word_bits = builder.num2bits_f_circuit(*word);
        let word_var = builder.bits2num_v_circuit(&word_bits);
        if i == 0 {
            builder.assign(result, word_var);
        } else {
            builder.assign(result, result * var_2_31 + word_var);
        }
    }
    result
}

pub fn build_wrap_circuit(
    wrap_vk: &StarkVerifyingKey<OuterSC>,
    template_proof: ShardProof<OuterSC>,
    contains_global_bus: bool,
) -> TracedVec<DslIr<OuterC>> {
    tracing::info!("machine contain global bus {contains_global_bus}");

    let outer_config = OuterSC::new();
    let mut challenger = outer_config.challenger();
    let outer_machine = RecursionAir::<OuterF, 9>::wrap_machine(outer_config);

    // sanity check the machine works (it simply repeat verify_wrap_bn254 on machine with another config)
    outer_machine
        .verify(
            wrap_vk,
            &MachineProof {
                shard_proofs: vec![template_proof.clone()],
            },
            &mut challenger,
        )
        .unwrap();

    let mut builder = Builder::<OuterConfig>::default();
    let mut challenger = MultiField32ChallengerVariable::new(&mut builder);

    // copy the code in "wrap machine"'s verify routine, and add our constraint for adapted pv
    // should equal to wrap_vk.observe_into(&mut challenger);
    // equal to following code:
    // challenger.observe(self.commit.clone());
    // challenger.observe(self.pc_start);
    // for _ in 0..7 {
    //     challenger.observe(Val::<SC>::zero());
    // }
    let preprocessed_commit_val: [Bn254Fr; 1] = wrap_vk.commit.into();
    let preprocessed_commit: OuterDigestVariable = [builder.eval(preprocessed_commit_val[0])];
    challenger.observe_commitment(&mut builder, preprocessed_commit);
    // println!("pc start is {:?}, pv is {:?}", wrap_vk.pc_start, template_proof.public_values);
    let pc_start = builder.eval(wrap_vk.pc_start);
    challenger.observe(&mut builder, pc_start);
    let padding_zero = builder.constant(OuterF::from_canonical_u32(0));
    for _ in 0..7 {
        challenger.observe(&mut builder, padding_zero);
    }

    let proof = template_proof.read(&mut builder);

    tracing::debug_span!("observe challenges for wrap proof").in_scope(|| {
        // equal to following code:
        // if contains_global_bus {
        //        challenger.observe(template_proof.commitment.global_main_commit.clone());
        // }
        // challenger.observe_slice(&template_proof.public_values[0..self.num_pv_elts()]);
        let ShardCommitment {
            global_main_commit, ..
        } = &proof.commitment;
        if contains_global_bus {
            challenger.observe_commitment(&mut builder, *global_main_commit);
        }
        challenger.observe_slice(
            &mut builder,
            proof.public_values[0..outer_machine.num_pv_elts()]
                .iter()
                .copied(),
        );
    });

    // equal to following code:
    // let global_permutation_challenges: [SC::Challenge; 2] = array::from_fn(|_| {
    //     if contains_global_bus {
    //         challenger.sample_ext_element()
    //     } else {
    //         SC::Challenge::zero()
    //     }
    // });
    let global_permutation_challenges = if contains_global_bus {
        (0..2)
            .map(|_| challenger.sample_ext(&mut builder))
            .collect::<Vec<_>>()
    } else {
        let zero_c = builder.constant(<OuterC as Config>::EF::zero());
        vec![zero_c, zero_c]
    };

    let StarkVerifyingKey {
        commit,
        pc_start,
        chip_information,
        chip_ordering,
    } = wrap_vk;

    let wrap_vk = VerifyingKeyVariable {
        commitment: commit
            .into_iter()
            .map(|elem| builder.eval(elem))
            .collect_vec()
            .try_into()
            .unwrap(),
        pc_start: builder.eval(*pc_start),
        chip_information: chip_information.clone(),
        chip_ordering: chip_ordering.clone(),
    };

    // let cp_names : Vec<_> = outer_machine.chips().iter().map(|cp|cp.name()).collect();
    // let cp_inf : Vec<_> = chip_information.iter().map(|(cp, _, _)|cp.clone()).collect();
    // println!("chip names {:?}, chip inf {:?}", cp_names, cp_inf);

    StarkVerifier::<OuterC, OuterSC, _>::verify_shard(
        &mut builder,
        &wrap_vk,
        &outer_machine,
        &mut challenger,
        &proof,
        &global_permutation_challenges,
    );

    // verify all chip's global sum is zero
    let zero_ext: Ext<_, _> = builder.constant(<OuterConfig as Config>::EF::zero());
    let cumulative_sum: Ext<_, _> = builder.eval(zero_ext);
    for chip in proof.opened_values.chips {
        builder.assign(cumulative_sum, cumulative_sum + chip.global_cumulative_sum);
    }
    builder.assert_ext_eq(cumulative_sum, zero_ext);

    // finally we constraint pv
    let pv: &RecursionPublicValues<_> = proof.public_values.as_slice().borrow();
    let one_felt: Felt<_> = builder.constant(BabyBear::one());
    // Proof must be complete. In the reduce program, this will ensure that the SP1 proof has been
    // fully accumulated.
    builder.assert_felt_eq(pv.is_complete, one_felt);

    // Convert pv.committed_value_digest into 32x Bn254
    let pv_committed_values_digest_bytes: [Felt<_>; 32] =
        words_to_bytes(&pv.committed_value_digest)
            .try_into()
            .unwrap();

    let commited_values_digest_bytes = pv_committed_values_digest_bytes.map(|_| {
        let digest_byte = builder.witness_var();
        builder.commit_committed_values_digest_circuit(digest_byte);
        digest_byte
    });

    // Constraint each commited value bytes
    for (f, v) in pv_committed_values_digest_bytes
        .into_iter()
        .zip_eq(commited_values_digest_bytes)
    {
        let f_v = builder.felt2var_circuit(f);
        builder.assert_var_eq(v, f_v);
    }

    let vkey_hash = builder.witness_var();
    // Convert pv.sp1_vk_digest into Bn254
    let pv_vkey_hash = felts_to_bn254_var(&mut builder, &pv.sp1_vk_digest);
    // Vkey hash must match the witnessed commited_values_digest that we are committing to.
    builder.assert_var_eq(pv_vkey_hash, vkey_hash);

    builder.into_operations()
}
