use std::borrow::Borrow;

use itertools::Itertools;
// use sp1_recursion_circuit::poseidon2::Poseidon2CircuitBuilder;
use p3_baby_bear::BabyBear;
use p3_bn254_fr::Bn254Fr;
use p3_field::AbstractField;
use sp1_recursion_circuit::types::OuterDigestVariable;
use sp1_recursion_circuit::utils::{babybears_to_bn254, words_to_bytes};
use sp1_recursion_circuit::witness::Witnessable;
use sp1_recursion_compiler::config::OuterConfig;
use sp1_recursion_compiler::ir::{Builder, Config, Ext, Felt};
use sp1_recursion_compiler::ir::{DslIr, Usize, Witness};
use sp1_recursion_compiler::prelude::TracedVec;
use sp1_recursion_core::air::RecursionPublicValues;
use sp1_recursion_core::stark::config::BabyBearPoseidon2Outer;
use sp1_recursion_core::stark::RecursionAirWideDeg17;
use sp1_recursion_program::types::QuotientDataValues;
use sp1_stark::{air::MachineAir, ShardCommitment, StarkGenericConfig, StarkVerifyingKey};
use sp1_stark::{ShardProof, PROOF_MAX_NUM_PVS};

use sp1_recursion_circuit::challenger::MultiField32ChallengerVariable;
use sp1_recursion_circuit::stark::StarkVerifierCircuit;

type OuterSC = BabyBearPoseidon2Outer;
type OuterF = <BabyBearPoseidon2Outer as StarkGenericConfig>::Val;
type OuterC = OuterConfig;

pub fn build_wrap_circuit(
    wrap_vk: &StarkVerifyingKey<OuterSC>,
    template_proof: ShardProof<OuterSC>,
) -> TracedVec<DslIr<OuterC>> {
    let outer_config = OuterSC::new();
    let outer_machine = RecursionAirWideDeg17::<OuterF>::wrap_machine(outer_config);

    let mut builder = Builder::<OuterConfig>::default();
    let mut challenger = MultiField32ChallengerVariable::new(&mut builder);

    let preprocessed_commit_val: [Bn254Fr; 1] = wrap_vk.commit.into();
    let preprocessed_commit: OuterDigestVariable<OuterC> =
        [builder.eval(preprocessed_commit_val[0])];
    challenger.observe_commitment(&mut builder, preprocessed_commit);
    let pc_start = builder.eval(wrap_vk.pc_start);
    challenger.observe(&mut builder, pc_start);

    let mut witness = Witness::default();
    template_proof.write(&mut witness);
    let proof = template_proof.read(&mut builder);

    // Validate public values
    let mut pv_elements = Vec::new();
    for i in 0..PROOF_MAX_NUM_PVS {
        let element = builder.get(&proof.public_values, i);
        pv_elements.push(element);
    }

    let pv: &RecursionPublicValues<_> = pv_elements.as_slice().borrow();

    // Convert pv.committed_value_digest into Bn254
    let pv_committed_values_digest_bytes: [Felt<_>; 32] =
        words_to_bytes(&pv.committed_value_digest)
            .try_into()
            .unwrap();

    //Bn254Fr::zero().read(&mut builder);
    let commited_values_digest_bytes = pv_committed_values_digest_bytes.map(|_| {
        let digest_byte = builder.witness_var();
        builder.commit_commited_values_digest_circuit(digest_byte);
        digest_byte
    });
    let vkey_hash = Bn254Fr::zero().read(&mut builder);
    builder.commit_vkey_hash_circuit(vkey_hash);
    tracing::info!("assigned var {} after vkhash", vkey_hash.0);

    let one_felt: Felt<_> = builder.constant(BabyBear::one());
    // Proof must be complete. In the reduce program, this will ensure that the SP1 proof has been
    // fully accumulated.
    builder.assert_felt_eq(pv.is_complete, one_felt);

    // Convert pv.sp1_vk_digest into Bn254
    let pv_vkey_hash = babybears_to_bn254(&mut builder, &pv.sp1_vk_digest);
    // Vkey hash must match the witnessed commited_values_digest that we are committing to.
    builder.assert_var_eq(pv_vkey_hash, vkey_hash);

    // Constraint each commited value bytes
    for (f, v) in pv_committed_values_digest_bytes
        .into_iter()
        .zip_eq(commited_values_digest_bytes)
    {
        let f_v = builder.felt2var_circuit(f);
        builder.assert_var_eq(v, f_v);
    }

    //let pv_committed_values_digest: Var<_> =
    //    babybear_bytes_to_bn254(&mut builder, &pv_committed_values_digest_bytes);

    // Committed values digest must match the witnessed one that we are committing to.
    // builder.assert_var_eq(pv_committed_values_digest, commited_values_digest);

    let chips = outer_machine
        .shard_chips_ordered(&template_proof.chip_ordering)
        .map(|chip| chip.name())
        .collect::<Vec<_>>();

    let sorted_indices = outer_machine
        .chips()
        .iter()
        .map(|chip| {
            template_proof
                .chip_ordering
                .get(&chip.name())
                .copied()
                .unwrap_or(usize::MAX)
        })
        .collect::<Vec<_>>();

    let chip_quotient_data = outer_machine
        .shard_chips_ordered(&template_proof.chip_ordering)
        .map(|chip| {
            let log_quotient_degree = chip.log_quotient_degree();
            QuotientDataValues {
                log_quotient_degree,
                quotient_size: 1 << log_quotient_degree,
            }
        })
        .collect();

    let ShardCommitment { main_commit, .. } = &proof.commitment;
    challenger.observe_commitment(&mut builder, *main_commit);
    let pv_slice = proof.public_values.slice(
        &mut builder,
        Usize::Const(0),
        Usize::Const(outer_machine.num_pv_elts()),
    );
    challenger.observe_slice(&mut builder, pv_slice);

    StarkVerifierCircuit::<OuterC, OuterSC>::verify_shard::<_, 17>(
        &mut builder,
        wrap_vk,
        &outer_machine,
        &mut challenger.clone(),
        &proof,
        chip_quotient_data,
        chips,
        sorted_indices,
    );

    let zero_ext: Ext<_, _> = builder.constant(<OuterConfig as Config>::EF::zero());
    let cumulative_sum: Ext<_, _> = builder.eval(zero_ext);
    for chip in proof.opened_values.chips {
        builder.assign(cumulative_sum, cumulative_sum + chip.cumulative_sum);
    }
    builder.assert_ext_eq(cumulative_sum, zero_ext);

    // babybear hash induce babybear op which is not supported, "why is babybear poseidon2 necessary?"
    // Verify the public values digest.
    // let calculated_digest = builder.p2_babybear_hash(&pv_elements[0..NUM_PV_ELMS_TO_HASH]);
    // let expected_digest = pv.digest;
    // for (calculated_elm, expected_elm) in calculated_digest.iter().zip(expected_digest.iter()) {
    //     builder.assert_felt_eq(*expected_elm, *calculated_elm);
    // }

    builder.operations
}
