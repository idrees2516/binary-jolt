//! Local memory_bytecode prover driver and kernel registry.
use crate::backend::{delegate_kernels, BinaryJoltBackend};
use crate::bitz::front::shape;
use crate::error::BinaryJoltProverError;
use crate::optimized::address::BytecodeReadAddressPrepare;
use crate::plane::{BinaryJoltPlane, DigitWord};
use crate::prover::backend::MemoryBytecodeInputs;
use crate::recorder::{ClaimRecorder, StepRecorder, Steps, StreamRecorder};
use crate::stages::StageProver;
use crate::state::{Host, QueuedMembers};
use crate::state::BinaryProofState;
use binary_jolt_transcript::event::Sends;
use binary_jolt_transcript::schedule::Output as Wire;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::stages::memory::bytecode::{
    BytecodeReadAddress, MemoryBytecodeBatchChallenges, MemoryBytecodeBatchInputClaims,
    MemoryBytecodeBatchInputPoints, MemoryBytecodeBatchOutputClaims,
    MemoryBytecodeBatchOutputPoints,
};
use jolt_field::{JoltField, F128};
use jolt_kernels::{KernelContext, KernelSlots, PrepareKernelWithPlane};

pub use binary_jolt_verifier::stages::memory::bytecode::MemoryBytecodeBatchSumchecks;
#[derive(KernelSlots)]
pub struct MemoryBytecodeBatchKernels<F: JoltField, D: DigitWord = u64> {
    pub bytecode_read_address: Box<
        dyn PrepareKernelWithPlane<F, BytecodeReadAddress<F>, BinaryJoltPlane, BinaryProofState<D>>,
    >,
}
impl<D: DigitWord> Default for MemoryBytecodeBatchKernels<F128, D> {
    fn default() -> Self {
        Self {
            bytecode_read_address: Box::<BytecodeReadAddressPrepare>::default(),
        }
    }
}
binary_jolt_verifier::memory_bytecode_batch_sumchecks_members!(impl_binary_stage_prover label="memory.bytecode", hosting=Some(Host::Bytecode), driver={plane=BinaryJoltPlane,},);

use binary_jolt_verifier::commitment::{BitsCommitmentScheme, Face};
use binary_jolt_verifier::proof::{BatchProof, BytecodeAddressValues, StaticColumns};
use binary_jolt_verifier::stages::memory::bytecode::verify::{
    self, BigintLaneClaims, Group, Inputs, Member, Output,
};
use binary_jolt_verifier::stages::memory::read::Output as MemoryReadBatchOutput;
use binary_jolt_verifier::stages::memory::value::Output as MemoryValueBatchOutput;
use binary_jolt_verifier::stages::router::cycles::Output as RouterCyclesBatchOutput;
use binary_jolt_verifier::stages::router::slots::Output as RouterSlotsBatchOutput;
use binary_jolt_verifier::statement::CheckedInputs;
use binary_jolt_verifier::transcript::static_columns;
use binary_jolt_verifier::transcript::PreparedTranscript;
use jolt_sumcheck::{SequentialRounds, SumcheckRecorder};
use jolt_transcript::{ClearDomain, FieldTranscript};
use jolt_verifier::VerifierError;

/// Proves batch `memory.bytecode` from verified earlier outputs at low-variable-first points.
/// Checked entry and final PCs enter the same member construction used by the verifier.
pub fn prove<
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + PreparedTranscript,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<
        '_,
        F128,
        BinaryJoltBackend<F128, D>,
        BinaryJoltPlane,
        BinaryProofState<D>,
    >,
    transcript: &mut T,
    router_slots: &RouterSlotsBatchOutput,
    router_cycles: &RouterCyclesBatchOutput,
    memory_read: &MemoryReadBatchOutput,
    memory_value: &MemoryValueBatchOutput,
) -> Result<(BatchProof<BytecodeAddressValues>, Output), BinaryJoltProverError> {
    prove_hosting(
        checked,
        kernels,
        transcript,
        router_slots,
        router_cycles,
        memory_read,
        memory_value,
        &Group::for_checked(checked).map_err(BinaryJoltVerifierError::from)?,
        |_, _| Ok(()),
    )
}

/// Proves this batch with `host` run after the native coefficient challenges and
/// before the input claims, where the RV64M families draw their record
/// coefficient vector and queue their `RecordCheck` members, which must match
/// the public `groups`. The members' outcomes are published under
/// `memory.bytecode`.
#[expect(
    clippy::too_many_arguments,
    reason = "the driver receives its context, four upstream outputs and the host hook"
)]
pub fn prove_hosting<
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + PreparedTranscript,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<
        '_,
        F128,
        BinaryJoltBackend<F128, D>,
        BinaryJoltPlane,
        BinaryProofState<D>,
    >,
    transcript: &mut T,
    router_slots: &RouterSlotsBatchOutput,
    router_cycles: &RouterCyclesBatchOutput,
    memory_read: &MemoryReadBatchOutput,
    memory_value: &MemoryValueBatchOutput,
    groups: &[Group],
    host: impl FnOnce(
        &mut T,
        &mut KernelContext<
            '_,
            F128,
            BinaryJoltBackend<F128, D>,
            BinaryJoltPlane,
            BinaryProofState<D>,
        >,
    ) -> Result<(), BinaryJoltProverError>,
) -> Result<(BatchProof<BytecodeAddressValues>, Output), BinaryJoltProverError> {
    prove_hosting_with_bigint(
        checked,
        kernels,
        transcript,
        router_slots,
        router_cycles,
        memory_read,
        memory_value,
        None,
        groups,
        host,
    )
}

/// The same native batch with the bigint lane inputs at its cycle point.
#[expect(
    clippy::too_many_arguments,
    reason = "native upstream claims, bigint lanes and hosting hook"
)]
pub fn prove_hosting_with_bigint<
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + PreparedTranscript,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<
        '_,
        F128,
        BinaryJoltBackend<F128, D>,
        BinaryJoltPlane,
        BinaryProofState<D>,
    >,
    transcript: &mut T,
    router_slots: &RouterSlotsBatchOutput,
    router_cycles: &RouterCyclesBatchOutput,
    memory_read: &MemoryReadBatchOutput,
    memory_value: &MemoryValueBatchOutput,
    bigint_lanes: Option<BigintLaneClaims>,
    groups: &[Group],
    host: impl FnOnce(
        &mut T,
        &mut KernelContext<
            '_,
            F128,
            BinaryJoltBackend<F128, D>,
            BinaryJoltPlane,
            BinaryProofState<D>,
        >,
    ) -> Result<(), BinaryJoltProverError>,
) -> Result<(BatchProof<BytecodeAddressValues>, Output), BinaryJoltProverError> {
    let inputs = verify::from_upstream(
        checked,
        router_slots,
        router_cycles,
        memory_read,
        memory_value,
        bigint_lanes,
    )?;
    let (rounds, output) = run(
        checked,
        kernels,
        transcript,
        inputs,
        (groups, &mut None),
        |transcript, kernels, steps| {
            host(transcript, kernels)?;
            Ok(ClaimRecorder::new(std::mem::take(steps)))
        },
    )?;
    let values = BytecodeAddressValues {
        address_claim: output.claims.address_claim,
        columns: output
            .face_claim()
            .map(|face| StaticColumns(face.columns.to_vec())),
    };
    Ok((BatchProof { rounds, values }, output))
}

/// The hosted prelude sends record addresses after their protected draws.
/// The verifier derives public columns from the program and the address point.
pub fn prove_stream<
    B: ?Sized,
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: PreparedTranscript,
    E: Sends<F128>,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    (transcript, wire): (&mut T, &mut Wire),
    inputs: MemoryBytecodeInputs<'_>,
    host: impl FnOnce(
        &mut T,
        &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
        &mut Wire,
        &mut E,
    ) -> Result<(), BinaryJoltProverError>,
    sends: &mut E,
) -> Result<Output, BinaryJoltProverError>
where
    MemoryBytecodeBatchSumchecks<F128>: StageProver<F128, B, BinaryProofState<D>>,
{
    let stall = inputs.stall;
    let mut inputs = verify::from_upstream(
        checked,
        inputs.router_slots,
        inputs.router_cycles,
        inputs.memory_read,
        inputs.memory_value,
        inputs.bigint_lanes,
    )?;
    if let Some(read) = stall {
        let index = usize::try_from(verify::final_index(checked)?).map_err(|_| shape())?;
        let address = inputs.batch.bytecode_read_address;
        inputs.batch.bytecode_read_address = address.with_stall(index, read);
    }
    let (_, output) = run(
        checked,
        kernels,
        transcript,
        inputs,
        (&Group::for_checked(checked).map_err(BinaryJoltVerifierError::from)?, &mut None),
        move |transcript, kernels, steps| {
            host(transcript, kernels, wire, &mut *sends)?;
            Ok(StreamRecorder::new(wire, steps, sends))
        },
    )?;
    Ok(output)
}

const STAGE: &str = "memory.bytecode";

/// The batch's steps, read from the verifier's plan for the public groups.
pub fn steps<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    inputs: &Inputs,
    challenges: &MemoryBytecodeBatchChallenges<F128>,
    groups: &[Group],
) -> Result<Steps, BinaryJoltProverError> {
    Ok(Steps::new(STAGE, verify::events(checked, inputs, challenges, groups)?))
}

/// Whether `queued`, the queued members' identities, are the members of
/// `groups` in order.
pub fn queued_match(groups: &[Group], queued: impl IntoIterator<Item = Option<Member>>) -> bool {
    let public = groups.iter().flat_map(Group::members);
    queued.into_iter().eq(public.map(Some))
}

/// Runs the batch on its [`steps`]. `host` queues the members, which must
/// match `groups` in order before the batch absorbs anything.
fn run<
    's,
    B: ?Sized,
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: PreparedTranscript,
    R: SumcheckRecorder<F128> + StepRecorder,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    transcript: &mut T,
    inputs: Inputs,
    (groups, steps): (&[Group], &'s mut Option<Steps>),
    host: impl FnOnce(
        &mut T,
        &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
        &'s mut Steps,
    ) -> Result<R, BinaryJoltProverError>,
) -> Result<(R::Proof, Output), BinaryJoltProverError>
where
    MemoryBytecodeBatchSumchecks<F128>: StageProver<F128, B, BinaryProofState<D>>,
{
    let Inputs { batch, .. } = &inputs;
    let challenges = verify::draw_host_challenges(checked, batch, transcript)?;
    let committed = checked.preprocessing().key().is_some();
    let plan = self::steps(checked, &inputs, &challenges, groups)?;
    let recorder = host(transcript, kernels, steps.insert(plan))?;
    let queued = kernels.apply_state(QueuedMembers(Host::Bytecode, |member| member.bytecode_member()));
    if !queued_match(groups, queued.into_iter().flatten()) {
        return Err(BinaryJoltVerifierError::from(VerifierError::StageClaimSumcheckFailed {
            stage: STAGE.to_owned(),
            reason: "the queued members do not match the public groups".to_owned(),
        })
        .into());
    }
    let Inputs {
        batch,
        claims,
        points,
    } = inputs;
    let self_checks = kernels.session().prover_self_checks();
    // The ordinary driver keeps grinding on the host. Its hosted recorder
    // collects the ready certificate members in one device call.
    let proved = batch.prove_with_self_checks(
        kernels,
        &mut SequentialRounds,
        &claims,
        &points,
        &challenges,
        recorder,
        transcript,
        self_checks,
    )?;
    let column_point = committed
        .then(|| static_columns(transcript, Face::Bytecode))
        .transpose()
        .map_err(BinaryJoltVerifierError::from)?;
    let mut output = verify::finish(
        &ClearDomain,
        checked,
        &batch,
        (proved.output_claims.bytecode_read_address, proved.output_points),
        &challenges,
        column_point,
    )?;
    if challenges.bytecode_read_address.stall.is_some() {
        let h = verify::endpoint_bits(checked)?.split_off(64);
        verify::add_stall(&mut output, &h, &challenges, &mut ClearDomain)?;
    }
    Ok((proved.recorded.proof, output))
}

binary_jolt_verifier::memory_bytecode_batch_sumchecks_members!(delegate_kernels stage=memory_bytecode,);

#[cfg(test)]
mod tests {
    use super::queued_match;
    use binary_jolt_verifier::stages::memory::bytecode::verify::{Family, Group, Member};

    // keep: (e) the prover refuses one extra zero-round member queued after the public groups
    #[test]
    fn queued_match_refuses_an_extra_zero_round_member() {
        let groups = [Group::sending(Family::Port { id: 0 }, vec![vec![2, 2]], 1)];
        let public = || groups[0].members().map(Some);
        assert!(queued_match(&groups, public()));
        let extra = Member { family: Family::Port { id: 0 }, relation: None, degrees: Vec::new() };
        assert!(!queued_match(&groups, public().chain([Some(extra)])));
    }
}
