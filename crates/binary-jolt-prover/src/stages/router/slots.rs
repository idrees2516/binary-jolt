//! Prover driver for the shared seventeen short router rounds.
use crate::recorder::{ClaimRecorder, StepRecorder, Steps, StreamRecorder};
use crate::stages::hosted::{HostedProver, HostedRecorder};
use crate::state::{Host, QueuedMembers};

use crate::backend::delegate_kernels;
use crate::error::BinaryJoltProverError;
use crate::optimized::routers::RouterShortLanePrepare;
use crate::plane::{BinaryJoltPlane, DigitWord};
use crate::prover::backend::CpuKernels;
use crate::stages::StageProver;
use crate::state::BinaryProofState;
use binary_jolt_transcript::event::Sends;
use binary_jolt_transcript::schedule::Output as Wire;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::error::{BinaryJoltVerifierError, ProofDecodeError};
use binary_jolt_verifier::proof::{BatchProof, RouterFoldValues};
use binary_jolt_verifier::bitz::bridge::claims::SourceId;
use binary_jolt_verifier::bitz::bridge::slots::{self, SlotsShape};
use binary_jolt_verifier::stages::engine::Mode;
use binary_jolt_verifier::stages::router::slots as router_slots;
use binary_jolt_verifier::stages::router::slots::{verify::Inputs, Output};
use binary_jolt_verifier::stages::router::slots::{
    RouterShortLane, RouterSlotsBatchChallenges, RouterSlotsBatchInputClaims,
    RouterSlotsBatchInputPoints, RouterSlotsBatchOutputClaims, RouterSlotsBatchOutputPoints,
};
use binary_jolt_verifier::stages::spartan::lane::Output as SpartanOuterBatchOutput;
use binary_jolt_verifier::statement::CheckedInputs;
use binary_jolt_verifier::transcript::PreparedTranscript;
use jolt_field::{JoltField, F128};
use jolt_kernels::{KernelSlots, PrepareKernelWithPlane};
use jolt_sumcheck::{SequentialRounds, SumcheckRecorder};
use jolt_transcript::FieldTranscript;

pub use binary_jolt_verifier::stages::router::slots::RouterSlotsBatchSumchecks;

#[derive(KernelSlots)]
pub struct RouterSlotsBatchKernels<F: JoltField, D: DigitWord = u64> {
    pub router_short: Box<
        dyn PrepareKernelWithPlane<F, RouterShortLane<F>, BinaryJoltPlane, BinaryProofState<D>>,
    >,
}
impl<D: DigitWord> Default for RouterSlotsBatchKernels<F128, D> {
    fn default() -> Self {
        Self {
            router_short: Box::<RouterShortLanePrepare>::default(),
        }
    }
}

binary_jolt_verifier::router_slots_batch_sumchecks_members!(impl_binary_stage_prover label="router.slots", hosting=Some(Host::Slots), driver={plane=BinaryJoltPlane,},);

/// Proves this batch from checked dimensions and verified upstream cells in low-variable-first order.
/// The shared verifier input conversion obtains canonical route tensors from preprocessing.
/// Invalid points or equations return a typed error.
pub fn prove<
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + PreparedTranscript,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut CpuKernels<'_, D>,
    transcript: &mut T,
    spartan_outer: &SpartanOuterBatchOutput,
) -> Result<(BatchProof<RouterFoldValues>, Output), BinaryJoltProverError> {
    let inputs = router_slots::verify::from_upstream(checked, spartan_outer)?;
    // A structured caller may prove without the gathers its shape has.
    let queued = kernels.apply_state(QueuedMembers(Host::Slots, |member| member.gather_source()));
    let shape = if queued.iter().all(Vec::is_empty) {
        SlotsShape::default()
    } else {
        SlotsShape::new(checked)?
    };
    check_queued(kernels, &shape)?;
    let (steps, mode) = plan(&shape, &inputs.batch)?;
    let (rounds, output) = run(kernels, transcript, inputs, |members| {
        HostedRecorder::new(ClaimRecorder::new(steps), members).with_mode(mode)
    })?;
    let values = router_slots::verify::values(&output.claims);
    Ok((BatchProof { rounds, values }, output))
}

/// The recorder sends one native exit for all prefix members, before the tail.
/// An error leaves `wire` and `transcript` partly written, so the caller must
/// discard both.
pub fn prove_stream<
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: PreparedTranscript,
    E: Sends<F128>,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut CpuKernels<'_, D>,
    transcript: &mut T,
    spartan_outer: &SpartanOuterBatchOutput,
    wire: &mut Wire,
    sends: &mut E,
) -> Result<Output, BinaryJoltProverError> {
    let inputs = router_slots::verify::from_upstream(checked, spartan_outer)?;
    let shape = SlotsShape::new(checked)?;
    check_queued(kernels, &shape)?;
    let (mut steps, mode) = plan(&shape, &inputs.batch)?;
    let (_, output) = run(kernels, transcript, inputs, |members| {
        HostedRecorder::new(StreamRecorder::new(wire, &mut steps, sends), members).with_mode(mode)
    })?;
    Ok(output)
}

/// Refuses queues that do not hold exactly the gathers of each group of
/// `shape`, identified by their sources in order, before the batch draws.
pub fn check_queued<D: DigitWord>(
    kernels: &mut CpuKernels<'_, D>,
    shape: &SlotsShape,
) -> Result<(), BinaryJoltProverError> {
    let queued = kernels.apply_state(QueuedMembers(Host::Slots, |member| member.gather_source()));
    if !fits(&queued, shape) {
        return Err(BinaryJoltVerifierError::from(ProofDecodeError::ProofShape).into());
    }
    Ok(())
}

fn fits(queued: &[Vec<Option<SourceId>>], shape: &SlotsShape) -> bool {
    queued.iter().map(Vec::len).eq(shape.groups())
        && (queued.iter().flatten().copied()).eq(shape.sources.iter().copied().map(Some))
}

/// The batch's steps and mode, from the verifier's plan of `shape`.
fn plan(
    shape: &SlotsShape,
    batch: &RouterSlotsBatchSumchecks<F128>,
) -> Result<(Steps, Mode), BinaryJoltProverError> {
    let (plan, mode) = slots::plan(batch, shape)?;
    Ok((Steps::new(plan.stage(), plan.events()), mode))
}

fn run<
    D: DigitWord,
    T: PreparedTranscript,
    R: SumcheckRecorder<F128> + StepRecorder,
>(
    kernels: &mut CpuKernels<'_, D>,
    transcript: &mut T,
    Inputs {
        batch,
        claims: inputs,
        points,
    }: Inputs,
    make_recorder: impl FnOnce(Vec<Box<dyn HostedProver>>) -> HostedRecorder<R>,
) -> Result<(R::Proof, Output), BinaryJoltProverError> {
    let challenges = batch
        .draw_challenges(transcript)
        .map_err(BinaryJoltVerifierError::from)?;
    let self_checks = kernels.session().prover_self_checks();
    let proved = batch.prove_with_recorder(
        kernels,
        &mut SequentialRounds,
        &inputs,
        &points,
        &challenges,
        make_recorder,
        transcript,
        self_checks,
    )?;
    let output = Output::new(proved.output_claims, proved.output_points)?;
    Ok((proved.recorded.proof, output))
}

binary_jolt_verifier::router_slots_batch_sumchecks_members!(delegate_kernels stage=router_slots,);

#[cfg(test)]
mod tests {
    use super::*;

    // keep: (e) a straddle family's trace and RAM gathers exit after the same
    // six rounds under one α, so only their sources tell a reversed queue
    // apart; an extra zero-round member is no gather and is refused too
    #[test]
    fn reversed_straddle_gathers_are_refused() {
        let shape = SlotsShape {
            straddles: 1,
            sources: vec![SourceId::RdOut, SourceId::RamPre],
            ..SlotsShape::default()
        };
        let queue = |straddle: &[Option<SourceId>]| {
            let mut queued = vec![Vec::new(); 4];
            queued.push(straddle.to_vec());
            queued
        };
        let (trace, ram) = (Some(SourceId::RdOut), Some(SourceId::RamPre));
        assert!(fits(&queue(&[trace, ram]), &shape));
        for refused in [&[ram, trace][..], &[trace, ram, None]] {
            assert!(!fits(&queue(refused), &shape));
        }
    }
}
