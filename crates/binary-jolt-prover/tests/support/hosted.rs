//! Standalone prover for member and transcript tests.

use super::{device, HostedProver, HostedRecorder, HostedRecording};
use crate::recorder::{ClaimRecorder, StepRecorder, Steps};
use binary_jolt_transcript::event::{Action, Message};
use binary_jolt_transcript::sumcheck::BINARY_ROUND_ENCODING;
use binary_jolt_verifier::stages::engine::standalone_plan;
use binary_jolt_verifier::stages::hosted::HostSchedule;
use jolt_field::F128;
use jolt_sumcheck::{
    prove_batch, BatchPrelude, CompressedSumcheckProof, DegreeSchedule, SequentialRounds,
    SumcheckError,
};
use jolt_transcript::{FieldTranscript, ProverTranscript};

/// Proves the family members alone under the supplied degree schedule, with
/// the steps of the hosted-only plan: input claims precede the batching
/// coefficients, rounds, and output claims.
pub fn prove_standalone<T>(
    members: Vec<Box<dyn HostedProver>>,
    rounds: DegreeSchedule,
    transcript: &mut T,
) -> Result<HostedRecording<CompressedSumcheckProof<F128>>, SumcheckError<F128>>
where
    T: FieldTranscript<F128> + ProverTranscript,
{
    let mut degrees = Vec::with_capacity(members.len());
    for member in &members {
        let member_degrees = member.degrees();
        if member.num_rounds() != member_degrees.len() {
            return Err(SumcheckError::WrongNumberOfRounds {
                expected: member_degrees.len(),
                got: member.num_rounds(),
            });
        }
        degrees.push(member_degrees);
    }
    let prelude = standalone_batch(&degrees, rounds)?;
    let schedule = prelude.degree_schedule();
    let plan = standalone_plan(schedule, &vec![0; members.len()]);
    let plan = plan.map_err(SumcheckError::backend)?;
    let claims = members.iter().map(|member| member.input_claim());
    let claims = claims.collect::<Vec<_>>();
    device::testing::observe(false, members.iter().map(Box::as_ref));
    let inner = ClaimRecorder::new(Steps::new(plan.stage(), plan.events()));
    let mut recorder = HostedRecorder::new(inner, members);
    (recorder.inner).bind(
        Message::Input,
        &claims,
        true,
        |_| Action::Absorb,
        transcript,
    )?;
    recorder.degrees = schedule.degrees().collect();
    let total = recorder.degrees.len();
    for hosted in &mut recorder.hosted {
        hosted.offset = total - hosted.member.degrees().len();
        hosted.coefficient = transcript.challenge()?;
    }
    let _ = prove_batch(
        &prelude,
        &mut [],
        &mut SequentialRounds,
        &mut recorder,
        transcript,
    )?;
    // A member's output claims, and so the output widths, exist only once
    // its rounds finish.
    recorder.inner.steps().take()?;
    let outcomes = recorder.outcomes()?;
    let outputs = outcomes.iter().flat_map(|outcome| &outcome.output_claims);
    let outputs = outputs.copied().collect::<Vec<_>>();
    let widths = outcomes.iter().map(|outcome| outcome.output_claims.len());
    let plan = standalone_plan(schedule, &widths.collect::<Vec<_>>());
    let plan = plan.map_err(SumcheckError::backend)?;
    let steps = plan
        .events()
        .filter(|(_, id)| id.message == Message::Output);
    *recorder.inner.steps() = Steps::new(plan.stage(), steps);
    let (recorded, _) = recorder.finish_hosted(&outputs, transcript)?;
    Ok((recorded, outcomes))
}

fn standalone_batch(
    degrees: &[&[usize]],
    rounds: DegreeSchedule,
) -> Result<BatchPrelude<F128>, SumcheckError<F128>> {
    let schedule = HostSchedule::standalone(degrees).map_err(SumcheckError::backend)?;
    if rounds.num_rounds() != schedule.rounds() {
        return Err(SumcheckError::WrongNumberOfRounds {
            expected: schedule.rounds(),
            got: rounds.num_rounds(),
        });
    }
    for (admitted, &required) in rounds.degrees().zip(schedule.degrees()) {
        if admitted < required {
            return Err(SumcheckError::DegreeBoundExceeded {
                got: required,
                max: admitted,
            });
        }
    }
    BatchPrelude::try_new_scheduled(
        Vec::new(),
        rounds.with_round_encoding(BINARY_ROUND_ENCODING),
    )
}
