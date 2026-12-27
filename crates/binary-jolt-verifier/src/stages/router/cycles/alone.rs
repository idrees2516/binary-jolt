//! Cycle members checked alone, with no native member.

use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
use crate::stages::engine::{Endpoint, HostedOnly, Member};
use crate::stages::hosted::HostSchedule;
use crate::stages::router::cycles::ports::PortLinkMember;
use binary_jolt_transcript::event::Action;
use jolt_field::F128;
use jolt_sumcheck::CompressedSumcheckProof;
use jolt_transcript::{ClearDomain, FieldTranscript};

/// The outputs a member sends: those in its plan's `Send` slots.
pub fn sent_outputs(outputs: &[F128], actions: &[Action]) -> Result<Vec<F128>, BinaryJoltVerifierError> {
    if outputs.len() != actions.len() {
        return Err(ProofDecodeError::ProofShape.into());
    }
    let sent = outputs.iter().zip(actions).filter(|&(_, &action)| action == Action::Send);
    Ok(sent.map(|(&output, _)| output).collect())
}

/// Verifies `members` as a hosted-only `router.cycles` batch: each absorbs
/// its input claim, sends its outputs in the `Send` slots of its actions,
/// and ends at its own final claim.
pub fn verify_alone<T: FieldTranscript<F128>>(
    members: &[(&PortLinkMember, Vec<Action>)],
    rounds: &CompressedSumcheckProof<F128>,
    transcript: &mut T,
) -> Result<Vec<Endpoint<F128>>, BinaryJoltVerifierError> {
    let degrees: Vec<_> = members.iter().map(|(member, _)| member.degrees.as_slice()).collect();
    let schedule = HostSchedule::standalone(&degrees)?.into_schedule();
    let sent = (members.iter())
        .map(|(member, actions)| sent_outputs(&member.outputs, actions))
        .collect::<Result<Vec<_>, _>>()?;
    let supplied = (members.iter().zip(&sent))
        .map(|(&(member, _), sent)| (member as Member<'_, ClearDomain>, member.z_link, sent.len()))
        .collect();
    HostedOnly::new("router.cycles", &schedule, supplied).verify(transcript, rounds, sent.concat())
}
