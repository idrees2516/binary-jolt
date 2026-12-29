//! The padding recorder: the pads of a counted plan, drawn from the seed
//! streams before the first challenge, and the sink that adds them to each
//! stage send before the transcript binds it.

use crate::seed::{EventOrdinal, Session, StreamError};
use binary_jolt_integer::ProofPrime;
use binary_jolt_prover::bitz::piop::IntegerMask;
use binary_jolt_verifier::bitz::piop::{IntegerLayout, IntegerPads};
use binary_jolt_verifier::bitz::prepared::ArithmeticShape;
use binary_jolt_verifier::domain::BatchedTarget;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use binary_jolt_zk_common::rows::{Event, RowError};
use binary_jolt_zk_common::{Action, EventId, Sends, F128};
use binary_jolt_zk_verifier::prime;
use binary_jolt_zk_verifier::rows::{Plan, Steps};
use std::borrow::Cow;

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a panic is how a test fails"
)]
mod tests;

/// Why the pads of a plan cannot be drawn or added.
#[derive(Debug, thiserror::Error)]
pub enum PadError {
    #[error(transparent)]
    Row(#[from] RowError),
    #[error(transparent)]
    Stream(#[from] StreamError),
}

/// The pads `[0, G + I)` of `plan`: each send's `binary-send` pads at its
/// tape ordinal, then the intermediate block's at [`block`].
pub fn pads(plan: &Plan, session: &mut Session<'_>) -> Result<Vec<F128>, PadError> {
    let layout = plan.layout()?;
    let mut pads = Vec::with_capacity(layout.num_pads);
    for step in plan.steps() {
        let step = step?;
        if !step.pads.is_empty() {
            let event = session.event(EventOrdinal::new(step.ordinal as u64))?;
            pads.extend(event.binary_send(step.pads.len() as u64)?);
        }
    }
    let event = session.event(EventOrdinal::new(block(plan)?))?;
    pads.extend(event.intermediate(layout.auxiliary.len() as u64)?);
    Ok(pads)
}

/// The ordinal of the intermediate block, the one after the stage tape.
fn block(plan: &Plan) -> Result<u64, PadError> {
    let last = plan.steps().last().transpose()?;
    Ok(last.map_or(0, |step| step.ordinal as u64 + 1))
}

/// The pads `p_i` of `shape` in send order, little-endian, each uniform below
/// `2^(b+136)` from the session's integer pad stream, with its lane as the
/// slot. Event `k` of the shape takes the ordinal `k + 1` after the
/// intermediate block's.
pub fn integer_pads(
    shape: &IntegerPads,
    plan: &Plan,
    session: &mut Session<'_>,
) -> Result<Vec<Vec<u8>>, PadError> {
    let mut pads = Vec::with_capacity(shape.residues());
    for (ordinal, (_, lanes)) in (block(plan)? + 1..).zip(shape.events()) {
        let event = session.event(EventOrdinal::new(ordinal))?;
        pads.extend(event.integer_pads(shape.width(), lanes as u64)?);
    }
    Ok(pads)
}

/// The integer pads of a proof, which mask its prime sends, and the BitZ
/// schedule of its records.
pub struct Masks(pub Vec<Vec<u8>>, pub ArithmeticShape);

impl IntegerMask for Masks {
    fn arithmetic(&self) -> &ArithmeticShape {
        &self.1
    }

    fn pads(&self) -> &[Vec<u8>] {
        &self.0
    }

    fn batch<'q>(
        &self,
        fq: &ProofPrime<'q>,
        shape: (&IntegerLayout, &IntegerPads),
        body: &[u8],
        mut transcript: BinaryJoltTranscript,
    ) -> Result<BatchedTarget<'q>, BinaryJoltVerifierError> {
        prime::batch(fq, shape, body, &mut transcript)
    }
}

/// The sink that walks the plan's tape: it adds the next planned pads to each
/// send, and a skip or an absorb passes its own step. A call off the plan
/// keeps its error for [`Self::finish`], and a send off the plan goes out as
/// zeros, so no clear value leaves.
pub struct Padding<'p> {
    steps: Steps<'p>,
    pads: &'p [F128],
    taken: usize,
    error: Option<RowError>,
}

impl<'p> Padding<'p> {
    /// `pads` comes from [`pads`] on `plan`.
    pub fn new(plan: &'p Plan, pads: &'p [F128]) -> Self {
        Self {
            steps: plan.steps(),
            pads,
            taken: 0,
            error: None,
        }
    }

    /// Succeeds when every call followed the plan and the plan has no step left.
    pub fn finish(mut self) -> Result<(), RowError> {
        match (self.error, self.steps.next()) {
            (Some(error), _) => Err(error),
            (None, None) => Ok(()),
            (None, Some(step)) => Err(RowError::Order {
                ordinal: step?.ordinal,
            }),
        }
    }

    /// The pads of the next step, which must be `event` under `action` with
    /// `width` pads.
    fn next(
        &mut self,
        event: &EventId<'_>,
        action: Action,
        width: usize,
    ) -> Result<&'p [F128], RowError> {
        let ordinal = self.taken;
        self.taken += 1;
        let result = match self.steps.next().transpose() {
            Ok(Some(step))
                if step.action == action
                    && *step.event == Event::from(event)
                    && step.pads.len() == width =>
            {
                self.pads.get(step.pads).ok_or(RowError::Overflow)
            }
            Ok(_) => Err(RowError::Order { ordinal }),
            Err(error) => Err(error),
        };
        if let Err(error) = &result {
            self.error = self.error.take().or_else(|| Some(error.clone()));
        }
        result
    }
}

impl Sends<F128> for Padding<'_> {
    fn send<'f>(&mut self, event: &EventId<'_>, fields: &'f [F128]) -> Cow<'f, [F128]> {
        match self.next(event, Action::Send, fields.len()) {
            Ok(pads) => Cow::Owned(fields.iter().zip(pads).map(|(f, p)| *f + *p).collect()),
            Err(_) => Cow::Owned(vec![F128::default(); fields.len()]),
        }
    }

    fn absorb(&mut self, event: &EventId<'_>) {
        let _ = self.next(event, Action::Absorb, 0);
    }

    fn skip(&mut self, event: &EventId<'_>) {
        let _ = self.next(event, Action::Skip, 0);
    }
}
