//! The sink of a zero-knowledge stage proof. It pads each stage send, and
//! after the last one it records the stage rows from the proof's own bytes
//! and proves the residual on the proof's own transcript.

use crate::pads::Padding;
use crate::residual::prove;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::prover::backend::Output;
use binary_jolt_prover::prover::StageSink;
use binary_jolt_verifier::transcript::PreparedTranscript;
use binary_jolt_zk_common::rows::RowError;
use binary_jolt_zk_common::{ClearSends, EventId, Sends, F128};
use binary_jolt_zk_verifier::residual::Grinds;
use binary_jolt_zk_verifier::rows::{Plan, Recorded};
use binary_jolt_zk_verifier::Opening;
use std::borrow::Cow;
use std::error::Error;
use std::sync::{Arc, Mutex, PoisonError};

/// Why the stage rows of a proof's bytes could not be recorded.
pub type RecordError = Box<dyn Error + Send + Sync>;

/// The residual's claims, which the opening takes once.
pub(crate) type Claims = Arc<Mutex<Option<Opening>>>;

/// Takes the claims out of `claims`.
pub(crate) fn take(claims: &Claims) -> Result<Opening, HidingError> {
    let mut slot = claims.lock().unwrap_or_else(PoisonError::into_inner);
    slot.take().ok_or(HidingError::Unconcluded)
}

/// Why a hiding proof has no claims for the opening.
#[derive(Debug, thiserror::Error)]
pub enum HidingError {
    #[error(transparent)]
    Row(#[from] RowError),
    #[error("the proof reached no residual")]
    Unconcluded,
}

/// The pads of one proof and what its residual needs. Only tests set `after`,
/// which changes the sends the proof writes and binds; the proof is otherwise
/// honest.
pub struct Hiding<'p, R, S = ClearSends> {
    padding: Padding<'p>,
    private: (&'p [F128], &'p [F128]),
    record: R,
    opening: Claims,
    after: S,
}

impl<'p, R: FnMut(&[u8]) -> Result<Recorded, RecordError>> Hiding<'p, R> {
    /// `pads` comes from [`crate::pads`] on `plan`, `cells` from
    /// [`crate::residual::cells`], and `record` records the stage rows of a
    /// proof's bytes against `plan`.
    pub fn new(record: R, plan: &'p Plan, private: (&'p [F128], &'p [F128])) -> Self {
        Hiding::with(record, plan, private, ClearSends)
    }
}

impl<'p, R: FnMut(&[u8]) -> Result<Recorded, RecordError>, S: Sends<F128>> Hiding<'p, R, S> {
    /// [`Self::new`], with `after` changing each padded send.
    pub(crate) fn with(
        record: R,
        plan: &'p Plan,
        (pads, cells): (&'p [F128], &'p [F128]),
        after: S,
    ) -> Self {
        Self {
            padding: Padding::new(plan, pads),
            private: (pads, cells),
            record,
            opening: Arc::default(),
            after,
        }
    }

    /// The slot that holds the residual's claims once the residual ran.
    pub(crate) fn claims(&self) -> Claims {
        Arc::clone(&self.opening)
    }

    /// Checks that every stage send followed the plan, and returns the
    /// claims on the pads and residual cells that the residual left and no
    /// opening took.
    pub fn finish(self) -> Result<Option<Opening>, HidingError> {
        self.padding.finish()?;
        let mut slot = self.opening.lock().unwrap_or_else(PoisonError::into_inner);
        Ok(slot.take())
    }

    fn residual<T: PreparedTranscript>(
        &mut self,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), RecordError> {
        let recorded = (self.record)(wire.bytes())?;
        let (pads, cells) = self.private;
        // The residual's fields are hidden already, so they take no pad.
        let sends = &mut self.after;
        let grinds = Grinds::of(recorded.shape())?;
        let (proof, opening) = prove(&recorded, pads, cells, &grinds, transcript, sends)?;
        wire.send("binary-residual", &proof.to_bytes(&recorded, &grinds)?);
        let mut slot = self.opening.lock().unwrap_or_else(PoisonError::into_inner);
        if slot.replace(opening).is_some() {
            return Err("the residual ran twice".into());
        }
        Ok(())
    }
}

impl<R, S: Sends<F128>> Sends<F128> for Hiding<'_, R, S> {
    fn send<'f>(&mut self, event: &EventId<'_>, fields: &'f [F128]) -> Cow<'f, [F128]> {
        let padded = self.padding.send(event, fields);
        // A sink that leaves a send unchanged borrows it.
        if let Cow::Owned(changed) = self.after.send(event, &padded) {
            return Cow::Owned(changed);
        }
        padded
    }
    fn absorb(&mut self, event: &EventId<'_>) {
        self.padding.absorb(event);
    }
    fn skip(&mut self, event: &EventId<'_>) {
        self.padding.skip(event);
    }
}

impl<R: FnMut(&[u8]) -> Result<Recorded, RecordError>, S: Sends<F128>> StageSink
    for Hiding<'_, R, S>
{
    fn conclude<T: PreparedTranscript>(
        &mut self,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), BinaryJoltProverError> {
        self.residual(transcript, wire)
            .map_err(BinaryJoltProverError::Sink)
    }
}
