//! The plan of one sum-check batch: its decoder reads over wire offsets and
//! its transcript events over logical positions, fixed from public data
//! before the batch's first read.

use binary_jolt_transcript::event::{Action, Encoding, EventId, Message};
use jolt_verifier::VerifierError;

/// The input or output message of a batch: the widths of its decoder reads
/// in proof order, and its events as (action, width) in transcript order.
/// The `Send` events take the read fields in order; a `Skip` writes and binds
/// nothing.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Part {
    pub reads: Vec<usize>,
    pub events: Vec<(Action, usize)>,
}

/// The plan of one batch for one shape.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    stage: &'static str,
    inputs: Part,
    rounds: Vec<usize>,
    /// The prefix exit: the rounds before it and its width.
    exit: Option<(usize, usize)>,
    outputs: Part,
}

impl Plan {
    /// Checks nonzero widths, that every event sends or skips (or, in a
    /// hosted-only plan, absorbs an input), and that the reads cover the sent
    /// fields exactly.
    pub(crate) fn new(
        stage: &'static str,
        inputs: Part,
        rounds: Vec<usize>,
        outputs: Part,
        hosted_only: bool,
    ) -> Result<Self, VerifierError> {
        let invalid = |reason: &str| invalid(stage, reason);
        if rounds.contains(&0) {
            return Err(invalid("a round is empty"));
        }
        for (part, absorbs) in [(&inputs, hosted_only), (&outputs, false)] {
            if part.reads.contains(&0)
                || part
                    .events
                    .iter()
                    .any(|&(action, width)| width == 0 || action == Action::Absorb && !absorbs)
            {
                return Err(invalid("an empty read or event, or an absorbed event"));
            }
            let sent = part
                .events
                .iter()
                .filter(|(action, _)| *action == Action::Send);
            if total(sent.map(|(_, width)| width)).is_none_or(|sent| Some(sent) != part.width()) {
                return Err(invalid("the reads do not cover the sent fields"));
            }
            if total(part.events.iter().map(|(_, width)| width)).is_none() {
                return Err(invalid("the logical width overflows"));
            }
        }
        Ok(Self {
            stage,
            inputs,
            rounds,
            exit: None,
            outputs,
        })
    }

    /// Adds the prefix exit, `width` fields sent after the first `rounds` rounds.
    pub(crate) fn with_exit(mut self, rounds: usize, width: usize) -> Result<Self, VerifierError> {
        if width == 0 || rounds == 0 || rounds >= self.rounds.len() {
            return Err(invalid(
                self.stage,
                "the exit is empty or outside the rounds",
            ));
        }
        self.exit = Some((rounds, width));
        Ok(self)
    }

    pub fn stage(&self) -> &'static str {
        self.stage
    }

    pub fn inputs(&self) -> &Part {
        &self.inputs
    }

    pub fn outputs(&self) -> &Part {
        &self.outputs
    }

    /// The prefix exit: the rounds before it and its width.
    pub fn exit(&self) -> Option<(usize, usize)> {
        self.exit
    }

    /// Every event of the batch with its action, in transcript order. The
    /// exit precedes the round that follows it, and round indices run on.
    pub fn events(&self) -> impl Iterator<Item = (Action, EventId<'static>)> + '_ {
        let rounds = self.rounds.iter().enumerate().flat_map(|(round, &width)| {
            let id = EventId {
                stage: self.stage,
                message: Message::Round,
                member: 0,
                occurrence: round,
                encoding: Encoding::ScheduledRound,
                width,
            };
            let exit = (self.exit.filter(|&(rounds, _)| rounds == round))
                .map(|(_, width)| claims_event(self.stage, Message::Exit, 0, width));
            exit.into_iter().chain([id]).map(|id| (Action::Send, id))
        });
        claims(self.stage, Message::Input, &self.inputs)
            .chain(rounds)
            .chain(claims(self.stage, Message::Output, &self.outputs))
    }
}

impl Part {
    /// The number of read fields, or `None` if it overflows.
    pub(crate) fn width(&self) -> Option<usize> {
        total(self.reads.iter())
    }
}

fn invalid(stage: &str, reason: &str) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: stage.to_owned(),
        reason: format!("invalid batch plan: {reason}"),
    }
}

fn total<'w>(widths: impl IntoIterator<Item = &'w usize>) -> Option<usize> {
    widths
        .into_iter()
        .try_fold(0_usize, |sum, &width| sum.checked_add(width))
}

/// The claims events of one message, in transcript order.
pub(crate) fn claims<'p>(
    stage: &'static str,
    message: Message,
    part: &'p Part,
) -> impl Iterator<Item = (Action, EventId<'static>)> + 'p {
    let mut position = 0;
    part.events.iter().map(move |&(action, width)| {
        position += width;
        (
            action,
            claims_event(stage, message, position - width, width),
        )
    })
}

/// The identity of a claims event: `member` counts the cells before it in its message.
pub(crate) fn claims_event(
    stage: &'static str,
    message: Message,
    member: usize,
    width: usize,
) -> EventId<'static> {
    EventId {
        stage,
        message,
        member,
        occurrence: 0,
        encoding: Encoding::Claims,
        width,
    }
}
