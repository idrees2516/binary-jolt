//! Identity of the stage elements a prover sends, and the one transformation
//! each sent element passes through before the transcript binds it.

use std::{borrow::Cow, collections::HashSet};

/// `D(suffix)`: the ASCII bytes `binary-jolt/zk/`, `suffix` and `/v1`, with no
/// length or terminator, the label of every zero-knowledge transcript tag.
pub fn domain(suffix: &str) -> Vec<u8> {
    [b"binary-jolt/zk/", suffix.as_bytes(), b"/v1"].concat()
}

/// The message of a batch that an event carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Message {
    /// Input claims bound before the batch's first draw.
    Input,
    /// One compressed round.
    Round,
    /// The native running claim and the exit shares of a prefix-exit batch.
    Exit,
    /// Output claims bound after the last round. The Keccak wrapper's output
    /// lanes and flags, which precede the GKR, each computed field of the
    /// Keccak GKR and the Keccak split also send as outputs.
    Output,
}

/// How the transcript frames an event's fields. An encoding frames elements
/// of one field, so a log of events keeps the field of each; every encoding
/// here frames binary-field elements.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Encoding {
    /// Each field is bound with its own field frame.
    Claims,
    /// The scheduled round vector, bound as one message: the constant term,
    /// the terms above the linear one and zeros up to the round's degree. A
    /// lone BitZ layer round sends its eq-factored cofactor without the
    /// constant term instead.
    ScheduledRound,
    /// The fields bound as one vector message.
    Vector,
}

/// What the prover does with an event's fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Action {
    /// Writes and binds the transformed fields.
    Send,
    /// Binds derived clear values and writes nothing.
    Absorb,
    /// Reuses elements bound elsewhere and neither writes nor binds.
    Skip,
}

/// Identifies one event. `member` is the batch index of the event's first
/// claim, counting aliased native openings in their canonical places, and zero
/// for rounds and exits; each BitZ layer is a batch, so its rounds and children
/// take the layer index. `occurrence` numbers the events with equal stage,
/// message and member from zero in transcript order, so for a round it is the
/// round number; a binding between batches instead takes a fixed public
/// ordinal, which skips the ordinals of absent peers. `width` counts the
/// event's fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EventId<'a> {
    /// The batch label.
    pub stage: &'a str,
    /// The message the fields belong to.
    pub message: Message,
    /// The batch index of the first claim.
    pub member: usize,
    /// The ordinal among events with equal stage, message and member.
    pub occurrence: usize,
    /// The framing of the fields.
    pub encoding: Encoding,
    /// The number of fields.
    pub width: usize,
}

/// Numbers the events of a stage whose batch is member zero, per message in
/// transcript order.
#[derive(Clone, Copy, Debug)]
pub struct Numbered<'a> {
    stage: &'a str,
    counts: [usize; 4],
}

impl<'a> Numbered<'a> {
    /// No event of `stage` has occurred.
    #[must_use]
    pub const fn new(stage: &'a str) -> Self {
        Self {
            stage,
            counts: [0; 4],
        }
    }

    /// The stage label.
    #[must_use]
    pub const fn stage(&self) -> &'a str {
        self.stage
    }

    /// The identity of the next `message` event.
    pub fn next(&mut self, message: Message, encoding: Encoding, width: usize) -> EventId<'a> {
        let [input, round, exit, output] = &mut self.counts;
        let count = match message {
            Message::Input => input,
            Message::Round => round,
            Message::Exit => exit,
            Message::Output => output,
        };
        *count += 1;
        EventId {
            stage: self.stage,
            message,
            member: 0,
            occurrence: *count - 1,
            encoding,
            width,
        }
    }
}

/// The prover calls exactly one method per event, in transcript order.
///
/// For a send, the caller forms the complete scheduled vector first, calls
/// [`Self::send`] once, and writes and binds the returned vector. It keeps the
/// clear values for all later arithmetic. An absorb binds derived clear values
/// and writes nothing. A skip reuses an element already sent and neither
/// writes nor binds anything.
pub trait Sends<F: Clone> {
    /// Returns the fields of one send to write and bind: `fields` itself or a
    /// transformed copy.
    fn send<'f>(&mut self, event: &EventId<'_>, fields: &'f [F]) -> Cow<'f, [F]>;

    /// Notes a bind of derived values that leave nothing on the wire.
    fn absorb(&mut self, _event: &EventId<'_>) {}

    /// Notes an alias of elements already sent.
    fn skip(&mut self, _event: &EventId<'_>) {}
}

/// The clear proof: every send is the identity.
#[derive(Clone, Copy, Debug, Default)]
pub struct ClearSends;

impl<F: Clone> Sends<F> for ClearSends {
    #[inline(always)]
    fn send<'f>(&mut self, _: &EventId<'_>, fields: &'f [F]) -> Cow<'f, [F]> {
        Cow::Borrowed(fields)
    }
}

/// Why [`Checked`] rejects the events the prover produced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EventError<'a> {
    /// The prover produced another event where the list holds this one.
    Missing(EventId<'a>),
    /// The list names this event twice, or the prover produced it a second
    /// time.
    Duplicate(EventId<'a>),
    /// The prover produced this listed event with another action.
    Action {
        /// The listed action.
        expected: Action,
        /// The listed event.
        event: EventId<'a>,
    },
    /// The prover produced an event after the list ended, at this position.
    Unlisted(usize),
    /// The list holds this event, which the prover never produced.
    Unused(EventId<'a>),
    /// The producer passed, or the inner sink returned, `actual` fields for a
    /// send whose identity declares `declared`.
    Width {
        /// The width of the event's identity.
        declared: usize,
        /// The number of fields passed or returned.
        actual: usize,
    },
}

/// Checks each event against an ordered list of actions and identities and
/// forwards it to `inner`. The callbacks cannot fail, so it keeps the first
/// mismatch for [`Self::finish`].
#[derive(Debug)]
pub struct Checked<'a, S> {
    inner: S,
    expected: &'a [(Action, EventId<'a>)],
    next: usize,
    error: Option<EventError<'a>>,
}

impl<'a, S> Checked<'a, S> {
    /// Checks the events that reach `inner` against `expected`. A list that
    /// names one identity twice is itself the first mismatch.
    pub fn new(inner: S, expected: &'a [(Action, EventId<'a>)]) -> Self {
        let mut seen = HashSet::with_capacity(expected.len());
        let error = expected
            .iter()
            .find(|(_, event)| !seen.insert(event))
            .map(|&(_, event)| EventError::Duplicate(event));
        Self {
            inner,
            expected,
            next: 0,
            error,
        }
    }

    /// Returns `inner` once every listed event occurred in order, else the
    /// first mismatch or the first listed event that never occurred.
    pub fn finish(self) -> Result<S, EventError<'a>> {
        if let Some(error) = self.error {
            return Err(error);
        }
        match self.expected.get(self.next) {
            Some(&(_, event)) => Err(EventError::Unused(event)),
            None => Ok(self.inner),
        }
    }

    fn check(&mut self, action: Action, event: &EventId<'_>) {
        if self.error.is_some() {
            return;
        }
        let next = self.expected.get(self.next).copied();
        let error = match next {
            Some((expected, listed)) if listed == *event => {
                self.next += 1;
                if expected == action {
                    return;
                }
                EventError::Action {
                    expected,
                    event: listed,
                }
            }
            _ => {
                let done = self.expected.get(..self.next).unwrap_or_default();
                match (done.iter().find(|(_, listed)| listed == event), next) {
                    (Some(&(_, listed)), _) => EventError::Duplicate(listed),
                    (None, Some((_, listed))) => EventError::Missing(listed),
                    (None, None) => EventError::Unlisted(self.next),
                }
            }
        };
        self.error = Some(error);
    }

    fn check_width(&mut self, event: &EventId<'_>, actual: usize) {
        if self.error.is_none() && actual != event.width {
            self.error = Some(EventError::Width {
                declared: event.width,
                actual,
            });
        }
    }
}

impl<F: Clone, S: Sends<F>> Sends<F> for Checked<'_, S> {
    fn send<'f>(&mut self, event: &EventId<'_>, fields: &'f [F]) -> Cow<'f, [F]> {
        self.check(Action::Send, event);
        self.check_width(event, fields.len());
        let sent = self.inner.send(event, fields);
        self.check_width(event, sent.len());
        sent
    }

    fn absorb(&mut self, event: &EventId<'_>) {
        self.check(Action::Absorb, event);
        self.inner.absorb(event);
    }

    fn skip(&mut self, event: &EventId<'_>) {
        self.check(Action::Skip, event);
        self.inner.skip(event);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(message: Message, member: usize, width: usize) -> EventId<'static> {
        EventId {
            stage: "stage",
            message,
            member,
            occurrence: 0,
            encoding: Encoding::Claims,
            width,
        }
    }

    const INPUT: EventId<'static> = EventId {
        stage: "stage",
        message: Message::Input,
        member: 0,
        occurrence: 0,
        encoding: Encoding::Claims,
        width: 2,
    };

    fn run<'a>(
        expected: &'a [(Action, EventId<'a>)],
        produced: &[(Action, EventId<'_>)],
    ) -> Result<(), EventError<'a>> {
        let mut checked = Checked::new(ClearSends, expected);
        for &(action, event) in produced {
            match action {
                Action::Send => drop(Sends::<u8>::send(&mut checked, &event, &[1, 2])),
                Action::Absorb => Sends::<u8>::absorb(&mut checked, &event),
                Action::Skip => Sends::<u8>::skip(&mut checked, &event),
            }
        }
        checked.finish().map(drop)
    }

    // keep: (e) The checked tape rejects each mismatch with its typed error and
    // keeps the first one, including a repeat on which list and producer agree.
    #[test]
    fn checked_tape_rejects_each_mismatch() {
        let exit = id(Message::Exit, 0, 1);
        let output = id(Message::Output, 3, 1);
        let tape = [
            (Action::Send, INPUT),
            (Action::Skip, exit),
            (Action::Absorb, output),
        ];
        let send = |event| (Action::Send, event);
        assert!(run(&tape, &tape).is_ok());
        assert_eq!(run(&tape, &tape[..2]), Err(EventError::Unused(output)));
        assert_eq!(
            run(&tape, &[send(INPUT), send(exit), send(output)]),
            Err(EventError::Action {
                expected: Action::Skip,
                event: exit
            })
        );
        assert_eq!(
            run(&tape, &[send(INPUT), send(INPUT)]),
            Err(EventError::Duplicate(INPUT))
        );
        let wider = EventId { width: 3, ..INPUT };
        assert_eq!(run(&tape, &[send(wider)]), Err(EventError::Missing(INPUT)));
        assert_eq!(
            run(&tape, &[tape[0], tape[2], tape[1]]),
            Err(EventError::Missing(exit))
        );
        let mut longer = tape.to_vec();
        longer.push(send(id(Message::Output, 4, 1)));
        assert_eq!(run(&tape, &longer), Err(EventError::Unlisted(3)));
        for repeat in [Action::Send, Action::Skip] {
            let twice = [send(INPUT), (repeat, INPUT)];
            assert_eq!(run(&twice, &twice), Err(EventError::Duplicate(INPUT)));
        }
    }

    struct First;

    impl Sends<u8> for First {
        fn send<'f>(&mut self, _: &EventId<'_>, fields: &'f [u8]) -> Cow<'f, [u8]> {
            Cow::Borrowed(fields.get(..1).unwrap_or_default())
        }
    }

    // keep: (e) The tape rejects a send whose producer or inner sink disagrees
    // with the declared width, reports the first disagreement and forwards the
    // inner sink's fields.
    #[test]
    fn checked_tape_rejects_send_widths() {
        let (tape, declared) = ([(Action::Send, INPUT)], INPUT.width);
        let width = |actual| Err(EventError::Width { declared, actual });
        let mut narrow = Checked::new(ClearSends, &tape);
        assert_eq!(narrow.send(&INPUT, &[1_u8]).len(), 1);
        assert_eq!(narrow.finish().map(drop), width(1));
        for (fields, actual) in [(&[1_u8, 2, 3][..], 3), (&[1, 2], 1)] {
            let mut checked = Checked::new(First, &tape);
            assert_eq!(checked.send(&INPUT, fields).as_ref(), &[1]);
            assert_eq!(checked.finish().map(drop), width(actual));
        }
    }
}
