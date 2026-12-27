//! Native output claims absorb separately in the symbolic relation's output order.
use binary_jolt_transcript::{
    event::{Action, ClearSends, Encoding, EventId, Message, Sends},
    schedule::Output,
    sumcheck::{append_scheduled_round, BINARY_ROUND_ENCODING},
};
use jolt_field::F128;
use jolt_poly::UnivariatePoly;
use jolt_sumcheck::{
    compressed_wire, grind_round, ClearSumcheckRecorder, CompressedSumcheckProof, RecordedSumcheck,
    RoundEncoding, SumcheckError, SumcheckRecorder,
};
use jolt_transcript::{FieldTranscript, ProverTranscript, Transcript};
use jolt_verifier::VerifierError;
use std::collections::VecDeque;

/// One event of a batch and what the prover does with its fields.
pub type Step = (Action, EventId<'static>);

/// The identity of a batch claims event at cell `member` of `message`.
pub(crate) fn claims(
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

/// Appends `width` cells of `message` under `action` from cell `at`,
/// extending the last step when it is the contiguous run before them.
pub(crate) fn push_run(
    steps: &mut Vec<Step>,
    stage: &'static str,
    message: Message,
    at: usize,
    action: Action,
    width: usize,
) {
    match steps.last_mut() {
        _ if width == 0 => {}
        Some((last, id))
            if (*last, id.stage, id.message, id.member + id.width)
                == (action, stage, message, at) =>
        {
            id.width += width;
        }
        _ => steps.push((action, claims(stage, message, at, width))),
    }
}

/// The cursor through a batch's steps. A stage lends it to a
/// [`StreamRecorder`]; a [`ClaimRecorder`] owns its own. A supplier passes one
/// value per cell of each segment: the cursor writes and binds `Send` cells,
/// binds `Absorb` cells and drops `Skip` cells. A segment has no effect before
/// it and the phase of the next declared step are checked.
///
/// Cells past the declared steps take the supplier's open action. Today's
/// stages leave these parts undeclared: the hosted inputs of every stage but
/// `router.cycles`, every exit, the native outputs of stages that declare
/// none, the hosted output tails of `router.cycles` and public
/// `memory.bytecode`, and every cell of a batch with no steps. A hosted tail
/// extends the last declared run only when the actions match: public
/// `memory.bytecode` ends in `Skip` and its hosted tail starts with `Send`. An
/// input segment that takes a declared step has no open cells, and a hosted
/// batch's native inputs fill exactly its first declared input event.
#[derive(Default)]
pub struct Steps {
    stage: &'static str,
    pending: VecDeque<Step>,
    native: Option<usize>,
    at: Option<(Message, usize)>,
    round: usize,
    /// The steps declare the rounds, so they form a complete plan: every cell,
    /// round and exit must be declared, and none takes an open action.
    closed: bool,
    error: Option<SumcheckError<F128>>,
}

impl Steps {
    pub fn new(stage: &'static str, steps: impl IntoIterator<Item = Step>) -> Self {
        let pending: VecDeque<Step> = steps.into_iter().collect();
        let native = (pending.front())
            .filter(|(_, id)| id.message == Message::Input)
            .map(|(_, id)| id.width);
        Self {
            stage,
            closed: pending.iter().any(|(_, id)| id.message == Message::Round),
            pending,
            native,
            ..Self::default()
        }
    }

    /// Ends a hosted batch's native inputs after `width` declared cells.
    #[cfg(test)]
    pub(crate) fn with_native(self, width: usize) -> Self {
        Self {
            native: Some(width),
            ..self
        }
    }

    /// A batch whose `width` native inputs the verifier derives.
    pub fn skip_inputs(stage: &'static str, width: usize) -> Self {
        Self::new(
            stage,
            [(Action::Skip, claims(stage, Message::Input, 0, width))],
        )
    }

    fn mismatch(&self, message: Message, at: usize) -> SumcheckError<F128> {
        SumcheckError::backend(VerifierError::StageClaimSumcheckFailed {
            stage: self.stage.to_owned(),
            reason: format!("the {message:?} cells at {at} do not match the batch steps"),
        })
    }

    pub(crate) fn keep(&mut self, result: Result<(), SumcheckError<F128>>) {
        if let Err(error) = result {
            self.error = self.error.take().or(Some(error));
        }
    }

    pub(crate) fn take(&mut self) -> Result<(), SumcheckError<F128>> {
        self.error.take().map_or(Ok(()), Err)
    }

    fn round(&mut self, width: usize) -> Result<EventId<'static>, SumcheckError<F128>> {
        self.take()?;
        let id = EventId {
            stage: self.stage,
            message: Message::Round,
            member: 0,
            occurrence: self.round,
            encoding: Encoding::ScheduledRound,
            width,
        };
        match self.pending.front() {
            Some(&(Action::Send, step)) if step == id => {
                let _ = self.pending.pop_front();
            }
            Some((_, step)) if step.message != Message::Output => {
                return Err(self.mismatch(step.message, step.member));
            }
            _ if self.closed => return Err(self.mismatch(Message::Round, self.round)),
            _ => {}
        }
        self.round += 1;
        Ok(id)
    }

    #[expect(clippy::too_many_arguments, reason = "the segment and its two sinks")]
    fn bind<E: Sends<F128>, T: Transcript>(
        &mut self,
        sends: &mut E,
        message: Message,
        values: &[F128],
        last: bool,
        open: impl Fn(usize) -> Action,
        transcript: &mut T,
        mut write: impl FnMut(&F128),
    ) -> Result<(), SumcheckError<F128>> {
        self.take()?;
        let early = |front: Message| {
            front != message && (message == Message::Output || front == Message::Input)
        };
        if let Some((_, id)) = self.pending.front().filter(|(_, id)| early(id.message)) {
            return Err(self.mismatch(id.message, id.member));
        }
        if let Some(native) = (self.native).filter(|&native| !last && native != values.len()) {
            return Err(self.mismatch(message, native));
        }
        let first = (self.at)
            .filter(|(last, _)| *last == message)
            .map_or(0, |(_, at)| at);
        let end = first + values.len();
        let (mut at, mut taken) = (first, 0);
        let declared = self.pending.iter();
        for (_, id) in declared.take_while(|(_, id)| id.message == message) {
            if at == end && !last {
                break;
            }
            let next = (at.checked_add(id.width)).filter(|&next| at < next && next <= end);
            match next {
                Some(next) if *id == claims(self.stage, message, at, id.width) => {
                    (at, taken) = (next, taken + 1);
                }
                _ => return Err(self.mismatch(message, at)),
            }
        }
        if message == Message::Input && taken > 0 && at < end {
            return Err(self.mismatch(message, at));
        }
        if self.closed && at < end {
            return Err(self.mismatch(message, at));
        }
        let mut steps: Vec<Step> = self.pending.drain(..taken).collect();
        for cell in at..end {
            push_run(&mut steps, self.stage, message, cell, open(cell - first), 1);
        }
        self.at = Some((message, end));
        for (action, id) in &steps {
            let cells = &values[id.member - first..][..id.width];
            match action {
                Action::Send => {
                    for field in sends.send(id, cells).iter() {
                        write(field);
                        transcript.append(field);
                    }
                }
                Action::Absorb => {
                    sends.absorb(id);
                    for cell in cells {
                        transcript.append(cell);
                    }
                }
                Action::Skip => sends.skip(id),
            }
        }
        Ok(())
    }

    fn end(&mut self) -> Result<(), SumcheckError<F128>> {
        self.take()?;
        match self.pending.front() {
            Some((_, id)) => Err(self.mismatch(id.message, id.member)),
            None => Ok(()),
        }
    }
}

pub trait StepRecorder {
    /// Binds `values` as the next segment of `message` through [`Steps`].
    /// `last` marks the segment that ends the message, and `open(i)` is the
    /// action of value `i` where no declared step covers it.
    fn bind<T: Transcript>(
        &mut self,
        message: Message,
        values: &[F128],
        last: bool,
        open: impl Fn(usize) -> Action,
        transcript: &mut T,
    ) -> Result<(), SumcheckError<F128>>;

    fn steps(&mut self) -> &mut Steps;
}

/// Records a batch for a structured proof. It is clear by type: the stage
/// driver assembles the proof's claim values from the clear claims. The
/// default declares no step and binds every claim.
#[derive(Default)]
pub struct ClaimRecorder {
    inner: ClearSumcheckRecorder<F128>,
    steps: Steps,
}

impl ClaimRecorder {
    pub fn new(steps: Steps) -> Self {
        Self {
            steps,
            ..Self::default()
        }
    }
}

impl StepRecorder for ClaimRecorder {
    fn bind<T: Transcript>(
        &mut self,
        message: Message,
        values: &[F128],
        last: bool,
        open: impl Fn(usize) -> Action,
        transcript: &mut T,
    ) -> Result<(), SumcheckError<F128>> {
        let sends = &mut ClearSends;
        (self.steps).bind(sends, message, values, last, open, transcript, |_| {})
    }

    fn steps(&mut self) -> &mut Steps {
        &mut self.steps
    }
}

impl SumcheckRecorder<F128> for ClaimRecorder {
    type Proof = CompressedSumcheckProof<F128>;

    fn absorb_input_claims<T: Transcript>(&mut self, claims: &[F128], transcript: &mut T) {
        let result = self.bind(Message::Input, claims, true, |_| Action::Absorb, transcript);
        self.steps.keep(result);
    }

    fn absorb_round<T>(
        &mut self,
        polynomial: &UnivariatePoly<F128>,
        degree: usize,
        transcript: &mut T,
    ) -> Result<F128, SumcheckError<F128>>
    where
        T: FieldTranscript<F128> + ProverTranscript,
    {
        self.absorb_round_with_encoding(polynomial, degree, BINARY_ROUND_ENCODING, transcript)
    }

    fn absorb_round_with_encoding<T>(
        &mut self,
        polynomial: &UnivariatePoly<F128>,
        degree: usize,
        encoding: RoundEncoding,
        transcript: &mut T,
    ) -> Result<F128, SumcheckError<F128>>
    where
        T: FieldTranscript<F128> + ProverTranscript,
    {
        let _ = self.steps.round(degree)?;
        self.inner
            .absorb_round_with_encoding(polynomial, degree, encoding, transcript)
    }

    fn finish<T>(
        mut self,
        outputs: &[F128],
        transcript: &mut T,
    ) -> Result<RecordedSumcheck<F128, Self::Proof>, SumcheckError<F128>>
    where
        T: FieldTranscript<F128> + ProverTranscript,
    {
        self.bind(Message::Output, outputs, true, |_| Action::Send, transcript)?;
        self.steps.end()?;
        self.inner.finish(&[], transcript)
    }
}

/// Sends one batch at its transcript calls, walking the stage's [`Steps`].
/// Every sent element passes through `E` before it is written and bound.
pub struct StreamRecorder<'a, E = ClearSends> {
    output: &'a mut Output,
    steps: &'a mut Steps,
    sends: &'a mut E,
    nonce: Vec<u64>,
}

impl<'a, E: Sends<F128>> StreamRecorder<'a, E> {
    pub fn new(output: &'a mut Output, steps: &'a mut Steps, sends: &'a mut E) -> Self {
        Self {
            output,
            steps,
            sends,
            nonce: Vec::new(),
        }
    }
}

impl<E: Sends<F128>> StepRecorder for StreamRecorder<'_, E> {
    fn bind<T: Transcript>(
        &mut self,
        message: Message,
        values: &[F128],
        last: bool,
        open: impl Fn(usize) -> Action,
        transcript: &mut T,
    ) -> Result<(), SumcheckError<F128>> {
        let label = self.steps.stage;
        let kind = match message {
            Message::Input => "input",
            Message::Exit => "exit",
            Message::Round | Message::Output => "output",
        };
        let output = &mut *self.output;
        let write = |field: &F128| output.append(label, kind, &field.to_raw().to_le_bytes());
        (self.steps).bind(
            &mut *self.sends,
            message,
            values,
            last,
            open,
            transcript,
            write,
        )
    }

    fn steps(&mut self) -> &mut Steps {
        self.steps
    }
}

impl<E: Sends<F128>> SumcheckRecorder<F128> for StreamRecorder<'_, E> {
    type Proof = CompressedSumcheckProof<F128>;

    fn absorb_input_claims<T: Transcript>(&mut self, claims: &[F128], transcript: &mut T) {
        let result = self.bind(Message::Input, claims, true, |_| Action::Absorb, transcript);
        self.steps.keep(result);
    }

    fn absorb_round<T>(
        &mut self,
        polynomial: &UnivariatePoly<F128>,
        degree: usize,
        transcript: &mut T,
    ) -> Result<F128, SumcheckError<F128>>
    where
        T: FieldTranscript<F128> + ProverTranscript,
    {
        self.absorb_round_with_encoding(polynomial, degree, BINARY_ROUND_ENCODING, transcript)
    }

    fn absorb_round_with_encoding<T>(
        &mut self,
        polynomial: &UnivariatePoly<F128>,
        degree: usize,
        encoding: RoundEncoding,
        transcript: &mut T,
    ) -> Result<F128, SumcheckError<F128>>
    where
        T: FieldTranscript<F128> + ProverTranscript,
    {
        let event = self.steps.round(degree)?;
        let label = self.steps.stage;
        if degree == 0 || !matches!(encoding, RoundEncoding::ScheduledWidth) {
            return Err(SumcheckError::backend(
                VerifierError::StageClaimSumcheckFailed {
                    stage: label.to_owned(),
                    reason: "expected a nonempty scheduled round".to_owned(),
                },
            ));
        }
        // The preceding claim determines the linear term, even for degree one.
        let coefficients = compressed_wire(polynomial, degree)?;
        let sent = self.sends.send(&event, &coefficients);
        self.output.fields(label, &sent);
        append_scheduled_round(transcript, &sent);

        self.nonce.clear();
        grind_round::<F128, _>(degree, event.occurrence, &mut self.nonce, transcript)?;
        if let Some(word) = self.nonce.first() {
            self.output.append(label, "nonce", &word.to_le_bytes());
        }
        Ok(transcript.challenge()?)
    }

    fn finish<T>(
        mut self,
        outputs: &[F128],
        transcript: &mut T,
    ) -> Result<RecordedSumcheck<F128, Self::Proof>, SumcheckError<F128>>
    where
        T: FieldTranscript<F128> + ProverTranscript,
    {
        self.bind(Message::Output, outputs, true, |_| Action::Send, transcript)?;
        self.steps.end()?;
        // The upstream driver requires a recording even when every round has been sent.
        ClearSumcheckRecorder::new().finish(&[], transcript)
    }
}
