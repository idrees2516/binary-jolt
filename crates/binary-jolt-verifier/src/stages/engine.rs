//! One driver for every sum-check batch. A batch declares its plan and its
//! hooks; the engine fixes when each read, validation, transcript append and
//! draw happens. The hooks only read, validate and evaluate.

use super::hosted::{boolean_rounds, HostSchedule};
use super::wire::{claims_event, Part, Plan};
use crate::bitz::bridge::ports::prefix::ExitShape;
use crate::domain::{StageDomain, Sum};
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
#[cfg(all(target_os = "zkvm", feature = "node-row-profile"))]
use crate::node_row_profile::{RowPhase, Span};
use crate::proof::stream::{Channel, Source};
use crate::stages::append_output_values;
use crate::stages::hosted::PrefixExit;
#[cfg(any(test, feature = "test-utils", feature = "prover"))]
use crate::sumcheck::RoundEvidence;
use crate::sumcheck::SlotReduction;
use binary_jolt_transcript::event::{Action, Message};
use jolt_field::F128;
#[cfg(any(test, feature = "test-utils", feature = "prover"))]
use jolt_sumcheck::CompressedSumcheckProof;
use jolt_sumcheck::{BatchMember, BatchPrelude, DegreeSchedule};
#[cfg(any(test, feature = "test-utils", feature = "prover"))]
use jolt_transcript::ClearDomain;
use jolt_transcript::{ClaimDomain, FieldTranscript};
use jolt_verifier::VerifierError;

type Read<T> = Result<T, BinaryJoltVerifierError>;

/// The proof material of one batch. A stream decodes lazily, so a truncated
/// proof fails at the read that runs out.
pub trait Evidence<D: StageDomain> {
    type Transcript: FieldTranscript<F128>;

    fn transcript(&mut self) -> &mut Self::Transcript;

    /// Appends the next `width` sent fields to `fields`.
    fn fields(&mut self, width: usize, fields: &mut Vec<F128>) -> Read<()>;

    /// Checks the round evidence against the batch before any input is bound.
    fn admit(&self, _batch: &BatchPrelude<F128>) -> Read<()> {
        Ok(())
    }

    fn bind_inputs(&mut self, fields: &[F128]) {
        append_output_values(self.transcript(), fields);
    }

    fn draw(&mut self, stage: &str) -> Read<F128> {
        let draw = self.transcript().challenge();
        draw.map_err(|source| sumcheck_error(stage, source.to_string()).into())
    }

    /// The error of a failed batch equation, given the batch's own.
    fn mismatch(&self, batch: BinaryJoltVerifierError) -> BinaryJoltVerifierError {
        batch
    }

    fn rounds(
        &mut self,
        stage: &'static str,
        schedule: &DegreeSchedule,
        claim: D::Value,
        domain: &mut D,
    ) -> Read<(Vec<F128>, D::Value)>;

    /// The rounds of a prefix batch: head, exit and tail.
    fn prefix(
        &mut self,
        _stage: &'static str,
        _schedule: &PrefixExit,
        _claim: D::Value,
        _shape: ExitShape,
        _domain: &mut D,
    ) -> Read<SlotReduction<D::Value>> {
        Err(ProofDecodeError::ProofShape.into())
    }

    /// Rejects unused rounds or fields.
    fn exhausted(&self) -> Read<()> {
        Ok(())
    }
}

impl<'a, S: Source<'a>, T: FieldTranscript<F128>, D: StageDomain> Evidence<D>
    for Channel<'a, S, T>
{
    type Transcript = T;

    fn transcript(&mut self) -> &mut T {
        &mut self.transcript
    }

    fn fields(&mut self, width: usize, fields: &mut Vec<F128>) -> Read<()> {
        self.stream.fields_into(width, fields)
    }

    fn rounds(
        &mut self,
        stage: &'static str,
        schedule: &DegreeSchedule,
        claim: D::Value,
        domain: &mut D,
    ) -> Read<(Vec<F128>, D::Value)> {
        let rounds = self.reduce_rounds_in(stage, schedule, claim, domain)?;
        #[cfg(feature = "test-utils")]
        crate::test_utils::grind_audit::record_rounds_end(self.stream.position());
        Ok(rounds)
    }

    fn prefix(
        &mut self,
        stage: &'static str,
        schedule: &PrefixExit,
        claim: D::Value,
        shape: ExitShape,
        domain: &mut D,
    ) -> Read<SlotReduction<D::Value>> {
        self.reduce_prefix_in(stage, schedule, claim, shape, domain)
    }
}

/// A structured batch proof, parsed whole: its rounds and its sent fields in
/// proof order, which must be used up exactly. It keeps the structured
/// readers' admission, framing and errors under the batch's `label`.
#[cfg(any(test, feature = "test-utils", feature = "prover"))]
pub struct Decoded<'p, T> {
    label: &'static str,
    framing: Framing,
    /// The caller admitted the rounds before its own draws.
    admitted: bool,
    transcript: &'p mut T,
    rounds: Option<&'p CompressedSumcheckProof<F128>>,
    fields: Vec<F128>,
    used: usize,
}

#[cfg(any(test, feature = "test-utils", feature = "prover"))]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Framing {
    /// Upstream `verify_clear_with`: one uniform admission, slice appends and
    /// transcript errors.
    #[cfg(any(test, feature = "test-utils"))]
    Upstream,
    Hosted,
}

#[cfg(any(test, feature = "test-utils", feature = "prover"))]
impl<'p, T> Decoded<'p, T> {
    #[cfg(any(test, feature = "test-utils"))]
    pub fn new(
        label: &'static str,
        transcript: &'p mut T,
        rounds: &'p CompressedSumcheckProof<F128>,
        fields: Vec<F128>,
    ) -> Self {
        Self {
            label,
            framing: Framing::Upstream,
            admitted: false,
            transcript,
            rounds: Some(rounds),
            fields,
            used: 0,
        }
    }

    /// The framing of a hosted batch: rounds admitted against the batch's own
    /// merged schedule, scalar input appends, and every failure reported as
    /// `StageClaimSumcheckFailed` of `label`.
    pub fn hosted(
        label: &'static str,
        transcript: &'p mut T,
        rounds: &'p CompressedSumcheckProof<F128>,
        fields: Vec<F128>,
    ) -> Self {
        Self {
            label,
            framing: Framing::Hosted,
            admitted: false,
            transcript,
            rounds: Some(rounds),
            fields,
            used: 0,
        }
    }
}

#[cfg(any(test, feature = "test-utils"))]
impl<'p, T: FieldTranscript<F128>> Decoded<'p, T> {
    /// The hosted framing of a structured proof whose rounds pass the
    /// uniform `binary-round-admission` of `geometry` here, before the
    /// caller's draws, so that the engine does not admit them again.
    pub fn admitted(
        label: &'static str,
        transcript: &'p mut T,
        rounds: &'p CompressedSumcheckProof<F128>,
        fields: Vec<F128>,
        geometry: &BatchPrelude<F128>,
    ) -> Read<Self> {
        super::admit_rounds::<T>(RoundEvidence::Owned(rounds), geometry)?;
        Ok(Self {
            admitted: true,
            ..Self::hosted(label, transcript, rounds, fields)
        })
    }
}

#[cfg(any(test, feature = "test-utils", feature = "prover"))]
impl<T: FieldTranscript<F128>> Evidence<ClearDomain> for Decoded<'_, T> {
    type Transcript = T;

    fn transcript(&mut self) -> &mut T {
        self.transcript
    }

    fn fields(&mut self, width: usize, fields: &mut Vec<F128>) -> Read<()> {
        let end = self.used.checked_add(width);
        let read = end.and_then(|end| self.fields.get(self.used..end));
        fields.extend_from_slice(read.ok_or(ProofDecodeError::ProofShape)?);
        self.used += width;
        Ok(())
    }

    fn admit(&self, batch: &BatchPrelude<F128>) -> Read<()> {
        let rounds = RoundEvidence::Owned(self.rounds.ok_or(ProofDecodeError::ProofShape)?);
        if self.admitted {
            return Ok(());
        }
        match self.framing {
            #[cfg(any(test, feature = "test-utils"))]
            Framing::Upstream => Ok(super::admit_rounds::<T>(rounds, batch)?),
            Framing::Hosted => {
                let admitted = rounds.validate::<T>(batch.degree_schedule());
                Ok(admitted.map_err(|source| sumcheck_error(self.label, source.to_string()))?)
            }
        }
    }

    fn bind_inputs(&mut self, fields: &[F128]) {
        for field in fields {
            if self.framing == Framing::Hosted {
                self.transcript.append(field);
            } else {
                self.transcript.append_values(std::slice::from_ref(field));
            }
        }
    }

    fn draw(&mut self, _: &str) -> Read<F128> {
        let draw = self.transcript.challenge();
        if self.framing == Framing::Hosted {
            return draw.map_err(|source| sumcheck_error(self.label, source.to_string()).into());
        }
        Ok(draw.map_err(VerifierError::from)?)
    }

    fn rounds(
        &mut self,
        _: &'static str,
        schedule: &DegreeSchedule,
        claim: F128,
        _: &mut ClearDomain,
    ) -> Read<(Vec<F128>, F128)> {
        let rounds = self.rounds.take().ok_or(ProofDecodeError::ProofShape)?;
        let reduced = RoundEvidence::Owned(rounds)
            .reduce(schedule, claim, self.transcript)
            .map_err(|source| sumcheck_error(self.label, source.to_string()))?;
        Ok((reduced.point.as_slice().to_vec(), reduced.value))
    }

    /// A pre-admitted structured proof reports a terminal mismatch of its batch.
    fn mismatch(&self, batch: BinaryJoltVerifierError) -> BinaryJoltVerifierError {
        if self.admitted {
            return BinaryJoltVerifierError::TerminalMismatch { batch: self.label };
        }
        batch
    }

    fn exhausted(&self) -> Read<()> {
        if self.rounds.is_some() || self.used != self.fields.len() {
            return Err(ProofDecodeError::ProofShape.into());
        }
        Ok(())
    }
}

fn sumcheck_error(stage: &str, reason: String) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: stage.to_owned(),
        reason,
    }
}

/// The reads of one message, lent to a batch hook. The hook pulls each read
/// in plan order, validates the raw fields, and decodes them into the domain;
/// the engine binds them after the hook returns.
pub struct Wire<'w, D, E> {
    stage: &'static str,
    message: Message,
    part: &'w Part,
    evidence: &'w mut E,
    domain: &'w mut D,
    reads: usize,
    sent: Vec<F128>,
    decoded: usize,
    /// The next event, its logical position, and the first sent field after
    /// the `Send` events before it.
    event: usize,
    position: usize,
    next: usize,
}

impl<'w, D: StageDomain, E: Evidence<D>> Wire<'w, D, E> {
    fn new(
        stage: &'static str,
        message: Message,
        part: &'w Part,
        evidence: &'w mut E,
        domain: &'w mut D,
    ) -> Read<Self> {
        let mut sent = Vec::new();
        let width = part.width().ok_or(ProofDecodeError::Length)?;
        sent.try_reserve_exact(width)
            .map_err(|_| ProofDecodeError::Length)?;
        Ok(Self {
            stage,
            message,
            part,
            evidence,
            domain,
            reads: 0,
            sent,
            decoded: 0,
            event: 0,
            position: 0,
            next: 0,
        })
    }

    fn order(&self) -> BinaryJoltVerifierError {
        sumcheck_error(self.stage, "a read out of plan order".to_owned()).into()
    }

    pub fn domain(&mut self) -> &mut D {
        self.domain
    }

    /// Reads the next span, which must have `width` fields, without decoding it.
    pub fn read(&mut self, width: usize) -> Read<&[F128]> {
        if self.part.reads.get(self.reads) != Some(&width) {
            return Err(self.order());
        }
        let start = self.sent.len();
        self.evidence.fields(width, &mut self.sent)?;
        self.reads += 1;
        Ok(self.sent.get(start..).unwrap_or_default())
    }

    /// Reads every remaining span in plan order and lends all the fields read,
    /// undecoded.
    pub fn read_all(&mut self) -> Read<&[F128]> {
        while let Some(&width) = self.part.reads.get(self.reads) {
            self.evidence.fields(width, &mut self.sent)?;
            self.reads += 1;
        }
        Ok(&self.sent)
    }

    /// Decodes the next `width` read fields. The domain receives each sent
    /// event's identity before the first of its fields.
    pub fn decode(&mut self, width: usize) -> Read<Vec<D::Value>> {
        self.check_decode(width)?;
        let mut values = Vec::with_capacity(width);
        for _ in 0..width {
            values.push(self.decode_next()?);
        }
        Ok(values)
    }

    pub fn decode_array<const N: usize>(&mut self) -> Read<[D::Value; N]> {
        self.check_decode(N)?;
        let mut values = std::array::from_fn(|_| self.domain.constant(F128::default()));
        for value in &mut values {
            *value = self.decode_next()?;
        }
        Ok(values)
    }

    fn check_decode(&self, width: usize) -> Read<()> {
        match self.decoded.checked_add(width) {
            Some(end) if end <= self.sent.len() => Ok(()),
            _ => Err(self.order()),
        }
    }

    /// Decodes the next read field, after `check_decode` covered it; an
    /// outstanding `Absorb` before it is out of order.
    fn decode_next(&mut self) -> Read<D::Value> {
        let field = *self.sent.get(self.decoded).ok_or_else(|| self.order())?;
        while self.decoded == self.next {
            let Some(&(action, width)) = self.part.events.get(self.event) else {
                break;
            };
            if action == Action::Absorb {
                return Err(self.order());
            }
            self.event += 1;
            self.position += width;
            let id = claims_event(self.stage, self.message, self.position - width, width);
            if action == Action::Send {
                self.domain.receive(&id);
                self.next += width;
            } else {
                self.domain.step(&id, action);
            }
        }
        self.decoded += 1;
        self.domain.private(field)
    }

    /// Supplies the clear fields of the next event, an `Absorb` of a
    /// hosted-only plan, which takes no read and is bound with the message.
    pub fn absorb(&mut self, fields: &[F128]) -> Read<()> {
        let next = self.part.events.get(self.event);
        if self.decoded != self.sent.len() || next != Some(&(Action::Absorb, fields.len())) {
            return Err(self.order());
        }
        let id = claims_event(self.stage, self.message, self.position, fields.len());
        self.domain.step(&id, Action::Absorb);
        self.event += 1;
        self.position += fields.len();
        self.sent.extend_from_slice(fields);
        self.decoded = self.sent.len();
        self.next = self.decoded;
        Ok(())
    }

    /// Checks that every read was made and decoded and every absorbed event
    /// supplied, and returns the message's bound fields.
    fn close(self) -> Read<Vec<F128>> {
        let part = self.part;
        let events = part.events.get(self.event..).unwrap_or_default();
        if self.reads != self.part.reads.len()
            || self.decoded != self.sent.len()
            || events.iter().any(|&(action, _)| action != Action::Skip)
        {
            return Err(self.order());
        }
        let mut position = self.position;
        for &(action, width) in events {
            let id = claims_event(self.stage, self.message, position, width);
            self.domain.step(&id, action);
            position += width;
        }
        Ok(self.sent)
    }
}

/// A hosted member's endpoint: its point, its weight in the batch equation
/// (coefficient times output scale), and for the deferring member the
/// residual its weighted final claim must equal.
pub struct Endpoint<V> {
    pub point: Vec<F128>,
    pub weight: F128,
    pub residual: Option<V>,
}

/// One hosted member: a family relation the batch verifies inside its tail
/// rounds.
pub trait Hosted<D: StageDomain, I, O> {
    fn degrees(&self) -> &[usize];

    /// The member's input claim, from the batch's checked inputs.
    fn input(&self, inputs: &I, domain: &mut D) -> Read<D::Value>;

    /// The member's final claim at `point`, or `None` when the member defers
    /// it to a later phase. At most one member of a batch defers.
    fn terminal(&self, outputs: &O, point: &[F128], domain: &mut D) -> Read<Option<Sum<D::Value>>>;
}

/// Everything the batch's checks established, after its outputs are bound.
pub struct Checked<I, O, P, V> {
    pub inputs: I,
    pub outputs: O,
    pub points: P,
    pub batch_point: Vec<F128>,
    pub native_offset: usize,
    pub endpoints: Vec<Endpoint<V>>,
    pub prefix: Option<PrefixResult<V>>,
}

/// What [`verify`] returns for batch `B` over domain `D`.
pub type Verified<B, D> = Checked<
    <B as Batch<D>>::Inputs,
    <B as Batch<D>>::Outputs,
    <B as Batch<D>>::Points,
    <D as ClaimDomain<F128>>::Value,
>;

/// The hosted members of a batch in member order.
pub type Members<'b, B, D> =
    Vec<Box<dyn Hosted<D, <B as Batch<D>>::Inputs, <B as Batch<D>>::Outputs> + 'b>>;

/// The declaration of one batch, implemented on its prepared public data.
pub trait Batch<D: StageDomain>: Sized {
    const STAGE: &'static str;
    type Inputs;
    type Points;
    type Outputs;

    /// The native members' degree schedule and windows, relative to the
    /// native block. The prelude's claims and coefficients are unused.
    fn prelude(&self) -> Read<BatchPrelude<F128>>;

    /// The input and output parts of the plan.
    fn parts(&self) -> Read<(Part, Part)>;

    /// The hosted members in member order, built from the batch's shape.
    fn hosted(&self) -> Read<Members<'_, Self, D>> {
        Ok(Vec::new())
    }

    fn mode(&self) -> Mode {
        Mode::Ordinary
    }

    /// The input claims of the prefix gathers, in shape order.
    fn gathers(&self, _inputs: &Self::Inputs) -> Read<Vec<D::Value>> {
        Ok(Vec::new())
    }

    /// Reads, validates and decodes the whole input message. Returns the
    /// typed inputs and the native input claims in member order.
    fn inputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
    ) -> Read<(Self::Inputs, Vec<D::Value>)>;

    /// The opening points at the native point, before any output is read.
    fn points(&self, native_point: &[F128]) -> Read<Self::Points>;

    /// Reads, validates and decodes the whole output message, after the
    /// rounds and before any terminal.
    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        inputs: &Self::Inputs,
        points: &Self::Points,
    ) -> Read<Self::Outputs>;

    /// The native members' final claims in member order, without weights.
    fn native_terminal(
        &self,
        outputs: &Self::Outputs,
        points: &Self::Points,
        domain: &mut D,
    ) -> Read<Vec<Sum<D::Value>>>;

    /// The error of a failed batch equation.
    fn mismatch(&self) -> BinaryJoltVerifierError {
        BinaryJoltVerifierError::TerminalMismatch { batch: Self::STAGE }
    }
}

/// A batch with its hosted members, its merged schedule and its plan, all
/// fixed from public data before the first read.
pub struct Instance<'b, B: Batch<D>, D: StageDomain> {
    batch: &'b B,
    hosted: Members<'b, B, D>,
    prelude: BatchPrelude<F128>,
    native_offset: usize,
    member_offsets: Vec<usize>,
    plan: Plan,
    prefix: Option<prefix::Exit>,
}

impl<'b, B: Batch<D>, D: StageDomain> Instance<'b, B, D> {
    /// Merges the native windows with the tail-aligned hosted members and
    /// attaches the stage and merged rounds to the batch's parts.
    pub fn new(batch: &'b B) -> Read<Self> {
        if let Mode::Prefix {
            shape,
            members,
            degrees,
        } = batch.mode()
        {
            return Self::prefix(batch, shape, members, degrees);
        }
        let native = batch.prelude()?;
        let hosted = batch.hosted()?;
        let degrees = hosted
            .iter()
            .map(|member| member.degrees())
            .collect::<Vec<_>>();
        let hosted_only = native.members.is_empty();
        let schedule = schedule(&native, &degrees)?;
        let offset = schedule.native_offset();
        let window = |&(start, rounds): &(usize, usize)| {
            let shifted = start.checked_add(offset).filter(|&s| {
                s.checked_add(rounds)
                    .is_some_and(|e| e <= schedule.rounds())
            });
            shifted.map(|s| (s, rounds)).ok_or_else(|| {
                sumcheck_error(B::STAGE, "native window outside its schedule".to_owned())
            })
        };
        let mut members = native
            .members
            .iter()
            .map(|member| {
                let windows = member
                    .windows
                    .iter()
                    .map(window)
                    .collect::<Result<_, _>>()?;
                Ok(geometry(windows))
            })
            .collect::<Result<Vec<_>, VerifierError>>()?;
        let member_offsets = schedule.member_offsets().collect::<Vec<_>>();
        members.extend(
            degrees
                .iter()
                .zip(&member_offsets)
                .map(|(degrees, &start)| geometry(vec![(start, degrees.len())])),
        );
        let (inputs, outputs) = batch.parts()?;
        let rounds = schedule.degrees().to_vec();
        let plan = Plan::new(B::STAGE, inputs, rounds, outputs, hosted_only)?;
        let prelude = BatchPrelude::try_new_scheduled(members, schedule.into_schedule())
            .map_err(|source| sumcheck_error(B::STAGE, source.to_string()))?;
        Ok(Self {
            batch,
            hosted,
            prelude,
            native_offset: offset,
            member_offsets,
            plan,
            prefix: None,
        })
    }

    pub fn plan(&self) -> &Plan {
        &self.plan
    }
}

fn schedule(native: &BatchPrelude<F128>, degrees: &[&[usize]]) -> Read<HostSchedule> {
    Ok(if native.members.is_empty() {
        HostSchedule::standalone(degrees)?
    } else {
        HostSchedule::new(&boolean_rounds(native.degree_schedule()), degrees)?
    })
}

/// The plan [`Instance::new`] builds for a batch with this native prelude,
/// hosted members of these degrees, and these parts.
pub fn plan(
    stage: &'static str,
    native: &BatchPrelude<F128>,
    degrees: &[&[usize]],
    (inputs, outputs): (Part, Part),
) -> Read<Plan> {
    let rounds = schedule(native, degrees)?.degrees().to_vec();
    Ok(Plan::new(
        stage,
        inputs,
        rounds,
        outputs,
        native.members.is_empty(),
    )?)
}

fn geometry(windows: Vec<(usize, usize)>) -> BatchMember<F128> {
    BatchMember {
        input_claim: F128::default(),
        coefficient: F128::default(),
        windows,
    }
}

/// Verifies one batch: inputs, then coefficients, rounds, outputs, the batch
/// equation and the output appends. The caller finishes the stage.
pub fn verify<B, D, E>(
    instance: Instance<'_, B, D>,
    evidence: &mut E,
    domain: &mut D,
) -> Read<Verified<B, D>>
where
    B: Batch<D>,
    D: StageDomain,
    E: Evidence<D>,
{
    let Instance {
        batch,
        hosted,
        mut prelude,
        native_offset,
        member_offsets,
        plan,
        prefix: exit,
    } = instance;
    let stage = B::STAGE;
    evidence.admit(&prelude)?;

    let mut wire = Wire::new(stage, Message::Input, plan.inputs(), evidence, domain)?;
    let (inputs, mut claims) = batch.inputs(&mut wire)?;
    let bound = wire.close()?;
    evidence.bind_inputs(&bound);

    for member in &hosted {
        claims.push(member.input(&inputs, domain)?);
    }
    if claims.len() != prelude.members.len() {
        return Err(
            sumcheck_error(stage, "input claims do not match the members".to_owned()).into(),
        );
    }
    let exit = match &exit {
        Some(exit) => Some((exit, prefix::gathers(exit, batch, &inputs)?)),
        None => None,
    };
    let mut claim = domain.constant(F128::default());
    for (member, input) in prelude.members.iter_mut().zip(&claims) {
        domain.record_scalar("claim.input", input);
        member.coefficient = evidence.draw(stage)?;
        claim = domain.add(&claim, &domain.scale(input, member.coefficient));
    }
    let (point, value, prefix) = if let Some(exit) = exit {
        let (point, value, prefix) = prefix::reduce::<B, _, _>(exit, claim, evidence, domain)?;
        (point, value, Some(prefix))
    } else {
        record!(message("round"));
        let schedule = prelude.degree_schedule();
        let (point, value) = evidence.rounds(stage, schedule, claim, domain)?;
        (point, value, None)
    };
    domain.record_reduction(&value, &point);

    let points = batch.points(point.get(native_offset..).unwrap_or_default())?;
    let mut wire = Wire::new(stage, Message::Output, plan.outputs(), evidence, domain)?;
    let outputs = batch.outputs(&mut wire, &inputs, &points)?;
    let bound = wire.close()?;

    let endpoints = {
        #[cfg(all(target_os = "zkvm", feature = "node-row-profile"))]
        let _phase = Span::enter(RowPhase::Terminal);
        let weights = prelude
            .member_output_scales(&point)
            .map_err(|source| sumcheck_error(stage, source.to_string()))?
            .zip(&prelude.members)
            .map(|(scale, member)| member.coefficient * scale)
            .collect::<Vec<_>>();
        let native_terms = batch.native_terminal(&outputs, &points, domain)?;
        if native_terms.len().checked_add(hosted.len()) != Some(weights.len()) {
            return Err(sumcheck_error(
                stage,
                "final-claim terms do not match the batch members".to_owned(),
            )
            .into());
        }
        let mut weights = weights.into_iter();
        let mut terms: Vec<_> = native_terms.into_iter().zip(weights.by_ref()).collect();
        let mut endpoints = Vec::with_capacity(hosted.len());
        let mut deferred = None;
        for ((member, start), weight) in hosted.iter().zip(member_offsets).zip(weights) {
            let at = point.get(start..).unwrap_or_default();
            match member.terminal(&outputs, at, domain)? {
                Some(term) => terms.push((term, weight)),
                None if deferred.is_none() => deferred = Some(endpoints.len()),
                None => {
                    return Err(sumcheck_error(
                        stage,
                        "more than one hosted member defers its final claim".to_owned(),
                    )
                    .into())
                }
            }
            endpoints.push(Endpoint {
                point: at.to_vec(),
                weight,
                residual: None,
            });
        }
        let mut expected = Sum::new(domain.constant(F128::default()));
        for (term, weight) in &terms {
            expected.include(domain, term, *weight);
        }
        domain.record_scalar("claim.expected", &expected.affine);
        let mismatch = |e| D::error(e, || evidence.mismatch(batch.mismatch()));
        match deferred.and_then(|index| endpoints.get_mut(index)) {
            Some(endpoint) => {
                endpoint.residual = Some(expected.close(domain, &value).map_err(mismatch)?);
            }
            None => expected.check(domain, &value).map_err(mismatch)?,
        }
        endpoints
    };
    append_output_values(evidence.transcript(), &bound);
    evidence.exhausted()?;
    Ok(Checked {
        inputs,
        outputs,
        points,
        batch_point: point,
        native_offset,
        endpoints,
        prefix,
    })
}

mod prefix;
pub use prefix::{Mode, PrefixResult};

#[cfg(any(test, feature = "test-utils"))]
mod standalone;
#[cfg(any(test, feature = "test-utils"))]
pub use standalone::{standalone_plan, HostedOnly, Member};

#[cfg(test)]
mod tests;
