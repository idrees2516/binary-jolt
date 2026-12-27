use std::borrow::{Borrow, Cow};
use std::ops::Range;

use jolt_field::{Field, Ring, Zero, F128};
use jolt_poly::WireFormat;
use jolt_transcript::{ClearDomain, FieldTranscript, PrivateChannel, ProverTranscript};
use spongefish::{DuplexSpongeInit, ProverState};

use super::{
    Channel, ClaimExit, EndState, Error, Failure, FieldPredicate, FieldSource, Mismatch, Op,
    OpSink, Output, ProducerInputs, Recorded, ReducedClaim, RoundEncoding, RoundForm, RoundMessage,
    Run, RunRecords, Schedule, ValueRange, Values,
};
use crate::event::{Encoding, Message, Numbered, Sends};
use crate::{prepare_public_grind, LaneKeccak};

#[path = "round.rs"]
mod round;

/// Execute the schedule on the host and record every output needed for replay.
/// The transcript must use the native word-aligned lane protocol. An error may leave
/// the transcript and values partly advanced.
pub fn run_host<R: DuplexSpongeInit<U = u8> + Send>(
    schedule: &Schedule,
    transcript: &mut (impl FieldTranscript<F128>
              + ProverTranscript
              + Borrow<ProverState<LaneKeccak, R>>),
    values: &mut Values,
    sink: &mut dyn OpSink,
) -> Result<Run, Error> {
    let (records, _) = run_host_with(schedule, transcript, values, sink, grind_native, &mut ())?;
    let end_state = EndState::capture((*transcript).borrow())
        .map_err(|kind| Error::new(schedule.ops.len(), kind))?;
    Ok(Run { records, end_state })
}

/// Execute a proving schedule and emit each transmitted payload at its absorb.
pub fn run_host_stream<R: DuplexSpongeInit<U = u8> + Send>(
    schedule: &Schedule,
    transcript: &mut (impl FieldTranscript<F128>
              + ProverTranscript
              + Borrow<ProverState<LaneKeccak, R>>),
    values: &mut Values,
    sink: &mut dyn OpSink,
    out: &mut Output,
) -> Result<Run, Error> {
    let (records, _) = run_host_with(schedule, transcript, values, sink, grind_native, out)?;
    let end_state = EndState::capture((*transcript).borrow())
        .map_err(|kind| Error::new(schedule.ops.len(), kind))?;
    Ok(Run { records, end_state })
}

/// Execute the schedule through the caller's transcript and return its records
/// and any reduced claim. An error may leave the transcript and values partly advanced.
pub fn run_host_transcript<T: FieldTranscript<F128> + ProverTranscript>(
    schedule: &Schedule,
    transcript: &mut T,
    values: &mut Values,
    sink: &mut dyn OpSink,
) -> Result<(RunRecords, Option<ReducedClaim>), Error> {
    run_host_with(
        schedule,
        transcript,
        values,
        sink,
        grind_transcript,
        &mut (),
    )
}

/// Execute the schedule through the caller's transcript and return its records
/// and any reduced claim. An error may leave the transcript and values partly advanced.
pub fn run_host_transcript_stream<T: FieldTranscript<F128> + ProverTranscript>(
    schedule: &Schedule,
    transcript: &mut T,
    values: &mut Values,
    sink: &mut dyn OpSink,
    out: &mut Output,
) -> Result<(RunRecords, Option<ReducedClaim>), Error> {
    run_host_with(schedule, transcript, values, sink, grind_transcript, out)
}

/// Executes a range of operations while retaining the reduction and records,
/// and writes to `target`. Resume at the next operation with the same
/// schedule, values, reduction, records and target.
pub fn run_host_segment<T: FieldTranscript<F128> + ProverTranscript>(
    schedule: &Schedule,
    ops: Range<usize>,
    transcript: &mut T,
    values: &mut Values,
    sink: &mut dyn OpSink,
    state: (&mut Reduction, &mut RunRecords),
    target: &mut (impl Target + ?Sized),
) -> Result<(), Error> {
    let (reduction, records) = state;
    execute_ops(
        schedule,
        ops,
        transcript,
        values,
        &mut Exchange::Host {
            sink,
            records,
            grind: grind_transcript,
        },
        reduction,
        target,
    )
}

/// Execute a grind-free schedule through a field transcript. A scheduled grind
/// returns `GrindUnavailable` at its operation index before any effects.
pub fn run_host_field<T: FieldTranscript<F128>>(
    schedule: &Schedule,
    transcript: &mut T,
    values: &mut Values,
    sink: &mut dyn OpSink,
) -> Result<(RunRecords, Option<ReducedClaim>), Error> {
    if let Some(index) = schedule
        .ops
        .iter()
        .position(|op| matches!(op, Op::Grind { .. }))
    {
        return Err(Error::new(index, Failure::GrindUnavailable));
    }
    run_host_with(
        schedule,
        transcript,
        values,
        sink,
        |_, _, _, _| Err(Failure::GrindUnavailable),
        &mut (),
    )
}

type HostGrind<T> = fn(&mut T, &mut dyn OpSink, usize, u32) -> Result<Option<u64>, Failure>;

fn grind_transcript<T: ProverTranscript>(
    transcript: &mut T,
    _: &mut dyn OpSink,
    _: usize,
    bits: u32,
) -> Result<Option<u64>, Failure> {
    transcript.public_grind(bits).map_err(|_| Failure::Nonce)
}

fn run_host_with<T: FieldTranscript<F128>>(
    schedule: &Schedule,
    transcript: &mut T,
    values: &mut Values,
    sink: &mut dyn OpSink,
    grind: HostGrind<T>,
    target: &mut impl Target,
) -> Result<(RunRecords, Option<ReducedClaim>), Error> {
    let mut records = RunRecords::default();
    let reduced = execute(
        schedule,
        transcript,
        values,
        &mut Exchange::Host {
            sink,
            records: &mut records,
            grind,
        },
        target,
    )?;
    Ok((records, reduced))
}

fn grind_native<R: DuplexSpongeInit<U = u8> + Send>(
    transcript: &mut (impl ProverTranscript + Borrow<ProverState<LaneKeccak, R>>),
    sink: &mut dyn OpSink,
    op_index: usize,
    bits: u32,
) -> Result<Option<u64>, Failure> {
    // Zero difficulty draws no nonce, so the producer is not asked for one.
    if bits == 0 {
        return Ok(None);
    }
    let pow =
        prepare_public_grind((*transcript).borrow()).map_err(|_| Failure::SnapshotAlignment)?;
    if let Some(nonce) = sink.grind_nonce(op_index, bits, &pow)? {
        let nonce = Some(nonce);
        transcript
            .check_submitted_public_grind(bits, nonce)
            .map_err(|_| Failure::Nonce)?;
        Ok(nonce)
    } else {
        transcript.public_grind(bits).map_err(|_| Failure::Nonce)
    }
}

/// Replay a backend receipt against the same trusted initial slots and transcript.
/// Discard the batch if the check fails, as the transcript may have advanced.
/// Returns the host's claim and point when the schedule initialized a running claim.
/// Seed digest slots with the expected roots, including roots carried by the proof.
/// Supply the proof's wire coefficients in scheduled round order, including any
/// padding in the proof. The evaluator supplies the expected value of each computed
/// field from the current slots and the checked receipt prefix.
pub fn replay<R: DuplexSpongeInit<U = u8> + Send>(
    schedule: &Schedule,
    transcript: &mut (impl FieldTranscript<F128>
              + ProverTranscript
              + Borrow<ProverState<LaneKeccak, R>>),
    values: &mut Values,
    run: &Run,
    proof_round_fields: &[F128],
    evaluate: impl FnMut(u32, ProducerInputs<'_>) -> Result<F128, Failure>,
) -> Result<Option<ReducedClaim>, Mismatch> {
    replay_with(
        schedule,
        transcript,
        values,
        run,
        proof_round_fields,
        evaluate,
        &mut (),
    )
}

/// Check a device receipt and write the checked payloads in host execution order.
pub fn replay_stream<R: DuplexSpongeInit<U = u8> + Send>(
    schedule: &Schedule,
    transcript: &mut (impl FieldTranscript<F128>
              + ProverTranscript
              + Borrow<ProverState<LaneKeccak, R>>),
    values: &mut Values,
    run: &Run,
    proof_round_fields: &[F128],
    evaluate: impl FnMut(u32, ProducerInputs<'_>) -> Result<F128, Failure>,
    out: &mut Output,
) -> Result<Option<ReducedClaim>, Mismatch> {
    replay_with(
        schedule,
        transcript,
        values,
        run,
        proof_round_fields,
        evaluate,
        out,
    )
}

/// Replay a batch whose transmitted inputs and outputs form a subset of its
/// absorbed fields. The predicate sees each field's source and schedule slot
/// in absorb order. Rounds, digests and nonces are always transmitted.
pub fn replay_filtered<R: DuplexSpongeInit<U = u8> + Send>(
    schedule: &Schedule,
    transcript: &mut (impl FieldTranscript<F128>
              + ProverTranscript
              + Borrow<ProverState<LaneKeccak, R>>),
    values: &mut Values,
    run: &Run,
    proof_round_fields: &[F128],
    evaluate: impl FnMut(u32, ProducerInputs<'_>) -> Result<F128, Failure>,
    (out, send): (&mut Output, impl FnMut(FieldSource, u32) -> bool),
) -> Result<Option<ReducedClaim>, Mismatch> {
    replay_with(
        schedule,
        transcript,
        values,
        run,
        proof_round_fields,
        evaluate,
        &mut Filtered(out, send),
    )
}

/// Where an execution writes the fields it binds. The type decides whether a
/// written vector passes through a send sink: an opening writes to a bare
/// [`Output`], a stage through [`Stage`], and `()` writes nothing.
pub trait Target {
    /// The wire, absent for a run that only advances the transcript.
    fn wire(&mut self) -> Option<&mut Output>;

    /// The wire and the sink of a stage, which a writer beside the run shares.
    fn stream(&mut self) -> Option<(&mut Output, &mut dyn Sends<F128>)> {
        None
    }

    /// Writes the transmitted fields of an absorb whose first slot is `start`
    /// and returns the fields to bind.
    fn absorb<'f>(
        &mut self,
        source: FieldSource,
        _start: u32,
        _encoding: Encoding,
        fields: &'f [F128],
    ) -> Cow<'f, [F128]> {
        if let (FieldSource::Computed, Some(out)) = (source, self.wire()) {
            out.fields("computed", fields);
        }
        Cow::Borrowed(fields)
    }

    /// Writes one round message and returns the fields to bind.
    fn round<'f>(&mut self, _encoding: Encoding, fields: &'f [F128]) -> Cow<'f, [F128]> {
        if let Some(out) = self.wire() {
            out.fields("round", fields);
        }
        Cow::Borrowed(fields)
    }
}

impl Target for () {
    fn wire(&mut self) -> Option<&mut Output> {
        None
    }
}

impl Target for Output {
    fn wire(&mut self) -> Option<&mut Output> {
        Some(self)
    }
}

/// Writes each absorbed field that the predicate selects by source and slot.
struct Filtered<'a, F>(&'a mut Output, F);

impl<F: FnMut(FieldSource, u32) -> bool> Target for Filtered<'_, F> {
    fn wire(&mut self) -> Option<&mut Output> {
        Some(self.0)
    }

    fn absorb<'f>(
        &mut self,
        source: FieldSource,
        start: u32,
        _: Encoding,
        fields: &'f [F128],
    ) -> Cow<'f, [F128]> {
        for (slot, value) in (start..).zip(fields) {
            if (self.1)(source, slot) {
                self.0.fields("claim", std::slice::from_ref(value));
            }
        }
        Cow::Borrowed(fields)
    }
}

/// A stage's target: each computed absorb and each round passes once through
/// the send sink under the stage's next identity, and the wire and transcript
/// take the returned fields.
pub struct Stage<'a> {
    out: &'a mut Output,
    sends: &'a mut dyn Sends<F128>,
    events: Numbered<'static>,
}

impl<'a> Stage<'a> {
    /// Sends through `sends` under identities of `stage`.
    pub fn new(out: &'a mut Output, sends: &'a mut dyn Sends<F128>, stage: &'static str) -> Self {
        Self {
            out,
            sends,
            events: Numbered::new(stage),
        }
    }

    fn send<'f>(
        &mut self,
        message: Message,
        encoding: Encoding,
        fields: &'f [F128],
    ) -> Cow<'f, [F128]> {
        let event = self.events.next(message, encoding, fields.len());
        let sent = self.sends.send(&event, fields);
        self.out.fields(self.events.stage(), &sent);
        sent
    }
}

impl Target for Stage<'_> {
    fn wire(&mut self) -> Option<&mut Output> {
        Some(self.out)
    }

    fn stream(&mut self) -> Option<(&mut Output, &mut dyn Sends<F128>)> {
        Some((self.out, self.sends))
    }

    fn absorb<'f>(
        &mut self,
        source: FieldSource,
        _: u32,
        encoding: Encoding,
        fields: &'f [F128],
    ) -> Cow<'f, [F128]> {
        match source {
            FieldSource::Computed => self.send(Message::Output, encoding, fields),
            FieldSource::Slots => Cow::Borrowed(fields),
        }
    }

    fn round<'f>(&mut self, encoding: Encoding, fields: &'f [F128]) -> Cow<'f, [F128]> {
        self.send(Message::Round, encoding, fields)
    }
}

fn replay_with<R: DuplexSpongeInit<U = u8> + Send>(
    schedule: &Schedule,
    transcript: &mut (impl FieldTranscript<F128>
              + ProverTranscript
              + Borrow<ProverState<LaneKeccak, R>>),
    values: &mut Values,
    run: &Run,
    proof_round_fields: &[F128],
    mut evaluate: impl FnMut(u32, ProducerInputs<'_>) -> Result<F128, Failure>,
    target: &mut impl Target,
) -> Result<Option<ReducedClaim>, Mismatch> {
    let mut receipt = Receipt {
        all: run.records.recorded(),
        remaining: run.records.recorded(),
        proof_round_fields,
    };
    let reduced = execute(
        schedule,
        transcript,
        values,
        &mut Exchange::Replay {
            receipt: &mut receipt,
            evaluate: &mut evaluate,
        },
        target,
    )
    .map_err(Mismatch)?;
    if !receipt.is_consumed() {
        return Err(Mismatch(Error::new(
            schedule.ops.len(),
            Failure::ExtraRecord,
        )));
    }
    let end = schedule.ops.len();
    let host = EndState::capture((*transcript).borrow())
        .map_err(|kind| Mismatch(Error::new(end, kind)))?;
    if host != run.end_state {
        return Err(Mismatch(Error::new(end, Failure::EndState)));
    }
    Ok(reduced)
}

impl EndState {
    /// The live public sponge of `transcript`, where a device run of a schedule starts.
    pub fn capture<R: DuplexSpongeInit<U = u8>>(
        transcript: &ProverState<LaneKeccak, R>,
    ) -> Result<Self, Failure> {
        let (absorb_pos, squeeze_pos) = transcript.duplex_sponge_state.positions();
        let snapshot = prepare_public_grind(transcript).map_err(|_| Failure::SnapshotAlignment)?;
        Ok(Self {
            lanes: *snapshot.lanes(),
            absorb_pos,
            squeeze_pos,
        })
    }
}

fn execute<T: FieldTranscript<F128>>(
    schedule: &Schedule,
    transcript: &mut T,
    values: &mut Values,
    exchange: &mut Exchange<'_, '_, T>,
    target: &mut impl Target,
) -> Result<Option<ReducedClaim>, Error> {
    let mut reduction = Reduction::default();
    execute_ops(
        schedule,
        0..schedule.ops.len(),
        transcript,
        values,
        exchange,
        &mut reduction,
        target,
    )?;
    Ok(reduction.claim.map(|value| ReducedClaim {
        value,
        point: reduction.point,
        exits: reduction.exits,
    }))
}

fn execute_ops<T: FieldTranscript<F128>>(
    schedule: &Schedule,
    ops: Range<usize>,
    transcript: &mut T,
    values: &mut Values,
    exchange: &mut Exchange<'_, '_, T>,
    reduction: &mut Reduction,
    target: &mut (impl Target + ?Sized),
) -> Result<(), Error> {
    if values.fields.len() != schedule.values as usize
        || values.digests.len() != schedule.digests as usize
    {
        return Err(Error::new(0, Failure::TableShape));
    }
    let start = ops.start;
    let ops = schedule
        .ops
        .get(ops)
        .ok_or_else(|| Error::new(start, Failure::TableShape))?;
    for (i, op) in (start..).zip(ops) {
        let mut execute_op = || -> Result<(), Failure> {
            match *op {
                Op::Label(label) => transcript.append_values(label),
                Op::AbsorbWord(word) => exchange.absorb_word(transcript, word)?,
                Op::AbsorbBytes(bytes) => transcript.append_bytes(bytes),
                Op::Absorb {
                    channel,
                    values: range,
                    source,
                } => {
                    if source == FieldSource::Computed {
                        let slots = range.indices().ok_or(Failure::ValueRange(range))?;
                        for index in slots {
                            let value = exchange.computed(index as u32, values)?;
                            values.set_field(index as u32, value)?;
                        }
                    }
                    let encoding = match channel {
                        Channel::Private => Encoding::Vector,
                        Channel::Public => Encoding::Claims,
                    };
                    let sent = target.absorb(source, range.start, encoding, values.read(range)?);
                    let fields = sent.as_ref();
                    let mut append = |fields: &[F128]| match channel {
                        Channel::Private => transcript.append_private(fields),
                        Channel::Public => transcript.append_values(fields),
                    };
                    let mut offset = 0;
                    for skipped in values.derived_ranges() {
                        let clip = |slot: u32| {
                            (slot.saturating_sub(range.start) as usize).min(fields.len())
                        };
                        let first = clip(skipped.start);
                        if first > offset {
                            append(
                                fields
                                    .get(offset..first)
                                    .ok_or(Failure::ValueRange(range))?,
                            );
                        }
                        offset = clip(skipped.start + skipped.len);
                    }
                    if offset < fields.len() || fields.is_empty() {
                        append(fields.get(offset..).ok_or(Failure::ValueRange(range))?);
                    }
                }
                Op::AbsorbRound {
                    round,
                    form,
                    encoding,
                } => {
                    let format = match form {
                        RoundForm::Plain { .. } => WireFormat::Compressed,
                        RoundForm::EqualityFactored { coordinate } => WireFormat::EqFactored {
                            tau: values.read_field(coordinate)?,
                        },
                    };
                    let claim = if let Some(claim) = reduction.claim {
                        claim
                    } else {
                        let batch = schedule.claim.ok_or(Failure::ClaimShape)?;
                        // Binary-field zero extension preserves each member's input claim.
                        F128::dot_product(
                            values.read(batch.inputs)?,
                            values.read(batch.coefficients)?,
                        )
                    };
                    let message = exchange.round(round, form, values)?;
                    message.check_claim(format, claim)?;
                    let framing = match encoding {
                        RoundEncoding::Private => Encoding::ScheduledRound,
                        RoundEncoding::PublicWords { .. } => Encoding::Claims,
                    };
                    let sent = target.round(framing, &message.compressed);
                    match encoding {
                        RoundEncoding::Private => transcript.append_private(&sent),
                        RoundEncoding::PublicWords { prefix } => {
                            for field in sent.iter() {
                                exchange.absorb_word(transcript, prefix)?;
                                transcript.append(field);
                            }
                        }
                    }
                    exchange.record_round(message);
                    reduction.pending = Some((format, claim));
                }
                Op::AbsorbDigest { digest } => {
                    let slot = values
                        .digests
                        .get(digest as usize)
                        .copied()
                        .ok_or(Failure::DigestSlot(digest))?;
                    let value = exchange.digest(digest, slot, values)?;
                    *values
                        .digests
                        .get_mut(digest as usize)
                        .ok_or(Failure::DigestSlot(digest))? = Some(value);
                    if let Some(out) = target.wire() {
                        out.append("root", "digest", &value);
                    }
                    transcript.append(&value);
                }
                Op::Grind { bits, .. } => {
                    let nonce = exchange.grind(transcript, i, bits)?;
                    if let (Some(out), Some(word)) = (target.wire(), nonce) {
                        out.append("grind", "nonce", &word.to_le_bytes());
                    }
                }
                Op::Squeeze { into } => {
                    for slot in values.write(into)? {
                        let challenge = exchange.draw_field(transcript)?;
                        *slot = challenge;
                        reduction.bind(challenge, exchange)?;
                    }
                    values.mark_initialized(into)?;
                }
                Op::SqueezeFiltered {
                    into,
                    predicate,
                    max_draws,
                } => {
                    let challenge = exchange.draw_filtered(transcript, predicate, max_draws)?;
                    values.set_field(into, challenge)?;
                    reduction.bind(challenge, exchange)?;
                }
                Op::SqueezeIndices { count, bits, into } => {
                    let mask = u32::MAX.checked_shr(u32::BITS - bits).unwrap_or_default();
                    let into = ValueRange {
                        start: into,
                        len: count,
                    };
                    for slots in values.write(into)?.chunks_mut(4) {
                        // WHIR keeps the requested prefix of the last 16-byte draw.
                        let challenge = transcript.challenge().map_err(|_| Failure::Challenge)?;
                        let bytes = challenge.to_raw().to_le_bytes();
                        for (slot, word) in slots.iter_mut().zip(bytes.as_chunks::<4>().0) {
                            let index = u32::from_le_bytes(*word) & mask;
                            let value = F128::from_raw(u128::from(index));
                            exchange.squeeze(value)?;
                            *slot = value;
                        }
                    }
                    values.mark_initialized(into)?;
                }
                Op::RestartClaim { from } => {
                    let native = values.read_field(from)?;
                    reduction.exits.push(ClaimExit {
                        prefix_len: reduction.point.len(),
                        prefix_claim: reduction.claim.ok_or(Failure::ClaimRestart)?,
                        native_claim: native,
                    });
                    reduction.claim = Some(native);
                }
                Op::InitClaim { from, source } => {
                    if source == FieldSource::Computed {
                        let value = exchange.computed(from, values)?;
                        values.set_field(from, value)?;
                    }
                    reduction.claim = Some(values.read_field(from)?);
                }
                Op::Compute { task } => {
                    if let Exchange::Host { sink, records, .. } = exchange {
                        let inputs = ProducerInputs {
                            values,
                            recorded: records.recorded(),
                        };
                        match target.wire() {
                            Some(out) => sink.compute_stream(task, inputs, out)?,
                            None => sink.compute(task, inputs)?,
                        }
                    }
                }
            }
            Ok(())
        };
        execute_op().map_err(|kind| Error::new(i, kind))?;
    }
    Ok(())
}

/// The running claim, point and pending round between transcript operations.
#[derive(Default)]
pub struct Reduction {
    claim: Option<F128>,
    pending: Option<(WireFormat<F128>, F128)>,
    point: Vec<F128>,
    exits: Vec<ClaimExit>,
}

impl Reduction {
    fn bind<T: FieldTranscript<F128>>(
        &mut self,
        challenge: F128,
        exchange: &Exchange<'_, '_, T>,
    ) -> Result<(), Failure> {
        if let Some((format, claim)) = self.pending.take() {
            let message = exchange.last_round().ok_or(Failure::MissingRecord)?;
            self.point.push(challenge);
            self.claim = Some(
                round::evaluate(&ClearDomain, format, &message.compressed, &claim, challenge)
                    .ok_or(Failure::RoundWidth)?,
            );
        }
        Ok(())
    }
}

impl RoundMessage {
    fn check_claim(&self, format: WireFormat<F128>, claim: F128) -> Result<(), Failure> {
        let expected = round::omitted(&ClearDomain, format, &self.compressed, &claim)
            .ok_or(Failure::RoundWidth)?;
        if self.omitted == expected {
            Ok(())
        } else {
            Err(Failure::RoundSum)
        }
    }
}

impl Values {
    fn set_field(&mut self, slot: u32, value: F128) -> Result<(), Failure> {
        let range = ValueRange::single(slot);
        *self
            .write(range)?
            .first_mut()
            .ok_or(Failure::ValueRange(range))? = value;
        self.mark_initialized(range)
    }

    fn write(&mut self, range: ValueRange) -> Result<&mut [F128], Failure> {
        self.fields
            .get_mut(range.indices().ok_or(Failure::ValueRange(range))?)
            .ok_or(Failure::ValueRange(range))
    }

    fn mark_initialized(&mut self, range: ValueRange) -> Result<(), Failure> {
        self.initialized
            .get_mut(range.indices().ok_or(Failure::ValueRange(range))?)
            .ok_or(Failure::ValueRange(range))?
            .fill(true);
        Ok(())
    }
}

struct Receipt<'a> {
    all: Recorded<'a>,
    remaining: Recorded<'a>,
    proof_round_fields: &'a [F128],
}

impl<'a> Receipt<'a> {
    fn checked(&self) -> Recorded<'a> {
        fn prefix<'b, T>(all: &'b [T], remaining: &[T]) -> &'b [T] {
            all.len()
                .checked_sub(remaining.len())
                .and_then(|count| all.get(..count))
                .unwrap_or_default()
        }

        let all = self.all;
        let remaining = self.remaining;
        Recorded {
            rounds: prefix(all.rounds, remaining.rounds),
            nonces: prefix(all.nonces, remaining.nonces),
            squeezed: prefix(all.squeezed, remaining.squeezed),
            digests: prefix(all.digests, remaining.digests),
            computed: prefix(all.computed, remaining.computed),
            words: prefix(all.words, remaining.words),
        }
    }

    fn is_consumed(&self) -> bool {
        let remaining = self.remaining;
        remaining.rounds.is_empty()
            && remaining.nonces.is_empty()
            && remaining.squeezed.is_empty()
            && remaining.digests.is_empty()
            && remaining.computed.is_empty()
            && remaining.words.is_empty()
            && self.proof_round_fields.is_empty()
    }
}

fn take<'a, T>(remaining: &mut &'a [T]) -> Result<&'a T, Failure> {
    let (entry, tail) = remaining.split_first().ok_or(Failure::MissingRecord)?;
    *remaining = tail;
    Ok(entry)
}

fn check_record<T: PartialEq + ?Sized>(
    actual: &T,
    expected: &T,
    mismatch: Failure,
) -> Result<(), Failure> {
    if actual == expected {
        Ok(())
    } else {
        Err(mismatch)
    }
}

enum Exchange<'a, 'r, T> {
    Host {
        sink: &'a mut dyn OpSink,
        records: &'a mut RunRecords,
        grind: HostGrind<T>,
    },
    Replay {
        receipt: &'a mut Receipt<'r>,
        evaluate: &'a mut dyn FnMut(u32, ProducerInputs<'_>) -> Result<F128, Failure>,
    },
}

impl<'r, T: FieldTranscript<F128>> Exchange<'_, 'r, T> {
    fn round(
        &mut self,
        round: u32,
        form: RoundForm,
        values: &Values,
    ) -> Result<Cow<'r, RoundMessage>, Failure> {
        let width = form.wire_width();
        match self {
            Self::Host { sink, records, .. } => {
                let mut message = sink.round_message(
                    round,
                    ProducerInputs {
                        values,
                        recorded: records.recorded(),
                    },
                )?;
                match form {
                    RoundForm::Plain { .. } => {
                        if message
                            .compressed
                            .iter()
                            .skip(width)
                            .any(|value| !value.is_zero())
                        {
                            return Err(Failure::RoundWidth);
                        }
                        message
                            .compressed
                            .try_reserve_exact(width.saturating_sub(message.compressed.len()))
                            .map_err(|_| Failure::DegreeWidth)?;
                        message.compressed.resize(width, F128::zero());
                    }
                    RoundForm::EqualityFactored { .. } => {
                        if message.compressed.len() != width {
                            return Err(Failure::RoundWidth);
                        }
                    }
                }
                Ok(Cow::Owned(message))
            }
            Self::Replay { receipt, .. } => {
                let message = take(&mut receipt.remaining.rounds)?;
                if message.compressed.len() != width {
                    return Err(Failure::RoundWidth);
                }
                let (expected, tail) = receipt
                    .proof_round_fields
                    .split_at_checked(width)
                    .ok_or(Failure::MissingRecord)?;
                check_record(
                    message.compressed.as_slice(),
                    expected,
                    Failure::RoundFields,
                )?;
                receipt.proof_round_fields = tail;
                Ok(Cow::Borrowed(message))
            }
        }
    }

    fn computed(&mut self, slot: u32, values: &Values) -> Result<F128, Failure> {
        match self {
            Self::Host { sink, records, .. } => {
                let value = sink.computed_field(
                    slot,
                    ProducerInputs {
                        values,
                        recorded: records.recorded(),
                    },
                )?;
                records.computed.push(value);
                Ok(value)
            }
            Self::Replay { receipt, evaluate } => {
                let recorded = receipt.checked();
                let actual = take(&mut receipt.remaining.computed)?;
                let expected = evaluate(slot, ProducerInputs { values, recorded })?;
                check_record(actual, &expected, Failure::ComputedValue)?;
                Ok(expected)
            }
        }
    }

    fn record_round(&mut self, message: Cow<'r, RoundMessage>) {
        if let Self::Host { records, .. } = self {
            records.rounds.push(message.into_owned());
        }
    }

    fn last_round(&self) -> Option<&RoundMessage> {
        match self {
            Self::Host { records, .. } => records.rounds.last(),
            Self::Replay { receipt, .. } => receipt.checked().rounds.last(),
        }
    }

    fn absorb_word(&mut self, transcript: &mut T, word: u64) -> Result<(), Failure> {
        match self {
            Self::Host { records, .. } => records.words.push(word),
            Self::Replay { receipt, .. } => {
                check_record(
                    take(&mut receipt.remaining.words)?,
                    &word,
                    Failure::FramingWord,
                )?;
            }
        }
        transcript.append(&word);
        Ok(())
    }

    fn grind(
        &mut self,
        transcript: &mut T,
        op_index: usize,
        bits: u32,
    ) -> Result<Option<u64>, Failure> {
        match self {
            Self::Host {
                sink,
                records,
                grind,
            } => {
                let nonce = grind(transcript, *sink, op_index, bits)?;
                records.nonces.push(nonce);
                Ok(nonce)
            }
            Self::Replay { receipt, .. } => {
                let nonce = *take(&mut receipt.remaining.nonces)?;
                transcript
                    .check_submitted_public_grind(bits, nonce)
                    .map_err(|_| Failure::Nonce)?;
                Ok(nonce)
            }
        }
    }

    fn digest(
        &mut self,
        slot: u32,
        known: Option<[u8; 32]>,
        values: &Values,
    ) -> Result<[u8; 32], Failure> {
        match self {
            Self::Host { sink, records, .. } => {
                let digest = match known {
                    Some(digest) => digest,
                    None => sink.computed_digest(
                        slot,
                        ProducerInputs {
                            values,
                            recorded: records.recorded(),
                        },
                    )?,
                };
                records.digests.push(digest);
                Ok(digest)
            }
            Self::Replay { receipt, .. } => {
                let digest = known.ok_or(Failure::UnsetDigest(slot))?;
                check_record(
                    take(&mut receipt.remaining.digests)?,
                    &digest,
                    Failure::Digest,
                )?;
                Ok(digest)
            }
        }
    }

    fn draw_field(&mut self, transcript: &mut impl FieldTranscript<F128>) -> Result<F128, Failure> {
        let challenge = transcript.challenge().map_err(|_| Failure::Challenge)?;
        self.squeeze(challenge)?;
        Ok(challenge)
    }

    fn draw_filtered(
        &mut self,
        transcript: &mut impl FieldTranscript<F128>,
        predicate: FieldPredicate,
        max_draws: u32,
    ) -> Result<F128, Failure> {
        for _ in 0..max_draws {
            let challenge = self.draw_field(transcript)?;
            let accepted = match predicate {
                FieldPredicate::OutsideSubfield64 => {
                    (0..64).fold(challenge, |power, _| power.square()) != challenge
                }
            };
            if accepted {
                return Ok(challenge);
            }
        }
        Err(Failure::DrawExhausted)
    }

    fn squeeze(&mut self, value: F128) -> Result<(), Failure> {
        match self {
            Self::Host { records, .. } => records.squeezed.push(value),
            Self::Replay { receipt, .. } => {
                check_record(
                    take(&mut receipt.remaining.squeezed)?,
                    &value,
                    Failure::Squeeze,
                )?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[expect(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "tests assert fixture geometry and successful operations"
)]
mod tests;
