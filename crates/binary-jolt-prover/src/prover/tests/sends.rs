use super::fixture::{self, Prepared};
use super::{admit, prove_typed, zbc_singleton, SourcePreparation};
use crate::backend::BinaryJoltBackend;
use crate::commitment::transparent::TransparentBits;
use crate::commitment::BitsCommitmentProver;
use crate::error::BinaryJoltProverError;
use crate::plane::BinaryJoltWitness;
use crate::prover::backend::{prepare_router_cycles, SinkBackend, StageSink};
use crate::prover::ProverPreprocessing;
use crate::recorder::{claims, Step, Steps, StreamRecorder};
use crate::stages::hosted::gf::{self, Forms};
use crate::stages::hosted::{HostedProver, HostedRecorder};
use crate::stages::router::cycles::{PreparedRouterCycles, RouterCyclesBatchSumchecks};
use crate::stages::router::slots as router_slots;
use crate::stages::spartan::lane;
use crate::state::{CycleMembers, HostCycles, HostMembers, MemberGroup};
use binary_jolt_arith::integer::MOpcode;
use binary_jolt_arith::{Addon, Configuration, FamilyKind, TraceExponent};
use binary_jolt_transcript::event::{
    Action, Checked, ClearSends, Encoding, EventId, Message, Sends,
};
use binary_jolt_transcript::schedule::Output;
use binary_jolt_transcript::sumcheck::{append_scheduled_round, BinaryDegreeSchedule};
use binary_jolt_transcript::ScriptedLaneInspection;
use binary_jolt_verifier::bitz::bigint::BigintHeader;
use binary_jolt_verifier::bitz::bridge::gather::CYCLE_DEGREE;
use binary_jolt_verifier::bitz::bridge::ports::prefix::ExitShape;
use binary_jolt_verifier::claims::router_cycle::ports::{LinkSource, LinkTerm, PortRegister};
use binary_jolt_verifier::domain::StageDomain;
use binary_jolt_verifier::error::{BinaryJoltVerifierError, ProofDecodeError};
use binary_jolt_verifier::grinding::VectorProver;
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::proof::RouterCycleValues;
use binary_jolt_verifier::stages::engine::Mode;
use binary_jolt_verifier::stages::router::cycles::ports::{FlagLink, IncOwner};
use binary_jolt_verifier::stages::router::cycles::straddle::StraddleDraws;
use binary_jolt_verifier::stages::router::cycles::{
    read_links, read_straddle, CycleMember, GatherReads,
};
use binary_jolt_verifier::statement::{CheckedInputs, Statement};
use binary_jolt_verifier::transcript::{recorded_fixture, RecordedTranscript};
use binary_jolt_verifier::verifier::{
    outer_groups, ByteAdmission, Bytes, OuterGroups, OuterMember, Single, VerifyRequest,
};
use jolt_field::{One, Zero, F128};
use jolt_kernels::KernelContext;
use jolt_poly::UnivariatePoly;
use jolt_sumcheck::{
    grind_round, BatchMember, BatchPrelude, DegreeSchedule, ProveRounds, SumcheckError,
    SumcheckRecorder,
};
use jolt_transcript::{ClaimDomain, ClaimMismatch, ClearDomain, FieldTranscript, Transcript};
use std::borrow::Cow;
use std::ops::Range;
use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

pub(super) const SLOTS: &str = "router.slots";
pub(super) const CYCLES: &str = "router.cycles";

/// Distinct and nonzero, since the multiplier is odd.
fn offset(lane: usize) -> F128 {
    F128::from_raw((lane as u128 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835))
}

/// Consecutive events of one action, message and width.
pub(super) fn events(
    action: Action,
    stage: &'static str,
    message: Message,
    members: Range<usize>,
    occurrences: Range<usize>,
    width: usize,
) -> impl Iterator<Item = (Action, EventId<'static>)> {
    let encoding = match message {
        Message::Round => Encoding::ScheduledRound,
        Message::Input | Message::Exit | Message::Output => Encoding::Claims,
    };
    members.flat_map(move |member| {
        occurrences.clone().map(move |occurrence| {
            let event = EventId {
                stage,
                message,
                member,
                occurrence,
                encoding,
                width,
            };
            (action, event)
        })
    })
}

/// Each event with the pad cursor before it.
pub(super) type Logged = (Action, String, usize);

/// Offsets every send of `stage` with the next lanes and logs every event
/// and every returned vector.
#[derive(Debug, Default)]
pub(super) struct Offsets {
    pub(super) stage: &'static str,
    pub(super) lanes: usize,
    pub(super) log: Vec<Logged>,
    pub(super) sent: Vec<Vec<F128>>,
}

impl StageSink for Offsets {}

impl Sends<F128> for Offsets {
    fn send<'f>(&mut self, event: &EventId<'_>, fields: &'f [F128]) -> Cow<'f, [F128]> {
        self.log
            .push((Action::Send, format!("{event:?}"), self.lanes));
        if event.stage != self.stage {
            return Cow::Borrowed(fields);
        }
        let start = self.lanes;
        self.lanes += fields.len();
        let pads = (start..self.lanes).map(offset);
        let sent: Vec<_> = fields.iter().zip(pads).map(|(&f, pad)| f + pad).collect();
        self.sent.push(sent.clone());
        Cow::Owned(sent)
    }

    fn absorb(&mut self, event: &EventId<'_>) {
        self.log
            .push((Action::Absorb, format!("{event:?}"), self.lanes));
    }

    fn skip(&mut self, event: &EventId<'_>) {
        self.log
            .push((Action::Skip, format!("{event:?}"), self.lanes));
    }
}

/// Checks the events of the listed stages against one list; every other
/// event is clear.
pub(super) struct Selected<'t>(pub(super) &'t [&'t str], pub(super) Checked<'t, Offsets>);

impl StageSink for Selected<'_> {}

impl Sends<F128> for Selected<'_> {
    fn send<'f>(&mut self, event: &EventId<'_>, fields: &'f [F128]) -> Cow<'f, [F128]> {
        if self.0.contains(&event.stage) {
            self.1.send(event, fields)
        } else {
            Cow::Borrowed(fields)
        }
    }

    fn absorb(&mut self, event: &EventId<'_>) {
        if self.0.contains(&event.stage) {
            self.1.absorb(event);
        }
    }

    fn skip(&mut self, event: &EventId<'_>) {
        if self.0.contains(&event.stage) {
            self.1.skip(event);
        }
    }
}

/// Returns the checked sink, panicking with its log on the first mismatch.
pub(super) fn finish(Selected(_, checked): Selected<'_>) -> Offsets {
    let log = format!("{checked:#?}");
    (checked.finish())
        .map_err(|error| format!("{error:?} in {log}"))
        .unwrap()
}

/// Removes the offsets of [`Offsets`] from the reads of `stage`, as a padded
/// verifier removes its pads. Logs each event of `stage` with its cursor and
/// the reads under it.
#[derive(Default)]
pub(super) struct Unpad {
    pub(super) stage: &'static str,
    pub(super) active: bool,
    pub(super) lanes: usize,
    pub(super) log: Vec<(String, usize, usize, usize)>,
    /// The kind and size of each fallible domain operation of `stage`.
    pub(super) ops: Vec<(&'static str, usize)>,
    /// Every event received, of any stage.
    pub(super) received: Vec<String>,
}

impl Unpad {
    fn op(&mut self, kind: &'static str, size: usize) {
        if self.active {
            self.ops.push((kind, size));
        }
    }
}

impl ClaimDomain<F128> for Unpad {
    type Value = F128;
    type Error = ClaimMismatch;
    fn constant(&self, value: F128) -> F128 {
        value
    }
    fn add(&self, lhs: &F128, rhs: &F128) -> F128 {
        *lhs + *rhs
    }
    fn scale(&self, value: &F128, scale: F128) -> F128 {
        *value * scale
    }
    fn define_auxiliary(&mut self, value: F128) -> Result<F128, ClaimMismatch> {
        self.op("auxiliary", 1);
        Ok(value)
    }
    fn product(&mut self, x: F128, y: F128) -> Result<F128, ClaimMismatch> {
        self.op("product", 1);
        Ok(x * y)
    }
    fn products_into(
        &mut self,
        first: (F128, F128),
        rest: Vec<(F128, F128)>,
        target: F128,
    ) -> Result<(), ClaimMismatch> {
        self.op("products", 1 + rest.len());
        ClearDomain.products_into(first, rest, target)
    }
    fn check_zero(&mut self, value: F128) -> Result<(), ClaimMismatch> {
        self.op("check", 1);
        ClaimDomain::<F128>::check_zero(&mut ClearDomain, value)
    }
}

impl StageDomain for Unpad {
    const PUBLIC_DIGIT: Option<fn(&F128) -> F128> = Some(|&digit| digit);
    #[expect(clippy::unwrap_used, reason = "every read follows its event")]
    fn private(&mut self, wire: F128) -> Result<F128, BinaryJoltVerifierError> {
        if !self.active {
            return Ok(wire);
        }
        self.log.last_mut().unwrap().3 += 1;
        self.lanes += 1;
        Ok(wire + offset(self.lanes - 1))
    }
    fn error(
        _: ClaimMismatch,
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        mismatch()
    }
    fn receive(&mut self, event: &EventId<'_>) {
        self.received.push(format!("{event:?}"));
        self.active = event.stage == self.stage;
        if self.active {
            (self.log).push((format!("{event:?}"), self.lanes, event.width, 0));
        }
    }
}

/// Proves `prepared` on the CPU with every sent element passed through `sends`.
pub(super) fn prove<E: StageSink>(p: &Prepared, sends: &mut E) -> (Vec<u8>, RecordedTranscript) {
    prove_statement(&p.preprocessing, &p.statement, &p.witness, sends)
}

pub(super) fn prove_statement<S: BitsCommitmentProver, E: StageSink>(
    preprocessing: &ProverPreprocessing<S>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    sends: &mut E,
) -> (Vec<u8>, RecordedTranscript)
where
    S::TraceParameters: Default,
{
    let (checked, log_K_ram, trace, family) = admit(preprocessing, statement, witness).unwrap();
    prove_typed::<S, RecordedTranscript, u64, E>(
        preprocessing,
        checked,
        log_K_ram,
        trace,
        family,
        &BinaryJoltBackend::optimized(),
        (&SinkBackend::default(), sends),
        &S::TraceParameters::default(),
        SourcePreparation::Cpu,
        |_| {},
    )
    .unwrap()
}

pub(super) fn request<'a>(
    prepared: &'a Prepared,
    proof: &'a [u8],
) -> VerifyRequest<TransparentBits, Bytes<'a, TransparentBits>, Single> {
    VerifyRequest::bytes(
        prepared.preprocessing.verifier(),
        &prepared.statement,
        proof,
        ByteAdmission::Execution,
        Single::default(),
    )
}

/// One event per run of equal actions over consecutive members.
fn grouped(
    stage: &'static str,
    message: Message,
    actions: &[Action],
) -> Vec<(Action, EventId<'static>)> {
    let mut tape: Vec<(Action, EventId<'static>)> = Vec::new();
    for (member, &action) in actions.iter().enumerate() {
        match tape.last_mut() {
            Some((last, event)) if *last == action => event.width += 1,
            _ => tape.extend(events(action, stage, message, member..member + 1, 0..1, 1)),
        }
    }
    tape
}

/// A hosted member with one constant round and fixed outputs. It absorbs an
/// input if it has one and exits if it has shares or fails to form them.
struct Member {
    input: Option<F128>,
    share: Result<Vec<F128>, ()>,
    outputs: Vec<F128>,
}

impl ProveRounds<F128> for Member {
    fn num_rounds(&self) -> usize {
        1
    }
    fn prove_round(
        &mut self,
        _: Option<F128>,
        _: usize,
        _: F128,
    ) -> Result<UnivariatePoly<F128>, SumcheckError<F128>> {
        Ok(UnivariatePoly::new(vec![F128::one()]))
    }
    fn finish_rounds(&mut self, _: F128) -> Result<(), SumcheckError<F128>> {
        Ok(())
    }
}

impl HostedProver for Member {
    fn degrees(&self) -> &[usize] {
        &[2]
    }
    fn input_claim(&self) -> F128 {
        self.input.unwrap_or_default()
    }
    fn absorbs_input(&self) -> bool {
        self.input.is_some()
    }
    fn output_claims(&self) -> Result<Vec<F128>, SumcheckError<F128>> {
        Ok(self.outputs.clone())
    }
    fn exits(&self) -> bool {
        !matches!(&self.share, Ok(share) if share.is_empty())
    }
    fn exit_share(&self, _: &[F128]) -> Result<Vec<F128>, SumcheckError<F128>> {
        (self.share.clone()).map_err(|()| SumcheckError::ZeroDegreeBound)
    }
}

fn f(values: &[u128]) -> Vec<F128> {
    values.iter().map(|&value| F128::from_raw(value)).collect()
}

fn prefix_members(second: Result<Vec<F128>, ()>) -> Vec<Box<dyn HostedProver>> {
    let member = |share| -> Box<dyn HostedProver> {
        Box::new(Member {
            input: None,
            share,
            outputs: f(&[1]),
        })
    };
    vec![member(Ok(f(&[7, 8]))), member(second)]
}

/// Two one-round gathers, whose exit sends `c_native` and two fields.
const PREFIX: Mode = Mode::Prefix {
    shape: ExitShape {
        memory: true,
        increments: 1,
    },
    members: 2,
    degrees: &[2],
};

/// Two native rounds of degree one; the prefix members take the first.
fn prefix_batch() -> BatchPrelude<F128> {
    let member = BatchMember {
        input_claim: F128::zero(),
        coefficient: F128::one(),
        windows: vec![(0, 2)],
    };
    BatchPrelude::try_new_scheduled(vec![member], DegreeSchedule::binary_uniform(2, 1)).unwrap()
}

fn unpad(sent: &[Vec<F128>]) -> Vec<F128> {
    let lanes = sent.iter().flatten().enumerate();
    lanes.map(|(lane, &field)| field + offset(lane)).collect()
}

// keep: (c) an offset prefix exit with weighted shares is one vector that the
// wire and the transcript hold, between offset rounds and claims
#[test]
fn offset_prefix_exit_is_written_and_bound_once() {
    let tape: Vec<_> = [
        events(Action::Absorb, SLOTS, Message::Input, 0..1, 0..1, 1),
        events(Action::Send, SLOTS, Message::Input, 1..2, 0..1, 1),
        events(Action::Skip, SLOTS, Message::Input, 2..3, 0..1, 2),
        events(Action::Send, SLOTS, Message::Round, 0..1, 0..1, 2),
        events(Action::Send, SLOTS, Message::Exit, 0..1, 0..1, 3),
        events(Action::Send, SLOTS, Message::Round, 0..1, 1..2, 1),
        events(Action::Absorb, SLOTS, Message::Output, 0..1, 0..1, 1),
        events(Action::Send, SLOTS, Message::Output, 1..2, 0..1, 3),
    ]
    .into_iter()
    .flatten()
    .collect();
    let offsets = Offsets {
        stage: SLOTS,
        ..Offsets::default()
    };
    let mut checked = Checked::new(offsets, &tape);
    let mut wire = Output::default();
    let mut steps = Steps::new(
        SLOTS,
        [
            (Action::Absorb, claims(SLOTS, Message::Input, 0, 1)),
            (Action::Send, claims(SLOTS, Message::Input, 1, 1)),
            (Action::Absorb, claims(SLOTS, Message::Output, 0, 1)),
        ],
    )
    .with_native(2);
    let recorder = StreamRecorder::new(&mut wire, &mut steps, &mut checked);
    let mut recorder = HostedRecorder::new(recorder, prefix_members(Ok(f(&[9])))).with_mode(PREFIX);
    let mut transcript = recorded_fixture(b"offset-prefix");
    let (inputs, outputs) = (f(&[4, 5]), f(&[17, 23]));
    recorder.absorb_input_claims(&inputs, &mut transcript);
    recorder.schedule(&prefix_batch(), &mut transcript).unwrap();
    for term in [13, 29] {
        let polynomial = UnivariatePoly::new(f(&[term, 1]));
        let _: F128 = (recorder.absorb_round(&polynomial, 1, &mut transcript)).unwrap();
    }
    let (_, outcomes) = (recorder.finish_hosted(&outputs, &mut transcript)).unwrap();
    let offsets = checked.finish().unwrap();

    let [input, head, exit, tail, sent] = offsets.sent.as_slice() else {
        panic!("{:?}", offsets.sent)
    };
    let mut expected = recorded_fixture(b"offset-prefix");
    let mut bytes = Output::default();
    let send = |fields: &[F128], expected: &mut RecordedTranscript, bytes: &mut Output| {
        bytes.fields(SLOTS, fields);
        for field in fields {
            expected.append(field);
        }
    };
    expected.append(&inputs[0]);
    send(input, &mut expected, &mut bytes);
    let _: F128 = expected.challenge().unwrap();
    for (round, fields) in [head, tail].into_iter().enumerate() {
        bytes.fields(SLOTS, fields);
        append_scheduled_round(&mut expected, fields);
        let mut nonces = Vec::new();
        grind_round::<F128, _>(fields.len(), round, &mut nonces, &mut expected).unwrap();
        if let Some(nonce) = nonces.first() {
            bytes.append(SLOTS, "nonce", &nonce.to_le_bytes());
        }
        let _: F128 = expected.challenge().unwrap();
        if round == 0 {
            send(exit, &mut expected, &mut bytes);
        }
    }
    expected.append(&outputs[0]);
    send(sent, &mut expected, &mut bytes);
    assert_eq!(transcript.events(), expected.events());
    assert_eq!(wire.into_bytes(), bytes.into_bytes());

    let outcome = &outcomes[0];
    let clear = [
        &inputs[1..],
        &[outcome.exit_claim.unwrap()],
        &outcome.exit_fields,
    ];
    let lanes: Vec<_> = (offsets.log.iter()).map(|entry| entry.2).collect();
    assert_eq!(lanes, [0, 0, 1, 1, 3, 6, 7, 7]);
    let unpadded = unpad(&offsets.sent);
    assert_eq!(unpadded[..1], *clear[0]);
    assert_eq!(unpadded[3..6], *[clear[1], clear[2]].concat());
    assert_eq!(unpadded[7..], *[&outputs[1..], &f(&[1, 1])].concat());
    assert_ne!(outcome.exit_fields, f(&[7 ^ 9, 8]));
}

// keep: (b) a failed exit share fails the batch before the exit is written or
// bound, so the wire and transcript the caller discards end at the head round
#[test]
fn failed_exit_share_leaves_no_exit() {
    let mut wire = Output::default();
    let mut steps = Steps::new(SLOTS, []);
    let mut sends = ClearSends;
    let recorder = StreamRecorder::new(&mut wire, &mut steps, &mut sends);
    let mut recorder = HostedRecorder::new(recorder, prefix_members(Err(()))).with_mode(PREFIX);
    let mut transcript = recorded_fixture(b"failed-exit");
    recorder.absorb_input_claims(&[], &mut transcript);
    recorder.schedule(&prefix_batch(), &mut transcript).unwrap();
    let polynomial = UnivariatePoly::new(f(&[13, 1]));
    let failed = recorder.absorb_round(&polynomial, 1, &mut transcript);
    assert!(matches!(failed, Err(SumcheckError::ZeroDegreeBound)));
    drop(recorder);
    let bytes = wire.into_bytes();
    let (fields, nonce) = bytes.split_at(2 * 16);
    let head: Vec<_> = (fields.as_chunks::<16>().0.iter())
        .map(|&field| F128::from_raw(u128::from_le_bytes(field)))
        .collect();
    let mut expected = recorded_fixture(b"failed-exit");
    let _: F128 = expected.challenge().unwrap();
    append_scheduled_round(&mut expected, &head);
    let mut nonces = Vec::new();
    grind_round::<F128, _>(head.len(), 0, &mut nonces, &mut expected).unwrap();
    let _: F128 = expected.challenge().unwrap();
    assert_eq!(transcript.events(), expected.events());
    assert_eq!(nonces, [u64::from_le_bytes(nonce.try_into().unwrap())]);
}

/// Runs `run` on a stream recorder over `steps` and returns its error, after
/// checking that no event, wire field or transcript entry preceded it.
fn fails_first(
    steps: &[Step],
    run: impl FnOnce(
        StreamRecorder<'_, Checked<'_, Offsets>>,
        &mut RecordedTranscript,
    ) -> Result<(), SumcheckError<F128>>,
) -> SumcheckError<F128> {
    let mut sink = Checked::new(Offsets::default(), &[]);
    let mut wire = Output::default();
    let mut steps = Steps::new(SLOTS, steps.iter().copied());
    let mut transcript = recorded_fixture(b"fails-first");
    let recorder = StreamRecorder::new(&mut wire, &mut steps, &mut sink);
    let error = run(recorder, &mut transcript).unwrap_err();
    assert!(sink.finish().is_ok());
    assert_eq!(wire.into_bytes(), b"");
    assert_eq!(
        transcript.events(),
        recorded_fixture(b"fails-first").events()
    );
    error
}

fn mismatch(error: &SumcheckError<F128>) -> bool {
    format!("{error:?}").contains("do not match the batch steps")
}

// keep: (a) a stored input mismatch is the next fallible call's error, and
// later binds have no effect: a round with a competing degree error, outputs
// with no round, and hosted inputs after native ones
#[test]
fn stored_input_mismatch_is_the_next_error() {
    let short = [(Action::Send, claims(SLOTS, Message::Input, 0, 2))];
    let round = fails_first(&short, |mut recorder, transcript| {
        recorder.absorb_input_claims(&f(&[4]), transcript);
        let polynomial = UnivariatePoly::new(f(&[13, 1, 1]));
        recorder.absorb_round(&polynomial, 1, transcript).map(drop)
    });
    let outputs = fails_first(&short, |mut recorder, transcript| {
        recorder.absorb_input_claims(&f(&[4]), transcript);
        recorder.finish(&f(&[9]), transcript).map(drop)
    });
    let hosted = fails_first(&short, |recorder, transcript| {
        hosted_inputs(recorder, &f(&[4]), transcript)
    });
    assert!([round, outputs, hosted].iter().all(mismatch));
}

/// Binds `native` and the inputs of two prefix members, then finishes.
fn hosted_inputs(
    recorder: StreamRecorder<'_, Checked<'_, Offsets>>,
    native: &[F128],
    transcript: &mut RecordedTranscript,
) -> Result<(), SumcheckError<F128>> {
    let mut recorder =
        HostedRecorder::new(recorder, prefix_members(Ok(Vec::new()))).with_mode(PREFIX);
    recorder.absorb_input_claims(native, transcript);
    recorder.finish_hosted(&[], transcript).map(drop)
}

// keep: (b) a final segment cut at a step boundary, an extra input cell, a
// native input that overruns into a hosted send and a round before a pending
// input fail before any effect
#[test]
fn segment_mismatches_leave_no_effect() {
    let outputs = [
        (Action::Send, claims(SLOTS, Message::Output, 0, 1)),
        (Action::Skip, claims(SLOTS, Message::Output, 1, 1)),
    ];
    let cut = fails_first(&outputs, |recorder, transcript| {
        recorder.finish(&f(&[9]), transcript).map(drop)
    });
    let input = [(Action::Skip, claims(SLOTS, Message::Input, 0, 1))];
    let extra = fails_first(&input, |mut recorder, transcript| {
        recorder.absorb_input_claims(&f(&[4, 5]), transcript);
        recorder.finish(&[], transcript).map(drop)
    });
    let link = [
        (Action::Skip, claims(SLOTS, Message::Input, 0, 5)),
        (Action::Send, claims(SLOTS, Message::Input, 5, 1)),
    ];
    let overrun = fails_first(&link, |recorder, transcript| {
        hosted_inputs(recorder, &f(&[1, 2, 3, 4, 5, 66]), transcript)
    });
    let early = fails_first(&input, |mut recorder, transcript| {
        let polynomial = UnivariatePoly::new(f(&[13, 1]));
        recorder.absorb_round(&polynomial, 1, transcript).map(drop)
    });
    assert!([cut, extra, overrun, early].iter().all(mismatch));
}

// keep: (b) a structured Zbc proof whose caller queues no gather proves its
// cycle router with the members it hosts; (e) it rejects a five-field gather
// whose reads are not the product registration's, one with the
// registration's reads before its outputs are written, and a queued class the
// shape does not list after preparation and before its rounds
#[test]
fn structured_zbc_cycles_prove_without_a_gather() {
    let prepared = zbc_singleton(2);
    let (preprocessing, witness) = (&prepared.preprocessing, &prepared.witness);
    let gather = CycleMember::Gather;
    let queues = [None, Some((gather, None)), Some((gather, Some(5)))];
    for queued in queues
        .into_iter()
        .chain([Some((CycleMember::Class(0), None))])
    {
        let (checked, _, trace, family) =
            admit(preprocessing, &prepared.statement, witness).unwrap();
        let verifier = preprocessing.verifier();
        let routes = verifier.route_tensors(witness.layout(), false).unwrap();
        let state = preprocessing.statics().proof_state(trace, &routes).unwrap();
        let backend = BinaryJoltBackend::optimized();
        let mut kernels = KernelContext::with_plane(&backend, Box::new(trace.plane_view()), state);
        for (forms, _, _) in gf::prepare(&checked, Some(witness), family.as_ref()).unwrap() {
            kernels.apply_state(forms);
        }
        if let Some((identity, fields)) = queued {
            let member = Box::new(Gather(vec![CYCLE_DEGREE; checked.log_T()])) as _;
            let registered = GatherReads::registered(&checked).unwrap();
            let reads =
                (identity == gather).then(|| fields.map_or(registered, GatherReads::bigint));
            let members = CycleMembers::new([(identity, member)], reads);
            kernels.apply_state(HostCycles(members)).unwrap();
        }
        let mut transcript = recorded_fixture(b"structured-zbc");
        let mut vectors = VectorProver::for_statement(checked.phase_plan().unwrap());
        let (_, outer) =
            lane::prove(&checked, &mut kernels, &mut transcript, &mut vectors).unwrap();
        let (_, slots) =
            router_slots::prove(&checked, &mut kernels, &mut transcript, &outer).unwrap();
        let channels = (&mut transcript, &mut vectors);
        let cycles = prepare_router_cycles(&checked, &mut kernels, channels, &outer, &slots, None);
        let drawn = transcript.state();
        let result = cycles
            .unwrap()
            .prove_host(&checked, &mut kernels, &mut transcript);
        let error = result.map(drop).map_err(|error| format!("{error:?}"));
        match queued {
            None => error.unwrap(),
            Some((CycleMember::Gather, None)) => {
                assert!(error.unwrap_err().contains("hosted output widths"));
            }
            Some((CycleMember::Gather, Some(_))) => {
                assert!(error.unwrap_err().contains("ProofShape"));
            }
            Some(_) => {
                let shape = BinaryJoltVerifierError::ProofShape(ProofDecodeError::ProofShape);
                let shape = BinaryJoltProverError::from(shape);
                assert_eq!(error.unwrap_err(), format!("{shape:?}"));
                assert_eq!(transcript.state(), drawn);
            }
        }
    }
}

/// A zero `router.cycles` member over `.0`'s rounds with five output claims.
struct Gather(Vec<usize>);

impl ProveRounds<F128> for Gather {
    fn num_rounds(&self) -> usize {
        self.0.len()
    }
    fn prove_round(
        &mut self,
        _: Option<F128>,
        _: usize,
        _: F128,
    ) -> Result<UnivariatePoly<F128>, SumcheckError<F128>> {
        Ok(UnivariatePoly::new(vec![F128::zero(); CYCLE_DEGREE + 1]))
    }
    fn finish_rounds(&mut self, _: F128) -> Result<(), SumcheckError<F128>> {
        Ok(())
    }
}

impl HostedProver for Gather {
    fn degrees(&self) -> &[usize] {
        &self.0
    }
    fn input_claim(&self) -> F128 {
        F128::zero()
    }
    fn output_claims(&self) -> Result<Vec<F128>, SumcheckError<F128>> {
        Ok(vec![F128::zero(); 5])
    }
}

/// Stands in for a `spartan.outer` member; only its identity is read.
struct Stub(OuterMember);

impl ProveRounds<F128> for Stub {
    fn num_rounds(&self) -> usize {
        self.0.window().0.len()
    }
    fn prove_round(
        &mut self,
        _: Option<F128>,
        _: usize,
        _: F128,
    ) -> Result<UnivariatePoly<F128>, SumcheckError<F128>> {
        Err(SumcheckError::ZeroDegreeBound)
    }
    fn finish_rounds(&mut self, _: F128) -> Result<(), SumcheckError<F128>> {
        Ok(())
    }
}

impl HostedProver for Stub {
    fn degrees(&self) -> &[usize] {
        self.0.window().0
    }
    fn outer_member(&self) -> Option<OuterMember> {
        Some(self.0.clone())
    }
    fn input_claim(&self) -> F128 {
        F128::zero()
    }
    fn output_claims(&self) -> Result<Vec<F128>, SumcheckError<F128>> {
        Ok(Vec::new())
    }
}

type Queue = [Vec<Box<dyn HostedProver>>; 3];

/// Queues the prepared forms if `forms`, then what `queue` returns for the
/// statement's groups and forms as the sparse, auxiliary and product members,
/// and expects `spartan.outer` to reject them before the transcript moves.
fn outer_rejects(
    prepared: &Prepared,
    forms: bool,
    queue: impl FnOnce(OuterGroups, Vec<Forms>) -> Queue,
) {
    let (preprocessing, witness) = (&prepared.preprocessing, &prepared.witness);
    let (checked, _, trace, family) = admit(preprocessing, &prepared.statement, witness).unwrap();
    let routes = preprocessing
        .verifier()
        .route_tensors(witness.layout(), false)
        .unwrap();
    let state = preprocessing.statics().proof_state(trace, &routes);
    let backend = BinaryJoltBackend::optimized();
    let mut kernels =
        KernelContext::with_plane(&backend, Box::new(trace.plane_view()), state.unwrap());
    let outer = outer_groups(checked.sparse_geometry(), checked.records().unwrap());
    let prepare = || gf::prepare(&checked, Some(witness), family.as_ref()).unwrap();
    for (prepared, _, _) in prepare().into_iter().filter(|_| forms) {
        kernels.apply_state(prepared);
    }
    let forms = prepare().into_iter().map(|(forms, _, _)| forms).collect();
    let groups = [
        MemberGroup::Sparse,
        MemberGroup::Auxiliary,
        MemberGroup::Products,
    ];
    for (group, members) in groups.into_iter().zip(queue(outer, forms)) {
        kernels.apply_state(HostMembers { group, members });
    }
    let mut transcript = recorded_fixture(b"outer-members");
    let before = transcript.state();
    let mut vectors = VectorProver::for_statement(checked.phase_plan().unwrap());
    let error = lane::prove(&checked, &mut kernels, &mut transcript, &mut vectors).map(drop);
    let shape = BinaryJoltVerifierError::from(ProofDecodeError::ProofShape);
    assert_eq!(
        error.unwrap_err().to_string(),
        BinaryJoltProverError::from(shape).to_string()
    );
    assert_eq!(transcript.state(), before);
}

// keep: (e) spartan.outer rejects equal-degree sparse members in swapped
// order, and a product queued in place of or beside its forms, before it draws
#[test]
fn outer_rejects_swapped_or_substituted_members_before_drawing() {
    let configuration = Configuration::RV64I.with(Addon::M);
    let mut words = fixture::guest_words(configuration);
    let quotients = [5, 7].map(|funct3| fixture::binary_word(0x33, 1, funct3, 10, 2, 2));
    let _ = words.splice(words.len() - 1..words.len() - 1, quotients);
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let divu = fixture::prepare_elf(&elf, configuration, ProgramMode::Public, &[]);
    let stubs =
        |group: Vec<OuterMember>| group.into_iter().map(|m| Box::new(Stub(m)) as _).collect();
    outer_rejects(&divu, false, |[mut sparse, auxiliary, _], _| {
        let pairs = (0..sparse.len()).flat_map(|i| (0..i).map(move |j| (i, j)));
        let (i, j) = pairs
            .into_iter()
            .find(|&(i, j)| sparse[i].window() == sparse[j].window())
            .unwrap();
        sparse.swap(i, j);
        [stubs(sparse), stubs(auxiliary), Vec::new()]
    });
    let zbc = zbc_singleton(2);
    for forms in [false, true] {
        outer_rejects(&zbc, forms, |_, forms| {
            let product = |forms: Forms| {
                let tau = vec![F128::zero(); forms.rounds];
                forms.member(&tau).unwrap()
            };
            [
                Vec::new(),
                Vec::new(),
                forms.into_iter().map(product).collect(),
            ]
        });
    }
}

/// One `router.cycles` row of a Zicclsm, Xkeccak and Xbigint key at
/// `log T = 10` with the `straddle` families, a Keccak family when `flag` and
/// one live MULMOD class when `class`: the prover's offset sends over test
/// members in the shape's groups, against a tape from the plan's link
/// actions. Checks the terminal pairs of the ports and straddle families
/// against the named sources, with Advice and Inc at the given values, and
/// returns the verifier's decoded fields, straddle counts and straddle links.
fn cycle_row(
    prepared: &Prepared,
    straddle: [bool; 2],
    (flag, class): (bool, bool),
    [advice, inc]: [u128; 2],
) -> (RouterCycleValues, [Option<F128>; 2]) {
    let layout = prepared.witness.layout();
    let exponents: Vec<u8> = (layout.configuration().family_slots().enumerate())
        .map(|(slot, code)| match FamilyKind::from_code(code) {
            Some(FamilyKind::StraddleLoad) if straddle[0] => 3,
            Some(FamilyKind::StraddleStore) if straddle[1] => 3,
            Some(FamilyKind::Keccak) if flag && slot == 0 => 10,
            _ => 0,
        })
        .collect();
    let (log_T, log_K_ram) = (TraceExponent::literal::<10>(), layout.log_K_ram() as u8);
    let (preprocessing, statement) = (&prepared.preprocessing, &prepared.statement);
    let final_pc = prepared.witness.final_pc();
    let checked = CheckedInputs::of_header(
        preprocessing,
        statement,
        log_T,
        log_K_ram,
        &exponents,
        final_pc,
    );
    let header = BigintHeader {
        counts: std::array::from_fn(|ordinal| u64::from(class && ordinal == 0)),
        integer_counts: [0; MOpcode::ALL.len()],
    };
    let checked = checked.unwrap().with_key_bigint_counts(header).unwrap();
    let (links, families) = (checked.port_links(), checked.families());
    let zeros = |n| vec![F128::zero(); n];
    let batch =
        RouterCyclesBatchSumchecks::with_families(checked.layout(), zeros(10), zeros(17), families);
    let batch = batch.unwrap();
    let reads = GatherReads::registered(&checked).unwrap();
    let shape = PreparedRouterCycles::shape(&batch, &checked, Some(&reads)).unwrap();
    let plan = shape.plan(&batch, 10).unwrap();
    let steps = plan.events().filter(|(_, id)| id.message != Message::Round);
    let mut steps = Steps::new(CYCLES, steps);
    let owns_inc = matches!(shape.inc_owner(), Some(IncOwner::Flag | IncOwner::Class));
    let link_actions = links.actions(owns_inc).concat();
    let straddles = straddle.iter().filter(|&&on| on).count();
    let ports = links.flags.len() + links.classes.len();
    let mut outputs = shape.native().to_vec();
    let native = outputs.len();
    let tail = shape.widths().skip(ports).sum();
    outputs.extend(link_actions.iter().chain(&vec![Action::Send; tail]));
    let inputs = [
        [Action::Skip; 5].as_slice(),
        &vec![Action::Send; ports],
        &[Action::Skip],
        &vec![Action::Send; straddles],
    ]
    .concat();
    let mut tape = grouped(CYCLES, Message::Input, &inputs);
    tape.extend(grouped(CYCLES, Message::Output, &outputs));

    let offsets = Offsets {
        stage: CYCLES,
        ..Offsets::default()
    };
    let mut checked = Checked::new(offsets, &tape);
    let mut wire = Output::default();
    let recorder = StreamRecorder::new(&mut wire, &mut steps, &mut checked);
    let widths = shape.widths();
    let flag_class = [50, 60].into_iter().zip([flag, class]);
    let hosted_inputs = (flag_class.filter(|&(_, on)| on).map(|(z, _)| z))
        .chain([0])
        .chain([70, 80].into_iter().take(straddles));
    let values = f(&[0, 1, 2, 3, 4]
        .into_iter()
        .chain(hosted_inputs)
        .collect::<Vec<_>>());
    let members = (values[5..].iter().zip(widths).enumerate())
        .map(|(k, (&input, width))| -> Box<dyn HostedProver> {
            let base = 100 * (k as u128 + 1);
            Box::new(Member {
                input: Some(input).filter(|&input| input != F128::zero()),
                share: Ok(Vec::new()),
                outputs: f(&(base..base + width as u128).collect::<Vec<_>>()),
            })
        })
        .collect();
    let mut recorder = HostedRecorder::new(recorder, members);
    let mut transcript = recorded_fixture(b"offset-cycles");
    recorder.absorb_input_claims(&values[..5], &mut transcript);
    let native_outputs = f(&(0..native as u128).map(|i| i + 1000).collect::<Vec<_>>());
    let (_, outcomes) = (recorder.finish_hosted(&native_outputs, &mut transcript)).unwrap();
    let offsets = checked.finish().unwrap();

    let mut expected = recorded_fixture(b"offset-cycles");
    let mut bytes = Output::default();
    for field in offsets.sent.iter().flatten() {
        bytes.fields(CYCLES, &[*field]);
        expected.append(field);
    }
    assert_eq!(transcript.events(), expected.events());
    assert_eq!(wire.into_bytes(), bytes.into_bytes());

    let hosted = outcomes
        .iter()
        .flat_map(|outcome| outcome.output_claims.iter());
    let output_values: Vec<_> = native_outputs.iter().chain(hosted).copied().collect();
    let sent = |values: &[F128], actions: &[Action]| {
        let sent = values.iter().zip(actions);
        let sent = sent.filter(|(_, &action)| action == Action::Send);
        sent.map(|(&value, _)| value).collect::<Vec<_>>()
    };
    let (sent_inputs, sent_outputs) = (sent(&values, &inputs), sent(&output_values, &outputs));
    assert_eq!(
        unpad(&offsets.sent),
        [&sent_inputs[..], &sent_outputs].concat()
    );
    let (z_links, straddle_links) = sent_inputs.split_at(ports);
    let mut links_of = straddle_links.iter().copied();
    let [load, store] = straddle.map(|on| on.then(|| links_of.next()).flatten());
    let link_shape = (links, shape.presence, shape.exit);
    let cells = &mut sent_outputs.iter();
    let (mut decoded, counts) = read_links(cells, link_shape, (z_links, [load, store])).unwrap();
    let gather = reads.widths().map_or(0, |widths| widths.iter().sum());
    assert_eq!(
        cells.by_ref().take(gather).count(),
        gather,
        "the gather fields"
    );
    decoded.straddle = read_straddle(cells, [load, store], counts).unwrap();
    assert_eq!(
        [links.flags.len(), links.classes.len()],
        [flag, class].map(usize::from)
    );
    assert!(shape.presence.advice());
    let flag_values = (decoded.ports.flags.iter()).map(|value| (value.z_link, value.count));
    let last = |link: &FlagLink| one(100 + link.output_slots().len() as u128 - 1);
    assert!(flag_values.eq(links.flags.iter().map(|link| (one(50), last(link)))));
    let class_values = decoded.ports.classes.iter().map(|value| value.z_link);
    assert!(class_values.eq(links.classes.iter().map(|_| one(60))));

    let mut transcript = recorded_fixture(b"cycle-terminals");
    let draws = links.draw(&mut transcript).unwrap();
    let straddle_draws = StraddleDraws::draw(families.straddle_records(), &mut transcript);
    let straddle_draws = straddle_draws.unwrap();
    let r_bit = f(&[11, 12, 13, 14, 15, 16]);
    let port_pairs = links.pairs(&ClearDomain, &draws, &decoded.ports, &decoded, &r_bit);
    let straddle_pairs = (decoded.straddle.as_ref())
        .map(|values| values.pairs(&ClearDomain, &straddle_draws).unwrap());
    // Member k sends 100(k + 1) + slot; the first straddle member follows
    // the ports and the gather and sends the shared code and address first.
    let first = 100 * (ports as u128 + 2);
    let named = |source| match source {
        LinkSource::Register(PortRegister::Rs1) => 1000,
        LinkSource::Register(PortRegister::Rs2) => 1001,
        LinkSource::Register(PortRegister::RdPre) => 1002,
        LinkSource::Imm => 1003,
        LinkSource::Advice => advice,
        LinkSource::Inc => inc,
        LinkSource::Code => first,
        LinkSource::Address => first + 1,
    };
    let expected = |terms: Vec<LinkTerm>, weights: Vec<u128>| -> Vec<(F128, F128)> {
        let groups = terms.chunk_by(|left, right| left.weight == right.weight);
        (groups.map(|group| {
            let term = |term: &LinkTerm| {
                (term.source).map_or(term.coefficient, |s| term.coefficient * one(named(s)))
            };
            (one(weights[group[0].weight]), group.iter().map(term).sum())
        }))
        .collect()
    };
    let flag_terms = (links.flags.iter().zip(&draws.flags))
        .map(|(link, draw)| link.terms(draw, &link.codes(&r_bit).unwrap()).unwrap());
    let flag_weights = (links.flags.iter()).map(|link| (100..).take(link.flavours.len()).collect());
    let class_terms =
        (links.classes.iter().zip(&draws.classes)).map(|(link, draw)| link.terms(draw));
    let class_weights = (links.flags.len()..ports).map(|k| vec![100 * (k as u128 + 1)]);
    let port_terms = flag_terms.zip(flag_weights);
    let port_terms = port_terms.chain(class_terms.map(Result::unwrap).zip(class_weights));
    let expected_ports: Vec<_> = port_terms
        .map(|(terms, weights)| expected(terms, weights))
        .collect();
    assert_eq!(port_pairs.unwrap(), expected_ports);
    let weights = [first + 2, first + 100].map(|weight| vec![weight]);
    let straddle_terms = (straddle_draws.links.iter().flatten()).map(|link| link.terms());
    let expected_straddle = straddle_terms
        .zip(weights)
        .map(|(terms, w)| expected(terms, w));
    let expected_straddle = Some(expected_straddle.collect::<Vec<_>>()).filter(|p| !p.is_empty());
    assert_eq!(straddle_pairs, expected_straddle);
    (decoded, counts)
}

fn one(value: u128) -> F128 {
    F128::from_raw(value)
}

// keep: (c) offset cycle sends on both sides of a gather, with link and native
// alias skips in their places, are written and bound once; the verifier's
// decoding returns each named source field, and the port and straddle
// terminal pairs read the register pair, every Inc owner and the shared
// straddle pair from their named sources, under both straddle families and
// the store family alone
#[test]
fn offset_cycle_rows_decode_their_named_fields() {
    let configuration = (Configuration::RV64I.with(Addon::Zicclsm))
        .with(Addon::Xkeccak)
        .with(Addon::Xbigint);
    let prepared = fixture::prepare(configuration, ProgramMode::Public);
    // Native cell i is 1000 + i, z_links are 50 and 60, straddle links 70 and
    // 80. Without the load family the first link sends Inc after its weights.
    let rows = [
        ([false, true], true, true, [1010, 102], [None, Some(1011)]),
        ([false; 2], false, true, [1010, 101], [None; 2]),
        (
            [true; 2],
            true,
            false,
            [1010, 1021],
            [Some(1011), Some(1012)],
        ),
    ];
    for (straddle, flag, class, [advice, inc], counts) in rows {
        let (decoded, decoded_counts) =
            cycle_row(&prepared, straddle, (flag, class), [advice, inc]);
        let registers = [decoded.rs1_value, decoded.rs2_value];
        assert_eq!(registers, [one(1000), one(1001)]);
        let owned = (!straddle[0]).then_some(one(inc));
        assert_eq!(decoded.ports.inc_link, owned);
        assert_eq!(decoded.inc, straddle[0].then_some(one(inc)));
        assert_eq!(decoded_counts, counts.map(|count| count.map(one)));
    }
}
