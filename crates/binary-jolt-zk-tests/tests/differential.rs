//! Real stage proofs, clear and hiding, against the rows their replays record
//! and the residual that the hiding proof carries.
#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    reason = "a panic is how a test fails"
)]

#[expect(
    dead_code,
    reason = "the shared guest builders serve the prover's tests"
)]
#[path = "../../binary-jolt-prover/tests/support/bigint_fixture.rs"]
mod bigint_fixture;
#[expect(
    dead_code,
    reason = "the shared guest builders serve the prover's tests"
)]
#[path = "../../binary-jolt-prover/tests/support/binary_multiply.rs"]
mod binary_fixture;
use binary_jolt_trace as segment_replay;

use bigint_fixture::Call;
use binary_jolt_arith::family::capacity::Reservations;
use binary_jolt_arith::{Addon, Bytecode, Configuration, Layout, TraceExponent};
use binary_jolt_isa::decode_instruction;
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::commitment::transparent::TransparentBits;
use binary_jolt_prover::commitment::BitsCommitmentProver;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::plane::BinaryJoltWitness;
use binary_jolt_prover::prover::backend::Output;
use binary_jolt_prover::prover::wire_log::{capture, Item, FIELD_KINDS};
use binary_jolt_prover::prover::{self, prove_with_sends, ProverPreprocessing, StageSink};
use binary_jolt_prover::test_programs::{
    asm, program_fixture, program_words_fixture_with_facts, Program,
};
use binary_jolt_verifier::admission::descriptor::{
    DescriptorDigest, DomainError, RegistrationDescriptor,
};
use binary_jolt_verifier::admission::{Admission, DescriptorPolicy};
use binary_jolt_verifier::advice::AdvicePolicy;
use binary_jolt_verifier::domain::{StageDomain, TraceRead};
use binary_jolt_verifier::error::{BinaryJoltVerifierError, ProofDecodeError};
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::preprocessing::VerifierPreprocessing;
use binary_jolt_verifier::program::{MachineConfig, ProgramMode, PublicProgram};
use binary_jolt_verifier::proof::inspect;
use binary_jolt_verifier::statement::Statement;
use binary_jolt_verifier::transcript::{
    BinaryJoltVerifierTranscript, PreparedTranscript, RecordedTranscript, SessionTranscript,
};
use binary_jolt_verifier::verifier::{
    replay_shape_in, replay_stages_in, ByteAdmission, Bytes, Single, VerifyRequest,
};
use binary_jolt_verifier::whir::lanes::{front_pads, single_shape_bits, PACKING_FIELDS};
use binary_jolt_verifier::ClearDomain;
use binary_jolt_zk_common::residual::{Cells, DEGREE};
use binary_jolt_zk_common::rows::Event;
use binary_jolt_zk_common::{AffineRow, ClearSends, EventId, Role, Sends, F128};
use binary_jolt_zk_prover::residual::{cells, intermediates};
use binary_jolt_zk_prover::{
    pads, BodyError, Hiding, RecordError, Seed, Streams, ZkDriver, BRIDGE_CELLS,
};
use binary_jolt_zk_verifier::opening::{self, Coordinates, OpeningError};
use binary_jolt_zk_verifier::residual::{self, Grinds, Site};
use binary_jolt_zk_verifier::rows::{Plan, Recorded};
use binary_jolt_zk_verifier::{
    session, verify, Context, Counting, EntryError, Equation, Front, Opening, Recording,
    ResidualError, ResidualProof, ZkBits,
};
use common::constants::RAM_START_ADDRESS;
use common::jolt_device::{JoltDevice, MemoryConfig, MemoryLayout};
use std::borrow::Cow;

type Fixture<'a, S = TransparentBits> = (&'a ProverPreprocessing<S>, &'a Statement);

fn request<'a>(
    (preprocessing, statement): Fixture<'a>,
    proof: &'a [u8],
) -> VerifyRequest<TransparentBits, Bytes<'a, TransparentBits>, Single> {
    let verifier = preprocessing.verifier();
    let admission = ByteAdmission::Execution;
    VerifyRequest::bytes(verifier, statement, proof, admission, Single::default())
}

/// The stages of `proof` over `domain`, through the last draw before the
/// openings, and the offset of the first byte after them.
fn replay<D: StageDomain>(
    fixture: Fixture<'_>,
    proof: &[u8],
    domain: &mut D,
) -> (RecordedTranscript, usize) {
    let (transcript, stream) = replay_stages_in(request(fixture, proof), domain).unwrap();
    (transcript, stream.position())
}

/// The plan of the shape that the header of `proof` declares.
fn shape_plan<S: BitsCommitmentProver>(
    (preprocessing, statement): Fixture<'_, S>,
    proof: &[u8],
) -> Result<Plan, ResidualError> {
    let verifier = preprocessing.verifier();
    let header = inspect(proof, verifier, statement).unwrap();
    let dimensions = (header.log_T(), header.log_K_ram());
    let reserved = header.records().reservations();
    let mut counting = Counting::default();
    replay_shape_in(
        verifier,
        statement,
        dimensions,
        reserved,
        None,
        &mut counting,
    )?;
    Ok(counting.finish()?)
}

/// The proof of `witness` with every send passed through `sends`.
fn prove_through<E: StageSink>(
    (preprocessing, statement): Fixture<'_>,
    witness: &BinaryJoltWitness,
    sends: &mut E,
) -> Vec<u8> {
    let backend = BinaryJoltBackend::optimized();
    prove_with_sends(preprocessing, statement, witness, &backend, sends).unwrap()
}

/// The rows of `proof` recorded against `plan`, the transcript after them and
/// the offset of the first byte after the stages.
fn record(
    fixture: Fixture<'_>,
    plan: &Plan,
    proof: &[u8],
) -> (Recorded, RecordedTranscript, usize) {
    let (recorded, transcript, at) = record_stages(request(fixture, proof), plan).unwrap();
    let relation = recorded.relation();
    assert!(!relation.affine.is_empty() && !relation.products.is_empty());
    (recorded, transcript, at)
}

/// The rows that the stages of `request` record against `plan`, the
/// transcript after them and the offset of the first byte after them.
fn record_stages<T: SessionTranscript>(
    request: VerifyRequest<TransparentBits, Bytes<'_, TransparentBits>, Single>,
    plan: &Plan,
) -> Result<(Recorded, T, usize), ResidualError> {
    let mut recording = Recording::new(plan)?;
    let (transcript, stream) = replay_stages_in(request, &mut recording)?;
    Ok((recording.finish()?, transcript, stream.position()))
}

/// The rows that fail at `pads`, with the intermediates those pads give.
fn false_rows(recorded: &Recorded, pads: &[F128]) -> usize {
    let block = intermediates(recorded, pads).unwrap();
    let relation = recorded.relation();
    let affine = relation.affine.iter().map(|row| row.evaluate(pads, &block));
    let products = (relation.products.iter()).map(|row| row.evaluate(pads, &block));
    let zero = F128::from_raw(0);
    affine
        .chain(products)
        .filter(|value| *value.as_ref().unwrap() != zero)
        .count()
}

/// Whether every residual equation of `opening` holds at `private`.
fn holds(opening: &Opening, private: &[F128]) -> bool {
    let zero = F128::from_raw(0);
    (opening.equations.iter()).all(|(_, row)| row.evaluate(private, &[]).unwrap() == zero)
}

/// The sponge lanes and absorb cursor of `transcript`.
fn sponge<T: PreparedTranscript>(transcript: &T) -> ([u64; 25], usize) {
    let pow = transcript.prepare_pow().unwrap();
    (*pow.lanes(), pow.nonce_word_index())
}

/// Logs each send with its fields and what `sink` returns for them, passes
/// every skip and absorb on to `sink`, and keeps the sponge state after the
/// sink concludes.
struct Log<S>(
    S,
    Vec<(Event, Vec<F128>, Vec<F128>)>,
    Option<([u64; 25], usize)>,
);

impl<S: Sends<F128>> Sends<F128> for Log<S> {
    fn send<'f>(&mut self, event: &EventId<'_>, fields: &'f [F128]) -> Cow<'f, [F128]> {
        let sent = self.0.send(event, fields);
        self.1.push((event.into(), fields.to_vec(), sent.to_vec()));
        sent
    }
    fn absorb(&mut self, event: &EventId<'_>) {
        self.0.absorb(event);
    }
    fn skip(&mut self, event: &EventId<'_>) {
        self.0.skip(event);
    }
}

impl<S: StageSink> StageSink for Log<S> {
    fn conclude<T: PreparedTranscript>(
        &mut self,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), BinaryJoltProverError> {
        self.0.conclude(transcript, wire)?;
        self.2 = Some(sponge(transcript));
        Ok(())
    }
}

/// Proves `witness` clear and hiding, checks the hiding proof against the
/// clear one, and returns the first auxiliary pad index and the residual's
/// difficulties at `ρ` and `τ`.
fn hiding_proof_matches_clear(
    fixture: Fixture<'_>,
    witness: &BinaryJoltWitness,
) -> (usize, [Option<GrindBits>; 2]) {
    let (preprocessing, statement) = fixture;
    let backend = BinaryJoltBackend::optimized();
    let mut clear = Log(ClearSends, Vec::new(), None);
    let (proof, mut clear_items) = capture(|| prove_through(fixture, witness, &mut clear));
    let clear_items = clear_items.pop().unwrap();
    let clear_proof = prover::prove(preprocessing, statement, witness, &backend).unwrap();
    assert_eq!(proof, clear_proof);
    let (replayed, at) = replay(fixture, &proof, &mut ClearDomain);
    let plan = shape_plan(fixture, &proof).unwrap();
    let (rows, recorded, _) = record(fixture, &plan, &proof);
    assert_eq!(recorded.events(), replayed.events());
    let layout = plan.layout().unwrap();
    let zeros = vec![F128::from_raw(0); layout.num_pads];
    assert_eq!(false_rows(&rows, &zeros), 0);

    let streams = Streams::new(Seed::new([7; 32]), DescriptorDigest([0; 32]));
    let mut session = streams.session(Role::Single, 0).unwrap();
    let pads = pads(&plan, &mut session).unwrap();
    let cells = cells(&plan, &session).unwrap();
    let recorder = |bytes: &[u8]| -> Result<Recorded, RecordError> {
        let stages = record_stages::<BinaryJoltVerifierTranscript<'_>>;
        Ok(stages(request(fixture, bytes), &plan)?.0)
    };
    let sink = Hiding::new(recorder, &plan, (&pads, &cells));
    let mut hiding = Log(sink, Vec::new(), None);
    let (hidden, mut hidden_items) = capture(|| prove_through(fixture, witness, &mut hiding));
    let mut hidden_items = hidden_items.pop().unwrap();
    let Log(sink, padded, state) = hiding;
    let claims = sink.finish().unwrap().unwrap();
    let events = |log: &[(Event, _, _)]| log.iter().map(|(e, ..)| e.clone()).collect::<Vec<_>>();
    assert_eq!(events(&padded), events(&clear.1));
    let zero = F128::from_raw(0);
    assert!(pads[..layout.auxiliary.start]
        .iter()
        .all(|pad| *pad != zero));
    let mut base = 0;
    for (_, input, output) in &padded {
        assert_eq!(input.len(), output.len());
        for (j, (input, output)) in input.iter().zip(output).enumerate() {
            assert_eq!(*output, *input + pads[base + j]);
        }
        base += input.len();
    }
    assert_eq!(base, layout.auxiliary.start);

    // The clear row caps a proof at the clear length, which the residual
    // segment overruns, so the replays read the stages through a view of that
    // length and the verifier reads the residual from the bytes after them.
    let admitted = &hidden[..proof.len()];
    let mut recount = Counting::default();
    let _ = replay(fixture, admitted, &mut recount);
    assert_eq!(recount.finish().unwrap(), plan);
    let (rows, stages, stage_end) = record(fixture, &plan, admitted);
    assert_eq!(stage_end, at);
    assert_eq!(false_rows(&rows, &pads), 0);
    let mut changed = pads.clone();
    changed[0] += F128::from_raw(1);
    assert!(false_rows(&rows, &changed) > 0);

    let shape = plan.shape();
    let grinds = Grinds::of(shape).unwrap();
    let end = at + ResidualProof::len(shape, &grinds);
    let verify = |bytes: &[u8], mut transcript: RecordedTranscript| {
        let residual = ResidualProof::read(&bytes[at..end], at, &rows, &grinds)?;
        let opening = residual::verify(&rows, &residual, &grinds, &mut transcript)?;
        Ok::<_, ResidualError>((opening, transcript))
    };
    let (opening, verifier) = verify(&hidden, stages).unwrap();
    assert_eq!(opening, claims);
    assert_eq!(Some(sponge(&verifier)), state);
    let private = [&pads[..], &cells].concat();
    assert!(holds(&opening, &private));

    // The hiding proof keeps the clear layout and the clear trace rows, its
    // stage field spans hold exactly the logged sends, and it adds the
    // residual segment where the stages end. Its fields differ from the clear
    // proof's from the first padded send on, since the challenges differ.
    let segment = end - at;
    let residual = (hidden_items.iter()).position(|item| item.label == "binary-residual");
    let residual = hidden_items.remove(residual.unwrap());
    assert_eq!(residual.range, at..end);
    let hidden_layout = hidden_items.iter().map(|item| {
        let shift = if item.range.start >= at { segment } else { 0 };
        (item.label, item.range.start - shift..item.range.end - shift)
    });
    let clear_layout = clear_items
        .iter()
        .map(|item| (item.label, item.range.clone()));
    assert!(hidden_layout.eq(clear_layout));
    let trace = |items: &[Item], bytes: &[u8]| {
        let rows = items.iter().filter(|item| item.label == "trace.rows");
        rows.map(|item| bytes[item.range.clone()].to_vec())
            .collect::<Vec<_>>()
    };
    let rows_written = trace(&hidden_items, &hidden);
    assert_ne!(rows_written, Vec::<Vec<u8>>::new());
    assert_eq!(rows_written, trace(&clear_items, &proof));
    let stage_fields = (hidden_items.iter())
        .filter(|item| item.range.end <= at && FIELD_KINDS.contains(&item.kind))
        .flat_map(|item| &hidden[item.range.clone()]);
    let logged = padded.iter().flat_map(|(_, _, output)| output);
    assert!(stage_fields
        .copied()
        .eq(logged.flat_map(|x| x.to_raw().to_le_bytes())));

    let sites = [Site::Rho, Site::Tau, Site::Epsilon].into_iter();
    let before = sites
        .filter(|&site| grinds.at(site, shape).is_some())
        .count();
    let mut tampered = hidden.clone();
    tampered[at + 16 * rows.definitions().len() + 8 * before + 16 * (1 + DEGREE)] ^= 1;
    let rejected = verify(&tampered, record(fixture, &plan, admitted).1);
    assert!(matches!(
        rejected,
        Err(ResidualError::Grind(Site::Round(0)))
    ));
    let bits = [Site::Rho, Site::Tau].map(|site| grinds.at(site, shape));
    (layout.auxiliary.start, bits)
}

// keep: (c) on public and committed RV64I the clear sink keeps the clear
// bytes, and the shape replay plans the pads that the recorder adds: the
// hiding proof sends the same events, each field plus the next nonzero pad,
// replays to the same plan and records rows that hold at its pads and fail
// once a pad changes. Its own residual leaves the prover and the verifier at
// one sponge state with the same claims, which hold at the pads and cells,
// its bytes differ from the clear proof in the padded fields and the
// residual segment, whose length the plan's shape alone gives, and a changed
// round nonce is rejected. The first proof's 3 affine rows and 22 products
// give `ρ` 1 bit and `τ` 3, which a swap of the two counts would change.
#[test]
fn hiding_stage_proofs_carry_their_residual() {
    let words = vec![asm::addi(5, 0, 1), asm::jolt_success()];
    let (statement, preprocessing, witness, _) = program_words_fixture_with_facts(
        Program::ShiftXor,
        1,
        words,
        0,
        ProgramMode::Public,
        Default::default(),
    );
    let (auxiliary, bits) = hiding_proof_matches_clear((&preprocessing, &statement), &witness);
    assert_eq!(
        (auxiliary, bits),
        (381, [GrindBits::new(1), GrindBits::new(3)])
    );
    let (statement, preprocessing, witness) = program_fixture(Program::ByteCopy, 7);
    let _ = hiding_proof_matches_clear((&preprocessing, &statement), &witness);
}

// keep: (c) the plan of a public RV64I shape is the plan of each of its proofs:
// programs of five and eight instructions, in one bytecode exponent and proved
// at one trace exponent, end at different PCs after different cycle counts and
// replay to the plan of the shape both headers declare.
#[test]
fn shape_plans_the_proofs_of_its_programs() {
    let backend = BinaryJoltBackend::optimized();
    let plans = [4, 7].map(|n| {
        let words = [vec![asm::addi(5, 0, 1); n], vec![asm::jolt_success()]].concat();
        let (statement, preprocessing, witness, _) = program_words_fixture_with_facts(
            Program::ShiftXor,
            3,
            words,
            0,
            ProgramMode::Public,
            Default::default(),
        );
        let proof = prover::prove(&preprocessing, &statement, &witness, &backend).unwrap();
        let fixture = (&preprocessing, &statement);
        let mut counting = Counting::default();
        let (counted, _) = replay(fixture, &proof, &mut counting);
        assert_eq!(
            counted.events(),
            replay(fixture, &proof, &mut ClearDomain).0.events()
        );
        let replayed = counting.finish().unwrap();
        assert_eq!(replayed, shape_plan(fixture, &proof).unwrap());
        replayed
    });
    assert_eq!(plans[0], plans[1]);
}

// keep: (c) a native Keccak proof (RV64I with Xkeccak, one Keccak call) is
// planned over the value domain through its wrapper, GKR, routing and Keccak
// links and the reduction stage's join of the Keccak and Xbigint claims, to
// the end of the stages.
#[test]
fn native_keccak_plan_runs_through_the_stages() {
    let config = Configuration::RV64I.with(Addon::Xkeccak);
    let row = bigint_fixture::descriptor_with_configuration(config).encode();
    let admission = Admission::admit(DescriptorPolicy::experimental(), &row).unwrap();
    let keccak = bigint_fixture::trace_configured_calls(6, &[Call::Keccak], config, &admission);
    let fixture = (&keccak.preprocessing, &keccak.statement);
    let backend = BinaryJoltBackend::optimized();
    let proof = prover::prove(fixture.0, fixture.1, &keccak.witness, &backend).unwrap();
    let plan = shape_plan(fixture, &proof);
    assert!(plan.is_ok(), "{plan:?}");
}

/// `zk`'s program under the ZK fixture row of `suite`.
fn under_suite(
    zk: &ProverPreprocessing<ZkDriver>,
    suite: HashSuite,
) -> ProverPreprocessing<ZkDriver> {
    let mut fields = zk.verifier().admission().selected_row().fields().clone();
    fields.hash_suite = suite.id();
    let row = RegistrationDescriptor::from_fields_unchecked(fields).encode();
    let admission = Admission::admit(DescriptorPolicy::experimental(), &row).unwrap();
    let config = MachineConfig::default();
    let (bytecode, image) = (zk.bytecode().clone(), zk.image());
    ProverPreprocessing::admitted(bytecode, image, config, (), &admission, RAM_START_ADDRESS)
        .unwrap()
}

// keep: (e) a kind-8 public RV64I proof under each hash suite, proved with
// the ZK driver, lays out the clear proof's stage items, with the endpoint,
// lookup and stall items that only it sends in their places, between its
// private trace commitment and its residual, and verifies through `verify` and
// the planned front. The verifier refuses a flipped root byte, a cut inside the second
// answer at that answer, a cut final residual byte at its piece, a cut inside
// the opening's first nonce at that nonce, a flipped nonce at each positive
// finalizer site, a packing message of nonzero trace, a cut before the bridge
// nonce and a trailing byte with a wire error, a flipped byte of the private
// opening, and a proof above the front's ceiling by its length, before
// `verify` plans the front and before the front's rows read the frame. The
// front's rows refuse a header of another trace exponent, and the finalizer
// refuses swapped equations and a read off the clear span before any draw.
// In every public configuration outside BitZ, a second seed changes the bytes
// of one trace, a second trace of the same shape keeps every section's offset
// through the start of the opening, whose length follows its distinct query
// positions, and both verify. A committed program whose static table has 3
// variables is refused, and the proof of one with 5 under the experimental
// policy verifies and is refused at the opening against another key's static
// table. In the configurations with Zbc, Xgf128 or Zicclsm, the
// Zbc, Xgf128 and straddle guests reserve a record class and are refused.
#[test]
fn kind_8_proof_verifies_and_refuses_tampered_openings() {
    let backend = BinaryJoltBackend::optimized();
    let words = vec![asm::addi(5, 0, 1), asm::jolt_success()];
    let (statement, clear, witness, _) = program_words_fixture_with_facts(
        Program::ShiftXor,
        1,
        words.clone(),
        0,
        ProgramMode::Public,
        Default::default(),
    );
    let (proof, mut items) = capture(|| prover::prove(&clear, &statement, &witness, &backend));
    let proof = proof.unwrap();
    let (_, at) = replay((&clear, &statement), &proof, &mut ClearDomain);
    let config = Default::default();
    let fixture = program_words_fixture_with_facts::<ZkDriver>;
    let (_, zk, witness, _) = fixture(Program::ShiftXor, 1, words, 0, ProgramMode::Public, config);
    let layout = |items: Vec<Item>, after: &str, end: usize| {
        assert!(items.iter().any(|item| item.label == after));
        let items = items.into_iter().skip_while(|item| item.label != after);
        let stages = items.skip(1).take_while(|item| item.range.end <= end);
        stages
            .map(|item| (item.label, item.range.len()))
            .collect::<Vec<_>>()
    };
    let clear_stages = layout(items.pop().unwrap(), "trace.commitment", at);
    assert_ne!(clear_stages.len(), 0);
    for suite in HashSuite::ALL {
        let zk = under_suite(&zk, suite);
        let seed = Seed::new([7; 32]);
        let prove = || binary_jolt_zk_prover::prove(&zk, &statement, &witness, &backend, seed);
        let (hidden, mut hidden_items) = capture(prove);
        let hidden = hidden.unwrap();
        let verifier = zk.verifier();
        let digest = verifier.admission().selected_row().digest();
        let context = Context::new(verifier, &digest, &statement, AdvicePolicy::Forbid, 0).unwrap();
        let hidden_items = hidden_items.pop().unwrap();
        let residual = hidden_items
            .iter()
            .find(|item| item.label == "binary-residual");
        let residual = residual.unwrap().range.start;
        let opening = hidden_items.iter().find(|item| item.label == "opening");
        let opening = opening.unwrap().range.start;
        let mut stages = layout(hidden_items, "proof.front", residual);
        let hidden_only = ["endpoint", "memory.lookup", "memory.stall"];
        let only = stages.iter().enumerate();
        let only = only.filter(|(_, (label, _))| hidden_only.contains(label));
        let only = only
            .map(|(i, &(label, len))| (i, label, len))
            .collect::<Vec<_>>();
        assert_eq!(only, HIDDEN_ONLY);
        stages.retain(|(label, _)| !hidden_only.contains(label));
        assert_eq!(stages, clear_stages);
        let refusal = |bytes: &[u8]| verify(bytes, &context, verifier).unwrap_err();
        let unwire = |error: EntryError| match error {
            EntryError::Verifier(BinaryJoltVerifierError::Wire { at, error }) => (at, error),
            error => panic!("{error:?}"),
        };
        let wire = |bytes: &[u8]| unwire(refusal(bytes));
        verify(&hidden, &context, verifier).unwrap();
        let header = binary_jolt_zk_verifier::inspect(&hidden, &context).unwrap();
        let body = header.body_offset;
        let shape = (header.log_T, header.log_K_ram);
        let front = Front::new(verifier, &statement, shape, header.reservations.clone()).unwrap();
        let sites = front.schedule().finalizer_sites().unwrap();
        let bits = [sites.cells, sites.bits, sites.joint, sites.delta];
        let bits = bits.map(|site| site.map_or(0, GrindBits::get));
        assert_eq!((header.log_T.get(), bits), (1, [5, 3, 0, 1]));
        let nonces = |sites: &[Option<GrindBits>]| 8 * sites.iter().flatten().count();
        let u = opening + nonces(&[sites.cells, sites.bits, sites.joint]);
        let a = u + (PACKING_FIELDS - 1) * 16 + nonces(&[sites.delta]);
        let flipped = |at: usize, bit: usize| {
            let mut flipped = hidden.clone();
            flipped[at] ^= 1 << bit;
            refusal(&flipped)
        };
        let _ = flipped(body + 2, 0);
        let positive = (opening..u).step_by(8).chain(sites.delta.map(|_| a - 8));
        for at in positive {
            let _ = flipped(at, 0);
        }
        let traced = (0..128).find(|&b| trace(F128::from_raw(1 << b)) == F128::from_raw(1));
        let traced = traced.unwrap();
        let untraced = flipped(u + 16 + traced / 8, traced % 8);
        assert!(matches!(
            untraced,
            EntryError::Opening(OpeningError::Trace(1))
        ));
        let _ = flipped(a + 16 + 40, 0);
        let second = body + 2 + 32 + 16;
        assert_eq!(
            wire(&hidden[..=second]),
            (second, ProofDecodeError::Truncated)
        );
        let cut = wire(&hidden[..opening - 1]);
        assert_eq!(cut, (opening - 48, ProofDecodeError::Truncated));
        let cut = wire(&hidden[..opening + 5]);
        assert_eq!(cut, (opening, ProofDecodeError::Truncated));
        let bridge = (a + 16, ProofDecodeError::Truncated);
        assert_eq!(wire(&hidden[..a + 16]), bridge);
        let trailing = [&hidden[..], &[0]].concat();
        let end = (hidden.len(), ProofDecodeError::TrailingBytes);
        assert_eq!(wire(&trailing), end);
        let mut long = hidden[..body].to_vec();
        long.resize(16 << 20, 0);
        assert_eq!(wire(&long), (0, ProofDecodeError::Length));
        let ceiling = front.ceiling(body).unwrap() as usize;
        assert!(hidden.len() <= ceiling && ceiling < long.len());
        let plan = front.plan().unwrap();
        let recorded = front.rows(&plan, &long, &context).unwrap_err();
        assert_eq!(unwire(recorded), (0, ProofDecodeError::Length));
        let mut wider = hidden.clone();
        wider[41] = 2;
        let shape = EntryError::from(DomainError::Context("shape"));
        let refused = front.rows(&plan, &wider, &context).unwrap_err();
        assert_eq!(format!("{refused:?}"), format!("{shape:?}"));
        let t = u32::from(header.log_T.get());
        let span = t as usize;
        let n_bc = verifier.program().metadata().geometry.log_K_bytecode();
        let at = Coordinates::new(front.schedule(), (t, n_bc), 0).unwrap();
        let zero = F128::from_raw(0);
        let (points, column) = (vec![zero; span + 1], [zero; 8]);
        let read = |len: usize| TraceRead::Columns {
            row_point: points[..len].to_vec(),
            column_point: column.to_vec(),
        };
        let list = |equations: [_; 6], len| Opening {
            obligations: (plan.obligations().iter())
                .map(|id| (id.clone(), AffineRow::constant(zero), read(len)))
                .collect(),
            equations: equations.map(|e| (e, AffineRow::constant(zero))),
        };
        let mut swapped = Equation::SUFFIX;
        swapped.swap(0, 1);
        let (_, session) = session(&hidden, &context).unwrap();
        let mut transcript = BinaryJoltVerifierTranscript::from_session(&session);
        let mut submit = |opening| {
            let none = |_: &_, _| Ok::<_, OpeningError>(None);
            let planned = plan.obligations();
            opening::submit(opening, planned, at, &mut transcript, none).err()
        };
        let swapped = submit(list(swapped, span));
        assert!(matches!(swapped, Some(OpeningError::Order)));
        let off = submit(list(Equation::SUFFIX, span + 1));
        assert!(matches!(off, Some(OpeningError::Row(n)) if n == span + 1));
    }
    let public = ProgramMode::Public;
    for configuration in Configuration::ALL {
        if configuration.m() || configuration.xbigint() {
            continue;
        }
        let prove = |immediate, seed| {
            let words = vec![asm::addi(5, 0, immediate), asm::jolt_success()];
            let (statement, zk, witness, _) =
                fixture(Program::ShiftXor, 1, words, 0, public, configuration);
            let seed = Seed::new([seed; 32]);
            let run = || binary_jolt_zk_prover::prove(&zk, &statement, &witness, &backend, seed);
            let (proof, mut items) = capture(run);
            let (proof, verifier) = (proof.unwrap(), zk.verifier());
            let digest = verifier.admission().selected_row().digest();
            let context = Context::new(verifier, &digest, &statement, AdvicePolicy::Forbid, 0);
            verify(&proof, &context.unwrap(), verifier).unwrap();
            let items = items.pop().unwrap().into_iter();
            let layout = items.map(|item| (item.label, item.range.start));
            (proof, layout.collect::<Vec<_>>())
        };
        let (proof, layout) = prove(1, 7);
        assert_ne!(prove(1, 8).0, proof);
        assert_eq!(prove(2, 7).1, layout);
        let committed = |immediate, n| {
            let words = [
                vec![asm::addi(5, 0, immediate); n],
                vec![asm::jolt_success()],
            ];
            let mode = ProgramMode::Committed;
            fixture(Program::ShiftXor, 3, words.concat(), 0, mode, configuration)
        };
        let seed = || Seed::new([7; 32]);
        let (statement, zk, witness, _) = committed(1, 1);
        let narrow = binary_jolt_zk_prover::prove(&zk, &statement, &witness, &backend, seed());
        let width = BodyError::Entry(EntryError::Opening(OpeningError::StaticWidth(3)));
        assert_eq!(format!("{narrow:?}"), format!("{:?}", Err::<(), _>(width)));
        let ((statement, zk, witness, _), (_, other, _, _)) = (committed(1, 7), committed(2, 7));
        let proof = binary_jolt_zk_prover::prove(&zk, &statement, &witness, &backend, seed());
        let (proof, verifier) = (proof.unwrap(), zk.verifier());
        let digest = verifier.admission().selected_row().digest();
        let context = Context::new(verifier, &digest, &statement, AdvicePolicy::Forbid, 0).unwrap();
        verify(&proof, &context, verifier).unwrap();
        let header = binary_jolt_zk_verifier::inspect(&proof, &context).unwrap();
        let shape = (header.log_T, header.log_K_ram);
        let front = Front::new(verifier, &statement, shape, header.reservations.clone()).unwrap();
        let statics = other.verifier().key().map(|key| key.static_state());
        let refused = front.finish(&front.plan().unwrap(), &proof, &context, header, statics);
        let opening = matches!(
            refused,
            Err(EntryError::Verifier(BinaryJoltVerifierError::Opening(_)))
        );
        assert!(opening, "{refused:?}");
        if configuration.zbc() || configuration.xgf128() || configuration.zicclsm() {
            let admission = Admission::fixture::<ZkBits>(configuration, public);
            let prepare = binary_fixture::prepare_with_scheme::<ZkDriver>;
            let guest = prepare(configuration, public, (), &admission);
            let (zk, statement, witness) = (&guest.preprocessing, &guest.statement, &guest.witness);
            let seed = Seed::new([7; 32]);
            let refused = binary_jolt_zk_prover::prove(zk, statement, witness, &backend, seed);
            assert!(matches!(
                refused,
                Err(BodyError::Entry(EntryError::Verifier(
                    BinaryJoltVerifierError::Descriptor(DomainError::Context("reserved classes"))
                )))
            ));
        }
    }
}

/// The absolute trace `x + x² + … + x^(2^127)`.
fn trace(x: F128) -> F128 {
    let squares = std::iter::successors(Some(x), |y| Some(*y * *y));
    squares.take(128).fold(F128::from_raw(0), |s, y| s + y)
}

/// The index, label and length of each stage item that only a kind-8 front
/// sends: its private endpoint vector of 66 fields, the lookup round and its
/// nonce, and the stall group's initial nonce, its round with its nonce and its
/// exit.
const HIDDEN_ONLY: [(usize, &str, usize); 7] = [
    (103, "endpoint", 1056),
    (365, "memory.lookup", 32),
    (366, "memory.lookup", 8),
    (367, "memory.stall", 8),
    (368, "memory.stall", 48),
    (369, "memory.stall", 8),
    (370, "memory.stall", 48),
];

// keep: (c) at both ends of the admitted trace range, the plan of an RV64I
// front without records has the closed form's pads and intermediates, and the
// scheduled level-0 carry holds them with the shape, residual and bridge cells.
// The ZK row admits only public programs, whose bytecode, encoded rows and
// halt table each hold `2^n` entries: this one-instruction front peaks at
// 2.6 GB at `n = 24`, so the admitted 28 would need about 41 GB.
#[test]
fn private_trace_carry_covers_the_front() {
    let configuration = Configuration::RV64I;
    let memory_layout = MemoryLayout::try_new(&MemoryConfig {
        max_input_size: 8,
        max_output_size: 8,
        max_trusted_advice_size: 0,
        max_untrusted_advice_size: 0,
        stack_size: 0,
        heap_size: 8 << 31,
        program_size: Some(8),
    })
    .unwrap();
    let lowest = memory_layout.get_lowest_address();
    let device = JoltDevice {
        memory_layout,
        ..JoltDevice::default()
    };
    let statement = Statement {
        continuation: None,
        device,
    };
    let admission = Admission::fixture::<ZkBits>(configuration, ProgramMode::Public);
    let digest = admission.selected_row().digest();
    let profile = configuration.source_profile();
    let halt = decode_instruction(asm::jolt_success(), RAM_START_ADDRESS, false, &profile);
    let halt = [halt.unwrap()];
    for (n_bc, ram) in [(24, 31), (2, configuration.min_log_ram())] {
        let layout = Layout::new_with_configuration(n_bc, ram, lowest, configuration).unwrap();
        let bytecode = Bytecode::preprocess(&halt, &layout).unwrap();
        let program = PublicProgram::new(&bytecode, vec![], RAM_START_ADDRESS).unwrap();
        let verifier = VerifierPreprocessing::public(program, (), &admission);
        let verifier = verifier.with_descriptor(digest).unwrap();
        for t in [1, 28] {
            let shape = (TraceExponent::try_from(t).unwrap(), ram as u8);
            let front = Front::new(&verifier, &statement, shape, Reservations::default()).unwrap();
            let plan = front.plan().unwrap();
            let pads = plan.layout().unwrap().num_pads;
            let shape_cells = single_shape_bits(t as u32, n_bc).unwrap().div_ceil(128) as usize;
            let k = plan.rounds();
            let cells = Cells { base: 0, k }.count() + BRIDGE_CELLS;
            let scheduled = front.schedule().private_level(0).unwrap().unwrap().carry();
            let closed = front_pads(t as u32, n_bc, ram).unwrap() as usize;
            assert_eq!((t, n_bc, pads), (t, n_bc, closed));
            assert!(
                shape_cells + pads + cells <= scheduled,
                "t = {t}, n = {n_bc}"
            );
        }
    }
}
