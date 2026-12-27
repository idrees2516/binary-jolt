//! The stream prover's sends against the reads of each planned batch's verifier.
use super::fixture::{self, Prepared};
use super::sends::{
    events, finish, prove, prove_statement, request, Offsets, Selected, Unpad, CYCLES, SLOTS,
};
use super::{admit, zbc_singleton};
use crate::commitment::driver::BitsCommitmentDriver;
use crate::continuation::{chunk_execution, committed_program, ChunkWitness};
use crate::plane::BinaryJoltWitness;
use crate::prover::ProverPreprocessing;
use crate::stages::memory::advice::prove_stream;
use crate::witness_fixtures::asm;
use binary_jolt_arith::{Addon, Configuration, LOG_SHEET_COLUMNS, ROW_WORDS};
use binary_jolt_transcript::event::{Action, Checked, ClearSends, Encoding, EventId, Message};
use binary_jolt_transcript::schedule::Output;
use binary_jolt_transcript::LaneKeccak;
use binary_jolt_verifier::advice::reduction::{
    advice_columns_event, advice_evaluation_event, advice_round_event, verify_stream, DEGREE, STAGE,
};
use binary_jolt_verifier::advice::AdviceRegion;
use binary_jolt_verifier::bitz::bridge::coverage::binary_coverage_event;
use binary_jolt_verifier::continuation::snapshot_event;
use binary_jolt_verifier::ids::{CommittedPolynomial, OpeningId, RelationId, VirtualPolynomial};
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::proof::stream::{ProofChannel, Stream};
use binary_jolt_verifier::proof::LinkPresence;
use binary_jolt_verifier::stages::engine::{self, Batch, Instance};
use binary_jolt_verifier::stages::memory::image::verify::Inputs;
use binary_jolt_verifier::stages::memory::image::{
    ImageInitEval, MemoryImageBatchInputPoints, MemoryImageBatchSumchecks,
};
use binary_jolt_verifier::stages::memory::read::verify::{Prepared as ReadBatch, ReadInputs};
use binary_jolt_verifier::stages::memory::read::{
    MemoryReadBatchInputClaims, MemoryReadBatchInputPoints, MemoryReadBatchSumchecks,
};
use binary_jolt_verifier::stages::memory::value::verify::{
    Inputs as ValueInputs, Prepared as ValueBatch, ValueInputClaims,
};
use binary_jolt_verifier::stages::memory::value::MemoryValueBatchSumchecks;
use binary_jolt_verifier::stages::reduce::cycles::columns::{
    column_partials_event, COLUMNS_DEGREE,
};
use binary_jolt_verifier::stages::reduce::cycles::verify::{parts, ReductionShape};
use binary_jolt_verifier::stages::reduce::cycles::ReduceCyclesBatchSumchecks;
use binary_jolt_verifier::stages::spartan::lane::SpartanLaneBatchSumchecks;
use binary_jolt_verifier::statement::{Statement, TraceExponent};
use binary_jolt_verifier::test_utils::dump::{verify_dump, Value};
use binary_jolt_verifier::transcript::{recorded_fixture, Fields128, RecordedTranscript};
use binary_jolt_verifier::verifier::{
    outer_groups, outer_plan, replay_bytes_in, replay_chunk_bytes, verify, Chunk, OuterMember,
    VerifyRequest,
};
use binary_jolt_verifier::whir::WhirBits;
use jolt_field::{Zero, F128};
use jolt_transcript::{ClearDomain, ProverState, Transcript};
use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

fn batch_events<B: Batch<ClearDomain>>(batch: &B) -> Vec<(Action, EventId<'static>)> {
    let instance = Instance::<_, ClearDomain>::new(batch).unwrap();
    instance.plan().events().collect()
}

/// The `spartan.outer` plan events of the groups `prepared`'s statement hosts.
fn outer_events(prepared: &Prepared) -> Vec<(Action, EventId<'static>)> {
    let statement = &prepared.statement;
    let (checked, ..) = admit(&prepared.preprocessing, statement, &prepared.witness).unwrap();
    let groups = outer_groups(checked.sparse_geometry(), checked.records().unwrap());
    let batch = SpartanLaneBatchSumchecks::for_geometry(checked.log_T()).unwrap();
    let plan = outer_plan(&batch, groups.iter().flatten().map(OuterMember::window));
    plan.unwrap().events().collect()
}

type Tape = Vec<(Action, EventId<'static>)>;

const VALUE: &str = "cycles.straddle_value";

/// The `router.slots` events with `gathers` prefix targets and an exit of
/// `exit` fields after the six word-bit rounds.
fn slot_tape(gathers: usize, exit: usize) -> Tape {
    [
        events(Action::Skip, SLOTS, Message::Input, 0..1, 0..1, 1),
        events(Action::Skip, SLOTS, Message::Input, 1..2, 0..1, gathers),
        events(Action::Send, SLOTS, Message::Round, 0..1, 0..6, 2),
        events(Action::Send, SLOTS, Message::Exit, 0..1, 0..1, exit),
        events(Action::Send, SLOTS, Message::Round, 0..1, 6..17, 2),
        events(Action::Send, SLOTS, Message::Output, 0..1, 0..1, 5),
    ]
    .into_iter()
    .flatten()
    .collect()
}

/// The cycle router events after `slots`: five skipped folds, the gather
/// input, three rounds, then the canonical native openings, which alternate
/// between sent and skipped aliases.
fn cycle_tape(slots: Tape, gather: Action, outputs: &[(usize, usize)]) -> Tape {
    let cycles = [
        events(Action::Skip, CYCLES, Message::Input, 0..1, 0..1, 5),
        events(gather, CYCLES, Message::Input, 5..6, 0..1, 1),
        events(Action::Send, CYCLES, Message::Round, 0..1, 0..3, 5),
    ];
    let outputs = outputs
        .iter()
        .enumerate()
        .flat_map(|(i, &(member, width))| {
            let action = [Action::Send, Action::Skip][i % 2];
            events(
                action,
                CYCLES,
                Message::Output,
                member..member + 1,
                0..1,
                width,
            )
        });
    let mut tape = slots;
    tape.extend(cycles.into_iter().flatten().chain(outputs));
    tape
}

/// Canonical native order per member: Variant's ten cells and its advice;
/// Shift reuses Rs2; Memory reuses RdPre and PosRa0; Compare keeps only its
/// key kind; Branch reuses both PCs.
const NATIVE: [(usize, usize); 8] = [
    (0, 11),
    (11, 1),
    (12, 4),
    (16, 1),
    (17, 1),
    (18, 4),
    (22, 1),
    (23, 4),
];

/// The plan events of `stage` at the geometry of `statement`, with the output
/// events (action, width) of `outputs`.
fn plan_events<S: BitsCommitmentDriver>(
    proving: Proving<'_, S>,
    stage: &'static str,
    outputs: &[(Action, usize)],
) -> Vec<(Action, EventId<'static>)> {
    let mut member = 0;
    let outputs = outputs.iter().flat_map(|&(action, width)| {
        member += width;
        let members = member - width..member - width + 1;
        events(action, stage, Message::Output, members, 0..1, width)
    });
    let planned = geometry_events(proving, stage).into_iter();
    (planned.filter(|(_, id)| id.message != Message::Output))
        .chain(outputs)
        .collect()
}

type Proving<'a, S> = (
    &'a ProverPreprocessing<S>,
    &'a Statement,
    &'a BinaryJoltWitness,
);

/// The plan events of `stage` at the geometry of `statement`, without ports.
fn geometry_events<S: BitsCommitmentDriver>(
    (preprocessing, statement, witness): Proving<'_, S>,
    stage: &str,
) -> Vec<(Action, EventId<'static>)> {
    let (checked, ..) = admit(preprocessing, statement, witness).unwrap();
    let (log_T, layout) = (checked.log_T(), checked.layout());
    let gf = LinkPresence::of_families(checked.families()).gf;
    let transcript =
        &mut ProverState::<LaneKeccak>::new_with_seed(&[0; 32].into(), &0_u64, [0; 32]);
    match stage {
        "memory.read" => {
            let mut batch = MemoryReadBatchSumchecks::for_geometry(log_T, layout).unwrap();
            batch.registers_read_checking = batch.registers_read_checking.with_pair_reads(gf);
            if checked
                .continuation()
                .is_some_and(|chunk| chunk.has_output())
            {
                batch.ram_output_check = None;
            }
            let challenges = batch.draw_challenges(transcript).unwrap();
            let output = batch.ram_output_check.as_ref();
            let claims = MemoryReadBatchInputClaims {
                registers_read_checking: Default::default(),
                ram_read_checking: Default::default(),
                ram_output_check: output.map(|_| Default::default()),
            };
            let points = MemoryReadBatchInputPoints {
                registers_read_checking: batch.registers_read_checking.input_points(),
                ram_read_checking: batch.ram_read_checking.input_points(),
                ram_output_check: output.map(|_| Default::default()),
            };
            let cells = ReadInputs::installed(&batch, &claims);
            batch_events(&ReadBatch::new(&batch, &points, &challenges, cells))
        }
        "memory.value" => {
            let mut batch = MemoryValueBatchSumchecks::for_geometry(log_T, layout).unwrap();
            batch.registers_val_evaluation = batch.registers_val_evaluation.with_pair_writes(gf);
            let challenges = batch.draw_ordered_challenges(transcript).unwrap();
            let inputs = ValueInputs {
                points: batch.input_points(),
                claims: ValueInputClaims {
                    registers_val_evaluation: Default::default(),
                    ram_val_evaluation: Default::default(),
                },
                batch,
            };
            batch_events(&ValueBatch::new(
                &inputs,
                &challenges,
                &Default::default(),
                Default::default(),
            ))
        }
        "reduce.cycles" => {
            let batch = ReduceCyclesBatchSumchecks::for_geometry(log_T, layout).unwrap();
            let shape = ReductionShape::new(&checked).unwrap();
            let degrees: Vec<&[usize]> = shape.family.as_deref().into_iter().collect();
            let parts = parts(batch.bits_reduction.columns(), shape.family.is_some());
            let plan = engine::plan("reduce.cycles", &batch.geometry().unwrap(), &degrees, parts);
            let hosted = 4..4 + usize::from(shape.family.is_some());
            let inputs = events(Action::Skip, "reduce.cycles", Message::Input, 0..1, 0..1, 4)
                .chain(events(
                    Action::Skip,
                    "reduce.cycles",
                    Message::Input,
                    hosted,
                    0..1,
                    1,
                ));
            let plan = plan.unwrap();
            let rest = plan.events().filter(|(_, id)| id.message != Message::Input);
            inputs.chain(rest).collect()
        }
        "open.columns" => {
            let sheets = checked.families().placement().log_committed_sheets();
            let rounds = 0..LOG_SHEET_COLUMNS + sheets;
            let rounds = events(
                Action::Send,
                "open.columns",
                Message::Round,
                0..1,
                rounds,
                COLUMNS_DEGREE,
            );
            rounds.chain([column_partials_event()]).collect()
        }
        _ => {
            let m = (preprocessing.verifier().program())
                .metadata()
                .geometry
                .log_image_words();
            let relation = ImageInitEval::new(vec![F128::zero(); m], vec![F128::zero(); 6], 0, m);
            let relation = relation.unwrap();
            batch_events(&Inputs {
                points: MemoryImageBatchInputPoints {
                    image_init_eval: relation.input_points(),
                },
                batch: MemoryImageBatchSumchecks {
                    image_init_eval: relation,
                },
            })
        }
    }
}

/// What a program's planned batch did: the prover's events and the
/// verifier's receives and operations, without values.
type Work = (
    Vec<(Action, String, usize)>,
    Vec<(String, usize, usize, usize)>,
    Vec<(&'static str, usize)>,
);

/// Proves `prepared` with the plan's events checked and offset, and verifies
/// the proof only through the unpadding domain.
fn agree(
    prepared: &Prepared,
    stages: &'static [&'static str],
    expected: &[(Action, EventId<'_>)],
) -> Work {
    let stage = stages[0];
    let (reference, _) = prove(prepared, &mut ClearSends);
    let offsets = Offsets {
        stage,
        ..Offsets::default()
    };
    let mut sends = Selected(stages, Checked::new(offsets, expected));
    let (proof, prover) = prove(prepared, &mut sends);
    let offsets = finish(sends);
    assert_ne!(proof, reference, "{stage}");
    let mut unpad = Unpad {
        stage,
        ..Unpad::default()
    };
    let verifier =
        replay_bytes_in::<RecordedTranscript, _, _>(request(prepared, &proof), &mut unpad).unwrap();
    assert_eq!(verifier.events(), prover.events(), "{stage}");
    assert!(verify(request(prepared, &proof)).is_err(), "{stage}");

    check_reads(expected, &offsets, &unpad);
    (offsets.log, unpad.log, unpad.ops)
}

/// Checks that the verifier received exactly the sends of `expected`, each
/// read in full at the cursor where the prover sent it.
fn check_reads(expected: &[(Action, EventId<'_>)], offsets: &Offsets, unpad: &Unpad) {
    let stage = offsets.stage;
    let sent =
        (expected.iter()).filter(|(action, id)| *action == Action::Send && id.stage == stage);
    let receives: Vec<_> = (unpad.log.iter())
        .map(|(id, _, width, reads)| {
            assert_eq!(width, reads, "{id}");
            id.clone()
        })
        .collect();
    assert_eq!(
        receives,
        sent.map(|(_, id)| format!("{id:?}")).collect::<Vec<_>>()
    );
    let cursors = |log: &[(Action, String, usize)]| {
        (log.iter())
            .filter(|(action, id, _)| *action == Action::Send && id.contains(stage))
            .map(|(_, id, cursor)| (id.clone(), *cursor))
            .collect::<Vec<_>>()
    };
    let read: Vec<_> = (unpad.log.iter())
        .map(|(id, cursor, ..)| (id.clone(), *cursor))
        .collect();
    assert_eq!(read, cursors(&offsets.log), "{}", offsets.stage);
    assert_eq!(unpad.lanes, offsets.lanes, "{}", offsets.stage);
}

fn program(configuration: Configuration, mode: ProgramMode, body: &[u32]) -> Prepared {
    let words = [body, &[asm::jolt_success()]].concat();
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    fixture::prepare_elf(&elf, configuration, mode, &[])
}

/// A committed RV64I program whose shape does not depend on `value`.
fn image(value: i32) -> Prepared {
    let body = [asm::addi(5, 0, value), asm::addi(6, 5, 1)];
    program(Configuration::RV64I, ProgramMode::Committed, &body)
}

/// A committed Zicclsm program with one straddling store and load, whose
/// shape does not depend on `value`.
fn straddle(value: i32) -> Prepared {
    let body = [
        asm::auipc(5, 1),
        asm::addi(6, 0, value),
        asm::sh(5, 6, 7),
        asm::lh(10, 5, 7),
    ];
    program(
        Configuration::RV64I.with(Addon::Zicclsm),
        ProgramMode::Committed,
        &body,
    )
}

/// A committed Zicclsm program whose straddling stores grow the committed
/// table, and whose shape does not depend on `value`.
fn growth(value: i32) -> Prepared {
    let mut body = vec![asm::auipc(5, 4), asm::addi(6, 0, value)];
    body.extend([asm::sd(5, 6, 3); 769]);
    program(
        Configuration::RV64I.with(Addon::Zicclsm),
        ProgramMode::Committed,
        &body,
    )
}

/// The u64 GF(2^128) multiply program, whose register reads and writes pair.
fn gf(value: i32) -> Prepared {
    let mut words = fixture::single_record_words(1);
    words[2] = asm::addi(2, 0, value);
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    fixture::prepare_elf(
        &elf,
        fixture::family_configuration(1),
        ProgramMode::Public,
        &[],
    )
}

// keep: (c) under an offset sink, each planned batch produces exactly its
// plan's events, the verifier receives exactly its plan's sends at the same
// cursors, only the unpadding verifier accepts, and two programs of one shape
// do the same work; paired registers add their cells, and with straddle ports
// read sends RA and WA and value sends WA last; a growing family defers to
// `open.columns`, which sends its rounds and partials
#[test]
fn planned_batches_send_what_their_plans_read() {
    let zicclsm = Configuration::RV64I.with(Addon::Zicclsm);
    let xkeccak = Configuration::RV64I.with(Addon::Xkeccak);
    let base = [asm::auipc(20, 0), asm::addi(20, 20, -8)];
    let keccak = |at| {
        let words = [
            asm::addi(10, 0, 1),
            asm::slli(10, 10, 31),
            asm::addi(10, 10, at),
        ];
        program(
            xkeccak,
            ProgramMode::Public,
            &[&base[..], &words, &[0xc200_000b]].concat(),
        )
    };
    let store = |value, load: &[u32]| {
        let words = [
            asm::auipc(18, 1),
            asm::addi(19, 0, value),
            asm::sd(18, 19, 7),
        ];
        program(
            zicclsm,
            ProgramMode::Public,
            &[&base[..], &words, load].concat(),
        )
    };
    let value = events(Action::Send, VALUE, Message::Output, 0..1, 1..2, 4);
    let value = value.map(|(action, id)| {
        (
            action,
            EventId {
                encoding: Encoding::Vector,
                ..id
            },
        )
    });
    let zbc = cycle_tape(
        slot_tape(5, 1),
        Action::Skip,
        &[&NATIVE[..], &[(27, 8)]].concat(),
    );
    let hash = [&NATIVE[..], &[(27, 6), (33, 4), (37, 1)]].concat();
    let hash = cycle_tape(slot_tape(2, 3), Action::Send, &hash);
    let same =
        |prepared: Prepared, other: Prepared, stages: &'static [&'static str], tape: Tape| {
            let work = agree(&prepared, stages, &tape);
            assert_ne!(work.1, Vec::new(), "{stages:?}");
            assert_eq!(agree(&other, stages, &tape), work, "{stages:?}");
        };
    same(zbc_singleton(2), zbc_singleton(1), &[SLOTS, CYCLES], zbc);
    // Straddles with no port provider exit with `[c_native, c_mem]`.
    let load = [asm::ld(20, 18, 7)];
    same(store(7, &load), store(9, &load), &[SLOTS], slot_tape(4, 2));
    // Keccak alone gathers two hash claims; the cycle router joins no
    // gather, so its input after the five folds is a sent port link, and
    // its port openings follow the native ones.
    same(keccak(1024), keccak(1032), &[SLOTS, CYCLES], hash);
    // A store-only straddle value has occurrence 1 and none before it.
    same(store(7, &[]), store(9, &[]), &[VALUE], value.collect());
    type Row = (
        &'static [&'static str],
        fn(i32) -> Prepared,
        &'static [(Action, usize)],
    );
    let (read, update): (&[&str], &[&str]) = (&["memory.read"], &["memory.value"]);
    let rows: [Row; 7] = [
        (&["memory.image"], image, &[(Action::Send, 256)]),
        (read, image, &[(Action::Send, 7)]),
        (read, gf, &[(Action::Send, 11)]),
        (update, gf, &[(Action::Send, 6), (Action::Skip, 2)]),
        (
            read,
            straddle,
            &[(Action::Send, 7), (Action::Send, 2), (Action::Send, 1)],
        ),
        (update, image, &[(Action::Send, 4), (Action::Skip, 2)]),
        (
            update,
            straddle,
            &[(Action::Send, 4), (Action::Skip, 2), (Action::Send, 1)],
        ),
    ];
    for (stages, program, outputs) in rows {
        let prepared = program(3);
        let proving = (
            &prepared.preprocessing,
            &prepared.statement,
            &prepared.witness,
        );
        let tape = plan_events(proving, stages[0], outputs);
        same(prepared, program(9), stages, tape);
    }
    for stages in [&["reduce.cycles"][..], &["open.columns"]] {
        let prepared = growth(3);
        let proving = (
            &prepared.preprocessing,
            &prepared.statement,
            &prepared.witness,
        );
        let tape = geometry_events(proving, stages[0]);
        same(prepared, growth(9), stages, tape);
    }
}

// keep: (b) a binary product's coverage count binds the message the sink
// sent, as the verifier binds what it reads, not the clear count
#[test]
fn coverage_count_binds_the_sent_message() {
    let (prepared, event) = (zbc_singleton(2), binary_coverage_event(0));
    let expected = [(Action::Send, event)];
    let offsets = Offsets {
        stage: event.stage,
        ..Offsets::default()
    };
    let mut sends = Selected(&[event.stage], Checked::new(offsets, &expected));
    let (proof, prover) = prove(&prepared, &mut sends);
    let [sent] = &finish(sends).sent[..] else {
        panic!("one coverage send")
    };
    let mut message = recorded_fixture(b"coverage");
    message.append(&Fields128::new(sent, 1).unwrap());
    assert!(prover.events().contains(message.events().last().unwrap()));
    let mut unpad = Unpad {
        stage: event.stage,
        ..Unpad::default()
    };
    let request = request(&prepared, &proof);
    let verifier = replay_bytes_in::<RecordedTranscript, _, _>(request, &mut unpad).unwrap();
    assert_eq!(verifier.events(), prover.events());
}

// keep: (c) under an offset sink, the outer batch with a hosted GF(2) product
// produces exactly the plan the verifier builds from the public shape
#[test]
fn outer_batch_sends_what_its_plan_reads() {
    let (prepared, stages) = (zbc_singleton(2), &["spartan.outer"]);
    let expected = outer_events(&prepared);
    assert!(expected.iter().any(|(_, id)| id.member > 0));
    assert!(
        !agree(&prepared, stages, &expected).1.is_empty(),
        "{stages:?}"
    );
}

// keep: (c) batch `memory.value` opens RAM Store and Inc as the register
// member's cells, under their own opening identities, and the two differ
#[test]
fn value_reuses_the_register_store_and_inc() {
    let prepared = fixture::prepare(Configuration::RV64I, ProgramMode::Public);
    let (proof, _) = prove(&prepared, &mut ClearSends);
    let (verified, dump) = verify_dump(request(&prepared, &proof));
    verified.unwrap();
    let opening = |wanted| {
        dump.iter().find_map(|(key, value)| match value {
            Value::Opening { id, value, .. } if key.stage == "memory.value" && *id == wanted => {
                Some(*value)
            }
            _ => None,
        })
    };
    let [registers, ram] = [
        RelationId::RegistersValEvaluation,
        RelationId::RamValEvaluation,
    ]
    .map(|relation| {
        let store = OpeningId::virtual_polynomial(VirtualPolynomial::Store, relation);
        [
            store,
            OpeningId::committed(CommittedPolynomial::Inc, relation),
        ]
        .map(opening)
    });
    assert_eq!(registers, ram);
    assert!(registers.iter().all(Option::is_some) && registers[0] != registers[1]);
}

// keep: (e) a lone Sponge partition sends its address under the partition's
// ordinal 1, and the verifier reads it through the caller's domain: only the
// unpadding verifier accepts
#[test]
fn sponge_address_goes_through_the_callers_domain() {
    let stage = "bytecode.keccak_address";
    let keccak_f = 0xc200_000b;
    let words = [
        asm::addi(10, 0, 1),
        asm::slli(10, 10, 31),
        asm::addi(10, 10, 1024),
        keccak_f,
        asm::jolt_success(),
    ];
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let configuration = Configuration::RV64I.with(Addon::Xkeccak);
    let prepared = fixture::prepare_elf(&elf, configuration, ProgramMode::Public, &[]);
    let tape: Vec<_> = events(Action::Send, stage, Message::Input, 0..1, 1..2, 1).collect();
    assert_eq!(
        agree(&prepared, &["bytecode.keccak_address"], &tape)
            .1
            .len(),
        1
    );
}

// keep: (c) under an offset sink, the advice evaluation, each round and the
// columns go out under their identities, and only the unpadding verifier accepts
#[test]
fn advice_bindings_send_what_the_verifier_reads() {
    let region = AdviceRegion::opening_domain().next().unwrap();
    let rows = vec![[0x8137; ROW_WORDS]; 1 << region.geometry().log_rows];
    let address = vec![F128::from_raw(3); usize::from(region.log_words())];
    let bit = [F128::from_raw(5); 6];
    let mut expected = vec![advice_evaluation_event()];
    expected.extend((0..address.len()).map(|round| advice_round_event(round, DEGREE)));
    expected.push(advice_columns_event());
    let offsets = Offsets {
        stage: STAGE,
        ..Offsets::default()
    };
    let mut sends = Checked::new(offsets, &expected);
    let (mut prover, mut wire) = (recorded_fixture(b"advice"), Output::default());
    let sink = (&mut prover, &mut wire, &mut sends);
    let reduced = prove_stream(&region, &rows, &address, &bit, sink);
    let (offsets, bytes) = (sends.finish().unwrap(), wire.into_bytes());
    let channel = || ProofChannel {
        stream: Stream::new(&bytes, 72),
        transcript: recorded_fixture(b"advice"),
    };
    let mut unpad = Unpad {
        stage: STAGE,
        ..Unpad::default()
    };
    let mut padded = channel();
    let verified = verify_stream(&region, &address, &bit, &mut padded, &mut unpad);
    assert_eq!(verified.unwrap(), reduced.unwrap());
    assert_eq!(padded.transcript.events(), prover.events());
    assert!(verify_stream(&region, &address, &bit, &mut channel(), &mut ClearDomain).is_err());
    check_reads(&expected, &offsets, &unpad);
}

/// The chunks of 20 `addi` and `jolt_success` at `log_T` 4.
pub(super) fn addi_chunks() -> (ProverPreprocessing<WhirBits>, Vec<ChunkWitness>) {
    let mut words = vec![asm::addi(5, 0, 1); 20];
    words.push(asm::jolt_success());
    let (preprocessing, statement, facts) = committed_program(&words, Configuration::RV64I, None);
    let (log_T, parameters) = (TraceExponent::literal::<4>(), Default::default());
    let chunks = chunk_execution(&preprocessing, &statement, log_T, &facts, None, &parameters);
    (preprocessing, chunks.unwrap().chunks)
}

// keep: (c) each chunk sends its present snapshot vector under its fixed
// ordinal, the first chunk's output with occurrence 1 and nothing at 0, and the
// first chunk's read and value batches, without a final RAM claim, send what
// their plans read
#[test]
fn snapshots_send_what_the_chunk_verifier_reads() {
    let (preprocessing, chunks) = addi_chunks();
    assert_eq!(chunks.len(), 2);
    for (chunk, occurrence) in chunks.iter().zip([1, 0]) {
        let (action, mut event) = snapshot_event(occurrence == 0);
        event.occurrence = occurrence;
        let proving = (&preprocessing, &chunk.statement, &chunk.witness);
        let mut stages = vec![("memory.snapshot", vec![(action, event)])];
        if occurrence == 1 {
            let value = [(Action::Send, 4), (Action::Skip, 2)];
            stages.push((
                "memory.read",
                plan_events(proving, "memory.read", &[(Action::Send, 6)]),
            ));
            stages.push(("memory.value", plan_events(proving, "memory.value", &value)));
        }
        for (stage, expected) in stages {
            let offsets = Offsets {
                stage,
                ..Offsets::default()
            };
            let mut sends = Selected(&[stage], Checked::new(offsets, &expected));
            let (proof, prover) =
                prove_statement(&preprocessing, &chunk.statement, &chunk.witness, &mut sends);
            let offsets = finish(sends);
            let verifier = preprocessing.verifier();
            let request =
                || VerifyRequest::chunk_bytes(verifier, &chunk.statement, &proof, Chunk::default());
            let mut unpad = Unpad {
                stage,
                ..Unpad::default()
            };
            let replayed = replay_chunk_bytes::<RecordedTranscript, _, _>(request(), &mut unpad);
            assert_eq!(replayed.unwrap().events(), prover.events());
            assert!(verify(request()).is_err());
            check_reads(&expected, &offsets, &unpad);
        }
    }
}

// keep: (c) under an offset sink, a public program's bytecode batch hosting
// one binary record emits exactly the events written from its public shape
// (derived native and record inputs, three rounds, the address, the columns
// the verifier derives, then the record's three outputs), the verifier
// receives its sends at the same cursors, only the unpadding verifier accepts,
// and two programs of one shape do the same work
#[test]
fn bytecode_sends_what_its_public_shape_reads() {
    let stage = "memory.bytecode";
    let tape = [
        events(Action::Skip, stage, Message::Input, 0..2, 0..1, 1),
        events(Action::Send, stage, Message::Round, 0..1, 0..3, 2),
        events(Action::Send, stage, Message::Output, 0..1, 0..1, 1),
        events(Action::Skip, stage, Message::Output, 1..2, 0..1, 256),
        events(Action::Send, stage, Message::Output, 257..258, 0..1, 3),
    ];
    let tape: Vec<_> = tape.into_iter().flatten().collect();
    let work = |funct3| agree(&zbc_singleton(funct3), &["memory.bytecode"], &tape);
    let two = work(2);
    assert!(!two.1.is_empty(), "{stage}");
    assert_eq!(work(3), two, "{stage}");
}
