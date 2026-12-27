#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use std::array::IntoIter;
use std::cell::Cell;

use super::*;
use crate::device::bytes_of;
use crate::device::schedule::outer::ROW_PATCH_FIELDS;
use crate::device::{fits, whir, PlanError};
use binary_jolt_arith::family::capacity::RecordEntries;
use binary_jolt_arith::{Addon, Configuration, CycleFacts};
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::commitment::{BitsCommitmentProver, CommitExecution, PcsDispatchError};
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::optimized::source::SourcePreparation;
use binary_jolt_prover::plane::{BinaryJoltWitness, BinaryWitnessView, DigitWord};
use binary_jolt_prover::prover::{
    prove_admitted_in, prove_with_transcript, ClearSends, CpuBackend, CpuKernels,
    ProverPreprocessing, ProvingBackend, TraceCommit, TraceRows,
};
use binary_jolt_prover::stages::spartan::lane as spartan_outer;
use binary_jolt_prover::test_programs::{program_words_fixture_with_facts, Program};
use binary_jolt_transcript::inspect_prover_lane;
use binary_jolt_transcript::schedule::{run_host, OpSink, ProducerInputs, RoundMessage};
use binary_jolt_verifier::commitment::{BitsCommitmentScheme, BitsGeometry};
use binary_jolt_verifier::grinding::PhaseTable;
use binary_jolt_verifier::grinding::VectorProver;
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::proof::{
    inspect_checked,
    stream::{ProofReads, Stream},
};
use binary_jolt_verifier::stages::engine::{self, Decoded, Instance};
use binary_jolt_verifier::stages::spartan::lane::verify;
use binary_jolt_verifier::statement::{CheckedInputs, Statement};
use binary_jolt_verifier::transcript::{PreparedTranscript, RecordedTranscript};
use binary_jolt_verifier::verifier::{
    verify as verify_proof, ByteAdmission, Chunk, Outer, OuterShape, Single, VerifyRequest,
};
use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
use binary_jolt_verifier::whir::WhirBits;
use jolt_transcript::{ClearDomain, TranscriptEvent};

type Fixture = (
    Statement,
    ProverPreprocessing<WhirBits>,
    BinaryJoltWitness,
    Vec<CycleFacts>,
);

/// The smallest `log T` whose trace commit has the folded WHIR kernel's 32
/// lanes; a smaller trace commits on the CPU.
const SESSION_LOG_T: u8 = 7;

fn fixture(configuration: Configuration, log_t: u8) -> Fixture {
    let program = Program::CountingLoop;
    let mode = ProgramMode::Committed;
    program_words_fixture_with_facts(program, log_t, program.words(), 3, mode, configuration)
}

/// Answers each round with the CPU proof's message and each output with its claim.
struct Cpu(Vec<RoundMessage>, IntoIter<F128, OUTPUTS>);

impl OpSink for Cpu {
    fn round_message(
        &mut self,
        round: u32,
        _: ProducerInputs<'_>,
    ) -> Result<RoundMessage, Failure> {
        self.0.get(round as usize).cloned().ok_or(Failure::Sink)
    }

    fn computed_field(&mut self, _: u32, _: ProducerInputs<'_>) -> Result<F128, Failure> {
        self.1.next().ok_or(Failure::Sink)
    }
}

// keep: (d) the CPU's rounds, run through the device schedule, replay into the CPU batch's wire, point and end state, (e) and the route leaves a plan with a member it does not host to the CPU
#[test]
fn cpu_rounds_replay_into_the_cpu_batch() {
    let log_t = 6;
    let (statement, preprocessing, witness, _) = fixture(Configuration::RV64I, log_t);
    let backend = BinaryJoltBackend::optimized();
    let (proof, cpu) = prove_with_transcript::<_, RecordedTranscript>(
        &preprocessing,
        &statement,
        &witness,
        &backend,
    )
    .unwrap();
    // RV64I has no extension phases before the protected outer point.
    let base = cpu.grinds().first().unwrap().event;
    let mut drawn = RecordedTranscript::scripted_by(cpu.inner_at(base), cpu.script().clone());
    let vectors = &mut VectorProver::for_statement(
        PhaseTable::for_outer(log_t.into())
            .unwrap()
            .planned_phases(),
    );
    let batch = verify::from_log_T(log_t.into(), &mut drawn, vectors).unwrap();
    let challenges = batch.draw_challenges(&mut drawn).unwrap();
    let start = base + drawn.events().len();
    let mut shape = Shape::new(log_t.into(), 1, Vec::new());
    shape.outer(0).unwrap();
    let plan = fits(&shape).unwrap();
    let estimate = plan
        .regions()
        .iter()
        .find(|(r, _)| r.name == "spartan.outer");
    assert_eq!(
        estimate.unwrap().0.bytes,
        0,
        "exact tables replace the estimate"
    );
    let layout = shape.outer_layout().unwrap();
    assert_eq!(schedule(&batch, &challenges).unwrap(), layout.schedule);

    let reads = ProofReads::capture(|| {
        verify_proof(VerifyRequest::bytes(
            preprocessing.verifier(),
            &statement,
            &proof,
            ByteAdmission::Execution,
            Single::default(),
        ))
    })
    .unwrap();
    let first = reads.round_offsets().next().unwrap();
    let mut rounds_at = reads.round_offsets();
    let mut last = first;
    let mut draws = cpu.events()[start..]
        .iter()
        .filter_map(|event| match event {
            TranscriptEvent::Challenges(values) => Some(values[0]),
            _ => None,
        });
    let (mut claim, _coefficient) = (F128::zero(), draws.next());
    let rounds = (0..batch.spartan_outer.tau().len())
        .map(|_| {
            last = rounds_at.next().unwrap();
            let compressed =
                CompressedPoly::new(Stream::new(&proof[last..], last).vector(3).unwrap());
            let polynomial = compressed.decompress(claim);
            let omitted = polynomial
                .coefficients()
                .get(1)
                .copied()
                .unwrap_or_default();
            claim = polynomial.evaluate(draws.next().unwrap());
            let compressed = compressed.coeffs_except_linear_term().to_vec();
            RoundMessage {
                compressed,
                omitted,
            }
        })
        .collect();
    let terminal = reads
        .field_spans()
        .find(|span| span.start > last)
        .unwrap()
        .start;
    let claims = Stream::new(&proof[terminal..], terminal)
        .values::<OUTPUTS>()
        .unwrap();
    let mut out = WireOutput::default();
    let values = layout.values().unwrap();
    let mut sink = Cpu(rounds, claims.into_iter());
    let mut host = cpu.inner_at(start);
    let run = run_host(&layout.schedule, &mut host, &mut values.clone(), &mut sink).unwrap();
    let mut transcript = cpu.inner_at(start);
    let tau = batch.spartan_outer.tau();
    let (device, output) =
        finish_and_replay(layout, &values, &run, tau, &mut transcript, &mut out).unwrap();
    assert_eq!(
        out.into_bytes(),
        proof[first..terminal + 16 * OUTPUTS],
        "batch wire"
    );
    let checked = inspect_checked(&proof, preprocessing.verifier(), &statement).unwrap();
    let mut verifier = RecordedTranscript::scripted_by(cpu.inner_at(base), cpu.script().clone());
    let fresh = &mut VectorProver::for_statement(checked.phase_plan().unwrap());
    let batch = verify::from_log_T(checked.log_T(), &mut verifier, fresh).unwrap();
    let challenges = batch.draw_challenges(&mut verifier).unwrap();
    let records = RecordEntries::default();
    let shape = OuterShape {
        sparse: &[],
        auxiliary: None,
        records: &records,
    };
    let outer = Outer::new(batch, challenges, Vec::new(), shape).unwrap();
    let SpartanOuterOutputClaims { az, bz, cz } = device.values;
    let fields = vec![az, bz, cz];
    let mut evidence = Decoded::hosted("spartan.outer", &mut verifier, &device.rounds, fields);
    let instance = Instance::new(&outer).unwrap();
    let expected = engine::verify(instance, &mut evidence, &mut ClearDomain).unwrap();
    assert_eq!(
        output.points.spartan_outer.az,
        expected.points.spartan_outer.az
    );
    let end = base + verifier.events().len();
    assert_eq!(verifier.events(), &cpu.events()[base..end]);
    let lane = inspect_prover_lane(&cpu.inner_at(end));
    assert_eq!(inspect_prover_lane(&transcript), lane, "end state");
}

/// The CPU backend, recording the committed rows, commit geometry and `log T`.
#[derive(Default)]
struct Probe(
    Cell<Option<(usize, BitsGeometry, TraceOpening)>>,
    Cell<usize>,
);

impl ProvingBackend for Probe {
    type Sink = ClearSends;
    type Oracle<S: BitsCommitmentProver> = S::DispatchState;
    type Resident = ();

    fn from_host_state<S: BitsCommitmentProver>(state: S::DispatchState) -> S::DispatchState {
        state
    }

    fn host_state<S: BitsCommitmentProver>(
        state: S::DispatchState,
    ) -> Result<S::DispatchState, S::DispatchState> {
        Ok(state)
    }

    fn commit_trace<S: BitsCommitmentProver, T: PreparedTranscript>(
        &self,
        commit: TraceCommit<'_, S>,
        rows: TraceRows<'_>,
        transcript: &mut T,
        execution: CommitExecution,
    ) -> Result<(S::Commitment, S::DispatchState), PcsDispatchError> {
        let geometry = (rows.host().len(), commit.geometry, commit.trace_opening);
        self.0.set(Some(geometry));
        CpuBackend.commit_trace(commit, rows, transcript, execution)
    }

    fn outer_stream<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        _: BinaryWitnessView<'_>,
        transcript: &mut T,
        vectors: &mut VectorProver,
        out: &mut WireOutput,
        sends: &mut Self::Sink,
    ) -> Result<Output, BinaryJoltProverError> {
        self.1.set(checked.log_T());
        spartan_outer::prove_stream(checked, kernels, transcript, vectors, out, sends)
    }
}

/// Proves and verifies `statement`, returning the proof's bytes.
fn prove(
    preprocessing: &ProverPreprocessing<WhirBits>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    proving: &impl ProvingBackend<Sink = ClearSends>,
) -> Vec<u8> {
    prove_observed(preprocessing, statement, witness, proving, |_| {})
}

/// [`prove`], calling `observe` with each step's name as the proof reaches it.
fn prove_observed(
    preprocessing: &ProverPreprocessing<WhirBits>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    proving: &impl ProvingBackend<Sink = ClearSends>,
    observe: impl FnMut(&'static str),
) -> Vec<u8> {
    let backend = BinaryJoltBackend::optimized();
    let parameters = ParameterSet::default();
    let proof = prove_admitted_in(
        preprocessing,
        statement,
        witness,
        None,
        &backend,
        proving,
        &parameters,
        SourcePreparation::Cpu,
        observe,
    )
    .unwrap();
    let verifier = preprocessing.verifier();
    if statement.continuation.is_some() {
        verify_proof(VerifyRequest::chunk_bytes(
            verifier,
            statement,
            &proof,
            Chunk::default(),
        ))
        .map(drop)
    } else {
        verify_proof(VerifyRequest::bytes(
            verifier,
            statement,
            &proof,
            ByteAdmission::Execution,
            Single::default(),
        ))
    }
    .unwrap();
    proof
}

/// The committed rows, commit geometry, opening and `log T` of the CPU proof
/// of `statement`.
type Committed = ((usize, BitsGeometry, TraceOpening), usize);

fn committed(
    preprocessing: &ProverPreprocessing<WhirBits>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
) -> Committed {
    let probe = Probe::default();
    let _ = prove(preprocessing, statement, witness, &probe);
    (probe.0.get().unwrap(), probe.1.get())
}

/// The device shape of the proof of `statement`: its rows, folded WHIR commit
/// and outer tables with a patch for every cycle.
fn session_shape(
    preprocessing: &ProverPreprocessing<WhirBits>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
) -> Shape {
    let ((rows, geometry, opening), log_t) = committed(preprocessing, statement, witness);
    let mut shape = Shape::new(log_t as u32, (rows >> log_t) as u32, Vec::new());
    let commit = CheckedCommitShape::trace(geometry, ParameterSet::default(), opening).unwrap();
    shape.commit(&commit).unwrap();
    shape.outer(1 << log_t).unwrap();
    let plan = fits(&shape).unwrap();
    assert!(whir::rows_offset(&plan, rows).is_some(), "rows region");
    assert!(whir::admits(&plan, &commit), "folded WHIR commit");
    shape
}

/// Requires `left` and `right` to plan the same arena bytes and table placements.
fn same_plan(left: &Shape, right: &Shape) {
    let (left, right) = (fits(left).unwrap(), fits(right).unwrap());
    assert_eq!(left.bytes(), right.bytes(), "arena bytes");
    assert_eq!(left.tables.len(), right.tables.len(), "tables");
    assert_eq!(left.tables, right.tables, "placements");
}

fn bare_shape() -> Shape {
    Shape::new(SESSION_LOG_T.into(), 1, Vec::new())
}

fn outer_shape(patches: usize) -> Shape {
    let mut shape = bare_shape();
    shape.outer(patches).unwrap();
    shape
}

// keep: (e) the staged lane-word bytes are the memory of the fields the old host repack uploaded: word `2k` in the low half of field `k`
#[test]
fn staged_word_bytes_are_the_packed_fields() {
    let words: Vec<[u64; 3]> = (0..6_u64)
        .map(|c| [3 * c + 1, c.wrapping_mul(0x9E37_79B9_7F4A_7C15), !c])
        .collect();
    let flat = words.as_flattened();
    let packed: Vec<F128> = flat
        .chunks(2)
        .map(|pair| F128::from_raw(u128::from(pair[1]) << 64 | u128::from(pair[0])))
        .collect();
    assert_eq!(bytes_of(flat), bytes_of(&packed));
}

// keep: (e) a shape declares spartan.outer once; a second declaration is refused and leaves the layout and plan unchanged
#[test]
fn repeated_outer_declaration_is_refused() {
    let mut shape = outer_shape(4);
    let layout = format!("{:?}", shape.outer_layout().unwrap());
    assert!(matches!(shape.outer(8), Err(ScheduleError::OuterDeclared)));
    assert_eq!(format!("{:?}", shape.outer_layout().unwrap()), layout);
    same_plan(&shape, &outer_shape(4));
}

// keep: (e) a declaration that fails after declaring tables withdraws them, so the shape plans as if it never ran and can declare again
#[test]
fn failed_outer_declaration_withdraws_its_tables() {
    // The patch table's fields fit a usize but its bytes overflow, so the
    // declaration fails after the six banks and the inputs before it.
    let patches = usize::MAX / 16 / ROW_PATCH_FIELDS + 1;
    assert!(row_fields(SESSION_LOG_T.into(), patches).is_some());
    let mut shape = bare_shape();
    assert!(matches!(
        shape.outer(patches),
        Err(ScheduleError::Plan(PlanError::Bytes { .. }))
    ));
    assert!(shape.outer_layout().is_none());
    same_plan(&shape, &bare_shape());
    shape.outer(4).unwrap();
    same_plan(&shape, &outer_shape(4));
}

fn configurations() -> [Configuration; 7] {
    let (rv64i, m) = (Configuration::RV64I, Configuration::RV64I.with(Addon::M));
    [
        rv64i,
        m,
        m.with(Addon::Zicclsm),
        rv64i.with(Addon::Xgf128),
        rv64i.with(Addon::Xkeccak),
        m.with(Addon::Xbigint),
        Configuration::from_mask(63).unwrap(),
    ]
}

// keep: (a) every admitted configuration's proof has a session shape that holds its rows, folded commit and outer tables
#[test]
fn every_configuration_has_a_session_shape() {
    for configuration in configurations() {
        let (statement, preprocessing, witness, _) = fixture(configuration, SESSION_LOG_T);
        let _ = session_shape(&preprocessing, &statement, &witness);
    }
}

// keep: (b) equal trace lengths do not admit a different committed program's static opening.
#[test]
fn committed_programs_need_their_own_opening_plans() {
    let (statement_a, preprocessing, witness_a, _) = fixture(Configuration::RV64I, SESSION_LOG_T);
    let (statement_b, prep_b, witness_b, _) = program_words_fixture_with_facts::<WhirBits>(
        Program::ByteCopy,
        SESSION_LOG_T,
        Program::ByteCopy.words(),
        3,
        ProgramMode::Committed,
        Configuration::RV64I,
    );
    let shape = session_shape(&preprocessing, &statement_a, &witness_a);
    let plan = fits(&shape).unwrap();
    let ((rows, geometry, opening), _) = committed(&prep_b, &statement_b, &witness_b);
    let commit = CheckedCommitShape::trace(geometry, ParameterSet::default(), opening).unwrap();
    assert!(whir::rows_offset(&plan, rows).is_some());
    assert!(!whir::admits(&plan, &commit));
    let shape_b = session_shape(&prep_b, &statement_b, &witness_b);
    assert!(whir::admits(&fits(&shape_b).unwrap(), &commit));
}

// keep: (d) the resident outer patch kernel produces exact flags, patches, and error receipts.
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite: requires CUDA device 0"]
fn resident_outer_patches_match_host() {
    check_resident_patches::<{ 1 << 15 }>();
    check_resident_patches::<{ 1 << 18 }>();
}

#[cfg(feature = "cuda")]
#[expect(unsafe_code, reason = "the test leases every launch argument")]
fn check_resident_patches<const CYCLES: usize>() {
    use crate::device::{Device, DeviceTelemetry};
    use binary_jolt_arith::{BaseWords, LaneWitness, Variant};
    use binary_jolt_kernels::outer::lane_rows::{irregular_rows, IRREGULAR};

    let configuration = Configuration::RV64I;
    let layout =
        Layout::new_with_configuration(4, configuration.min_log_ram(), 0, configuration).unwrap();
    let bytecode =
        [Variant::ADD, Variant::SLTU, Variant::SD, Variant::BEQ].map(|variant| BytecodeRow {
            variant: Some(variant),
            ..BytecodeRow::default()
        });
    let descriptor = Descriptor::new(&layout, &bytecode).unwrap();
    let mut bits = vec![[0; 4]; CYCLES];
    let mut values = vec![0; CYCLES];
    let mut indices = vec![0_u32; CYCLES];
    let mut expected = Vec::new();
    const LANE_ZERO: u8 = 8;
    let mut expected_flags = vec![LANE_ZERO; CYCLES];
    let mut exceptions = vec![0, 31, 32, 33, 127, 128, 16_383, 16_384];
    if CYCLES > 65_536 {
        exceptions.extend([65_535, 65_536, 131_071, 131_072, 196_608]);
    }
    exceptions.push(CYCLES - 1);
    for (i, &cycle) in exceptions.iter().enumerate() {
        let index = i % bytecode.len();
        indices[cycle] = index as u32;
        let code = &bytecode[index];
        let value = 0xbadc_0ffe_0000_0001 | ((i as u64) << 1);
        values[cycle] = value;
        bits[cycle][0] = value;
        let base = BaseWords {
            rs1_value: value,
            rs2_value: value,
            rd_write_value: if code.variant.unwrap().is_store() {
                value
            } else {
                0
            },
            rd_pre_value: value,
            ram_read_value: value,
            next_pc: value,
            ..BaseWords::default()
        };
        let lane = LaneWitness::compute(&layout, code, &base, &bits[cycle]).lane_values();
        assert!(!lane.holds());
        expected_flags[cycle] = IRREGULAR;
        expected.push(F128::from_raw(cycle as u128));
        expected.extend(irregular_rows(cycle, &lane).1.into_iter().flatten());
    }
    let mut shape = Shape::new(CYCLES.ilog2(), 1, Vec::new());
    let lengths = [
        2 * CYCLES,
        CYCLES / 4,
        CYCLES / 2,
        descriptor.words().len().div_ceil(2),
        3 * CYCLES / 2,
        CYCLES / 16,
        expected.len(),
        1,
    ];
    let tables = lengths.map(|n| (shape.table::<F128>(n, OUTER..=OUTER).unwrap(), n));
    let ctx = Device::new(0, &shape).unwrap().begin().unwrap();
    let tables = tables.map(|(id, n)| ctx.reserve(id, n).unwrap());
    let [rows, index, trace, input, words, flags, patches, status] = &tables;
    ctx.stage_table(rows, &bits).unwrap();
    ctx.stage_table(index, &indices).unwrap();
    ctx.stage_table(trace, &values).unwrap();
    ctx.stage_table(input, descriptor.words()).unwrap();
    let buffers = Buffers {
        rows: rows.device().addr() as u64,
        trace: [trace.device().addr() as u64; 8],
        index: index.device().addr() as u64,
        descriptor: input.device().addr() as u64,
        words: words.device().addr() as u64,
        flags: flags.device().addr() as u64,
        status: status.device().addr() as u64,
        patches: patches.device().addr() as u64,
    };
    let run = |capacity| {
        let args = descriptor.args(buffers, CYCLES, capacity);
        let before = DeviceTelemetry::local();
        ctx.launch("bj_outer_resident", tables.iter(), |stream| {
            // SAFETY: all tables are live and sized for CYCLES and the full patch capacity.
            unsafe { resident::launch(&args, stream) }
        })
        .unwrap();
        let receipt = status.to_host().unwrap();
        let traffic = DeviceTelemetry::local().since(before);
        assert_eq!((traffic.h2d_bytes, traffic.d2h_bytes), (0, 16));
        resident::count(&receipt)
    };
    assert_eq!(run(exceptions.len()), Some(exceptions.len()));
    assert_eq!(bytes_of(&flags.to_host().unwrap()), expected_flags);
    assert_eq!(patches.to_host().unwrap(), expected);
    if CYCLES > 65_536 {
        ctx.write_host(words, &vec![F128::zero(); CYCLES]).unwrap();
        let second_tile = CYCLES + 512 / 2;
        let scratch = words.read_prefix(second_tile + 1).unwrap();
        let offsets = scratch[second_tile].to_raw();
        assert_eq!(
            offsets as u32, 0,
            "offsets must restart at the tile boundary"
        );
        assert_eq!((offsets >> u64::BITS) as u32, 1);
    }
    assert_eq!(run(exceptions.len() - 1), Some(exceptions.len()));
    assert_eq!(run(0), Some(exceptions.len()));
    assert_eq!(bytes_of(&flags.to_host().unwrap()), expected_flags);
    let mut malformed = descriptor.words().to_vec();
    malformed[0] = u64::MAX;
    ctx.stage_table(input, &malformed).unwrap();
    assert_eq!(run(exceptions.len()), None);
    assert_eq!(run(0), None);
    ctx.stage_table(input, descriptor.words()).unwrap();
    indices[32] = bytecode.len() as u32;
    ctx.stage_table(index, &indices).unwrap();
    assert_eq!(run(exceptions.len()), None);
    assert_eq!(run(0), None);

    indices.fill(0);
    bits.fill([0; 4]);
    values.fill(0);
    ctx.stage_table(index, &indices).unwrap();
    ctx.stage_table(rows, &bits).unwrap();
    ctx.stage_table(trace, &values).unwrap();
    assert_eq!(run(0), Some(0));
    expected_flags.fill(LANE_ZERO);
    assert_eq!(bytes_of(&flags.to_host().unwrap()), expected_flags);
}
