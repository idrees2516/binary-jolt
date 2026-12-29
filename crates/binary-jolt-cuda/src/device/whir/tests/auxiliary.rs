#[cfg(feature = "cuda")]
use binary_jolt_verifier::bitz::{
    auxiliary::AuxSource,
    plan::{AuxRoot, BitzVersion, Levels},
};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::commitment::BitsWire;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::hash_suite::SUB_PROTOCOL_SUITE;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::whir::{error::WhirError, merkle::Leaves};

use super::*;
use crate::device::whir::levels::KeptLevels;
#[cfg(feature = "cuda")]
use crate::device::whir::{AuxiliaryRows, AuxiliaryWhir, PopulatedAuxiliaryRows};
#[cfg(feature = "cuda")]
use crate::device::ProofContext;
use crate::device::DEVICE_BYTES;

// keep: (b) the canonical committed T26 BitZ opening keeps every WHIR level in the planned arena
#[test]
fn bitz_t26_auxiliary_whir_budget_keeps_later_levels() {
    use binary_jolt_arith::{integer::MOpcode, Addon, Configuration, Layout};
    use binary_jolt_verifier::bitz::prepared::PreparedInteger;
    use binary_jolt_verifier::{key::FamilyEntry, statement::FamilyDescriptor};

    let configuration = Configuration::RV64I.with(Addon::M);
    let layout = Layout::new_with_configuration(16, 25, 0, configuration).unwrap();
    let entries = FamilyEntry::of(configuration);
    let counts = MOpcode::ALL.map(|opcode| match opcode {
        MOpcode::MUL | MOpcode::MULH | MOpcode::DIV | MOpcode::REM => 1 << 18,
        _ => 0,
    });
    let families = FamilyDescriptor::new(&layout, 26, &entries, &vec![0; entries.len()])
        .unwrap()
        .with_integer_counts(&counts)
        .unwrap();
    let prepared = PreparedInteger::new(&families).unwrap();
    let source = prepared.auxiliary().unwrap();
    let commit = crate::device::whir::auxiliary_shape(source).unwrap();
    let schedule = commit.plan().schedule();
    let level = &schedule.levels()[1];
    let codeword_bytes = 16_u64 << (level.k + level.d);
    assert_eq!(codeword_bytes, 16 << 20);

    let mut shape = Shape::new(26, 1, vec![20]);
    let slot = shape.declare_auxiliary_whir(source).unwrap();
    let plan = fits(&shape).unwrap();
    assert!(plan.bytes() <= DEVICE_BYTES);
    let rows = &plan.tables[slot.row_slot().index];
    assert_eq!(rows.len, 1 << source.geometry().log_rows);
    let arena = WhirArena::with_rows(
        &plan,
        &commit,
        Some(Span {
            offset: rows.offset,
            bytes: 32 << source.geometry().log_rows,
        }),
    )
    .unwrap();
    let bank_bytes = arena.banks.fold.bytes;
    assert_eq!(bank_bytes, 24 * (1 << 20) + (1 << 17));
    assert!(bank_bytes >= codeword_bytes);
    assert!(KeptLevels::plan(&arena, schedule).is_some(), "{schedule:?}");
}

#[cfg(feature = "cuda")]
const AUX_CASES: [(u8, u8, bool); 4] =
    [(10, 8, true), (10, 1, false), (11, 5, true), (11, 1, false)];

#[cfg(feature = "cuda")]
struct Pair {
    shape: Shape,
    trace: CheckedCommitShape,
    source: AuxSource,
    auxiliary: AuxiliaryWhir,
}

#[cfg(feature = "cuda")]
impl Pair {
    fn new(log_bits: u8, rate: u8) -> Self {
        let trace = commit_shape(12, SUB_PROTOCOL_SUITE);
        let levels = Levels::checked(log_bits, &[8, 8], &BitzVersion::DEFAULT).unwrap();
        let root = AuxRoot::at_rate(&levels, rate).unwrap().unwrap();
        let source = AuxSource::new(&levels, Some(&root)).unwrap().unwrap();
        let mut shape = Shape::new(12, 1, Vec::new());
        shape.commit(&trace).unwrap();
        let auxiliary = shape.declare_auxiliary_whir(&source).unwrap();
        Self {
            shape,
            trace,
            source,
            auxiliary,
        }
    }

    fn populate_auxiliary(
        ctx: &ProofContext,
        rows: AuxiliaryRows,
        data: &[[u64; 4]],
    ) -> PopulatedAuxiliaryRows {
        assert_eq!(data.len(), rows.table().len());
        ctx.write_host(rows.table(), data).unwrap();
        // SAFETY: `write_host` initialized every word of `rows.table()` on `ctx`'s stream.
        unsafe { rows.assume_populated() }
    }

    fn folded() -> Self {
        let pair = Self::new(20, 3);
        let shape = crate::device::whir::auxiliary_shape(&pair.source).unwrap();
        assert_eq!(shape.plan().lanes(), LANES);
        pair
    }

    fn parity(
        &self,
        ctx: &ProofContext,
        aux_first: bool,
        after_trace_commit: impl FnOnce(),
        after_aux_open: impl FnOnce(),
    ) {
        use binary_jolt_transcript::schedule::Output as WireOutput;
        use binary_jolt_transcript::ScriptedLaneInspection;

        let plan = &ctx.device().plan;
        let trace_log_rows = self.trace.plan().geometry().log_rows;
        let trace_rows = rows(trace_log_rows);
        let trace_point = vec![F128::from_raw(13); trace_log_rows];
        let trace_opening = BitsOpening {
            geometry: self.trace.plan().geometry(),
            row_point: &trace_point,
            column_point: &[F128::from_raw(11); 8],
            columns: &columns(&trace_rows, &trace_point),
        };
        let aux_log_rows = self.source.geometry().log_rows;
        let aux_rows = if aux_log_rows == 1 {
            Arc::from([[3, 5, 7, 11], [13, 17, 19, 23]])
        } else {
            rows(aux_log_rows)
        };
        let aux_point = vec![F128::from_raw(17); aux_log_rows];
        let aux_opening = BitsOpening {
            geometry: self.source.geometry(),
            row_point: &aux_point,
            column_point: trace_opening.column_point,
            columns: &columns(&aux_rows, &aux_point),
        };
        let aux_shape = crate::device::whir::auxiliary_shape(&self.source).unwrap();
        let mut cpu = recorded_fixture(b"concurrent-whir");
        let (expected_trace, cpu_trace) =
            commit_with_plan(self.trace.plan().clone(), &trace_rows, &mut cpu).unwrap();
        let (expected_aux, cpu_aux) =
            commit_with_plan(aux_shape.plan().clone(), &aux_rows, &mut cpu).unwrap();

        let mut gpu = recorded_fixture(b"concurrent-whir");
        let gpu_t = gpu.integer_prover_transcript();
        let arena = WhirArena::new(plan, &self.trace).unwrap();
        let staged = stage_rows(
            ctx,
            arena.rows.offset,
            trace_rows.len(),
            trace_rows.as_flattened(),
        )
        .unwrap();
        let (trace_commitment, gpu_trace) =
            commit_claimed_with(ctx, staged, self.trace.clone(), gpu_t, None).unwrap();
        after_trace_commit();
        let staging = self.auxiliary.reserve(ctx).unwrap();
        let (aux_commitment, gpu_aux) = Self::populate_auxiliary(ctx, staging, &aux_rows)
            .commit(gpu_t)
            .unwrap();
        let commit_bytes = |commitment: &WhirCommitment| {
            let mut bytes = Vec::new();
            commitment.write(&mut bytes);
            bytes
        };
        assert_eq!(
            [&trace_commitment, &aux_commitment].map(commit_bytes),
            [&expected_trace, &expected_aux].map(commit_bytes)
        );
        assert!(gpu_aux.rows().is_read_only());
        assert!(matches!(
            self.auxiliary.reserve(ctx),
            Err(FoldedWhirError::Gpu(GpuError::Op(OpError::Taken { .. })))
        ));

        let (mut trace_wire, mut expected_trace_wire) =
            (WireOutput::default(), WireOutput::default());
        let (aux, expected_aux) = if aux_first {
            let aux = gpu_aux.open(&aux_opening, gpu_t).unwrap();
            after_aux_open();
            gpu_trace
                .open_stream(&trace_opening, gpu_t, &mut trace_wire)
                .unwrap();
            let expected_aux = open(cpu_aux, &aux_opening, &mut cpu).unwrap();
            open_stream(
                cpu_trace,
                &trace_opening,
                &mut cpu,
                &mut expected_trace_wire,
            )
            .unwrap();
            (aux, expected_aux)
        } else {
            gpu_trace
                .open_stream(&trace_opening, gpu_t, &mut trace_wire)
                .unwrap();
            let aux = gpu_aux.open(&aux_opening, gpu_t).unwrap();
            open_stream(
                cpu_trace,
                &trace_opening,
                &mut cpu,
                &mut expected_trace_wire,
            )
            .unwrap();
            let expected_aux = open(cpu_aux, &aux_opening, &mut cpu).unwrap();
            (aux, expected_aux)
        };
        let trace_bytes = trace_wire.into_bytes();
        assert_eq!(trace_bytes, expected_trace_wire.into_bytes());
        let encode = |proof: &WhirOpeningProof, schedule: &Schedule| {
            let mut bytes = Vec::new();
            proof.write_for_schedule(&mut bytes, schedule).unwrap();
            bytes
        };
        let aux_schedule = aux_shape.plan().schedule();
        assert_eq!(
            encode(&aux, aux_schedule),
            encode(&expected_aux, aux_schedule)
        );
        assert_eq!(gpu.state(), cpu.state());
        assert!(self.auxiliary.reserve(ctx).is_ok());
        self.check_auxiliary(
            (&trace_commitment, &trace_opening, &trace_bytes),
            (&aux_commitment, &aux_opening, &aux),
            aux_first,
        );
    }

    fn check_auxiliary(
        &self,
        (trace_commitment, trace_opening, trace): (&WhirCommitment, &BitsOpening<'_>, &[u8]),
        (aux_commitment, aux_opening, aux): (&WhirCommitment, &BitsOpening<'_>, &WhirOpeningProof),
        aux_first: bool,
    ) {
        use binary_jolt_verifier::proof::stream::Stream;
        use binary_jolt_verifier::whir::merkle::MerkleScratch;

        let verify = |proof| {
            let mut transcript = recorded_fixture(b"concurrent-whir");
            let trace_state = WhirBits::verify_commit(
                &(),
                SUB_PROTOCOL_SUITE,
                trace_opening.geometry,
                TraceOpening::Public,
                trace_commitment,
                &mut transcript,
            )
            .unwrap();
            let aux_state = WhirBits::verify_commit(
                &(),
                SUB_PROTOCOL_SUITE,
                self.source.geometry(),
                AuxSource::OPENING,
                aux_commitment,
                &mut transcript,
            )
            .unwrap();
            if !aux_first {
                let mut stream = Stream::new(trace, 0);
                WhirBits::verify_opening_stream(
                    trace_state,
                    trace_opening,
                    &mut stream,
                    &mut transcript,
                    &mut MerkleScratch::default(),
                )
                .unwrap();
                stream.finish().unwrap();
            }
            WhirBits::verify_opening(&(), aux_state, aux_opening, proof, &mut transcript)
        };
        verify(aux).unwrap();
        let mut tampered = aux.clone();
        let leaves = &mut tampered.levels[0].leaves;
        let mut lanes = leaves.lanes().to_vec();
        lanes[0] ^= 1;
        *leaves = Leaves::new(lanes, leaves.width()).unwrap();
        assert_eq!(
            verify(&tampered),
            Err(WhirError::MerkleAuthentication { level: 0 })
        );
    }
}

// keep: (d) both co-resident device oracles match CPU proof bytes and transcript effects in either opening order
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn device_concurrent_auxiliary_and_trace_match_cpu() {
    use crate::device::{Device, DeviceTelemetry};

    for (log_bits, rate, aux_first) in AUX_CASES {
        let pair = Pair::new(log_bits, rate);
        let device = Device::new(0, &pair.shape).unwrap();
        let ctx = device.begin().unwrap();
        pair.parity(&ctx, aux_first, || {}, || {});
    }
    // A one-lane bridge has no level batch before the closing window.
    let pair = Pair::new(9, 3);
    let device = Device::new(0, &pair.shape).unwrap();
    let ctx = device.begin().unwrap();
    let rows: Arc<[[u64; 4]]> = Arc::from([[3, 5, 7, 11], [13, 17, 19, 23]]);
    let point = [F128::from_raw(17)];
    let opening = BitsOpening {
        geometry: pair.source.geometry(),
        row_point: &point,
        column_point: &[F128::from_raw(11); 8],
        columns: &columns(&rows, &point),
    };
    let shape = crate::device::whir::auxiliary_shape(&pair.source).unwrap();
    let mut cpu = recorded_fixture(b"single-lane");
    let mut gpu = recorded_fixture(b"single-lane");
    let (_, state) = commit_with_plan(shape.plan().clone(), &rows, &mut cpu).unwrap();
    let expected = open(state, &opening, &mut cpu).unwrap();
    let staging = pair.auxiliary.reserve(&ctx).unwrap();
    let (_, oracle) = Pair::populate_auxiliary(&ctx, staging, &rows)
        .commit(&mut gpu)
        .unwrap();
    let before = DeviceTelemetry::now();
    let proof = oracle
        .open(&opening, gpu.integer_prover_transcript())
        .unwrap();
    let work = DeviceTelemetry::now().since(before);
    assert_eq!(proof, expected);
    assert_eq!(work.whir_level_zero_rounds, 0);
    assert_eq!(work.whir_scalar_windows, 1);
    assert_eq!(work.whir_query_waits, 1);
}

// keep: (d) 32-symbol auxiliary WHIR opens retained device leaves and rejects tampering
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn device_concurrent_folded_auxiliary_and_trace_match_cpu() {
    use crate::device::Device;

    let pair = Pair::folded();
    let device = Device::new(0, &pair.shape).unwrap();
    let ctx = device.begin().unwrap();
    pair.parity(&ctx, true, || {}, || {});
}
