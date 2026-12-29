#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use std::sync::Arc;

use binary_jolt_arith::{Configuration, CycleFacts, Layout};
use binary_jolt_kernels::source::layout::TraceLayout;
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_prover::key::StaticBytecode;
use binary_jolt_prover::plane::{BinaryJoltWitness, WitnessTraceRef};
use binary_jolt_prover::state::BinaryProofState;
use binary_jolt_prover::test_programs::{program_words_fixture_with_facts, Program};
use binary_jolt_transcript::schedule::{extract, Channel, ClaimChannels};
use binary_jolt_transcript::LaneKeccak;
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::public::routes::RouteTensors;
use binary_jolt_verifier::stages::router::slots::{
    RouterShortLaneInputClaims, RouterSlotsBatchInputClaims, RouterSlotsBatchSumchecks,
};
use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
use binary_jolt_verifier::whir::WhirBits;
use jolt_sumcheck::ClearSumcheckRecorder;
use jolt_transcript::{protocol_tag, ProverState, TAG_BYTES};

#[cfg(feature = "cuda")]
use self::device::DeviceCase;
use super::*;
use crate::device::{fits, DEVICE_BYTES};

const TAG: [u8; TAG_BYTES] = protocol_tag(b"router slots device");
const LOG_T: u8 = 10;

fn tape() -> ProverState<LaneKeccak> {
    ProverState::new_with_seed(&TAG.into(), &7u64, [0; 32])
}

fn field(seed: u64) -> F128 {
    let mix = |x: u64| x.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29) ^ x;
    F128::from_raw(u128::from(mix(seed)) << 64 | u128::from(mix(!seed)))
}

/// A fixture trace (with one PAD row under AP), its CPU folds and schedule,
/// and the expanded words, bytecode index and committed rows.
struct Case {
    shapes: Arc<[RouterShape]>,
    schedule: Schedule,
    program: FoldProgram,
    #[cfg(feature = "cuda")]
    device: DeviceCase,
}

fn case(configuration: Configuration) -> Case {
    case_for(configuration, Program::ByteCopy)
}

fn case_for(configuration: Configuration, program: Program) -> Case {
    let mode = ProgramMode::Committed;
    let (_, _, mut witness, mut facts) = program_words_fixture_with_facts::<WhirBits>(
        program,
        LOG_T,
        program.words(),
        3,
        mode,
        configuration,
    );
    if configuration.ap() {
        let bytecode = (**witness.bytecode()).clone().with_continuations().unwrap();
        let pad_pc = bytecode.pad_pc().unwrap();
        let [.., penultimate, last] = facts.as_mut_slice() else {
            unreachable!("the fixture has at least two cycles");
        };
        penultimate.next_pc = pad_pc;
        *last = CycleFacts {
            bytecode_index: bytecode.pad_index().unwrap() as u32,
            next_pc: pad_pc,
            ..CycleFacts::default()
        };
        let layout = Layout::new_with_configuration(
            bytecode.log_K(),
            witness.layout().log_K_ram(),
            witness.layout().lowest_address(),
            configuration,
        )
        .unwrap();
        witness = BinaryJoltWitness::from_facts(
            layout,
            StaticBytecode::new(Arc::new(bytecode)).unwrap(),
            &facts,
            witness.initial_ram().to_vec(),
        )
        .unwrap();
    }
    let WitnessTraceRef::Narrow(trace) = witness.trace() else {
        unreachable!("every fixture layout fits 64-bit digits")
    };
    let state = BinaryProofState::for_witness(trace).unwrap();
    let shapes = state.router_shapes();
    let layout = witness.layout();
    let bytecode = witness.bytecode().rows();
    let r_1: Vec<F128> = (0..u64::from(LOG_T)).map(|k| field(k + 10)).collect();
    let routes = Arc::new(RouteTensors::lane(layout, false).unwrap());
    let batch =
        RouterSlotsBatchSumchecks::new((0..6).map(field).collect(), r_1.clone(), routes, layout)
            .unwrap();
    #[cfg(feature = "cuda")]
    let device = {
        use super::program::MAX_TRACE_WORDS;
        use binary_jolt_verifier::ids::Router;

        let mut state = state;
        let cycles = witness.cycle_count();
        let mut words: Vec<_> = (0..MAX_TRACE_WORDS)
            .map(|_| Vec::with_capacity(cycles))
            .collect();
        let mut index = Vec::with_capacity(cycles);
        {
            let reader = state.cycle_reader(trace.plane_view()).unwrap();
            for cycle in 0..cycles {
                let parts = reader.parts(cycle).unwrap();
                let base = parts.base;
                let row = [
                    base.rs1_value,
                    base.rs2_value,
                    base.rd_pre_value,
                    base.ram_read_value,
                    base.next_pc,
                    parts.sources.inc,
                    base.prev_address,
                    base.prev_ft2,
                ];
                for (column, word) in words.iter_mut().zip(row) {
                    column.push(word);
                }
                let fetched = bytecode.iter().position(|row| ptr::eq(row, parts.fetched));
                index.push(fetched.unwrap() as u32);
            }
        }
        let lane = &batch.router_short;
        let weights = lane
            .weights(field(20), field(21))
            .unwrap()
            .columns()
            .unwrap();
        state.share_fold(trace.plane_view(), &r_1).unwrap();
        let folds = state.take_fold(&r_1).unwrap().folds;
        if configuration.ap() {
            // ByteCopy executes no conditional branches. The last cycle's PAD
            // row contributes eq(r_1, cycles - 1) at each set bit of its two PCs.
            let row = &bytecode[*index.last().unwrap() as usize];
            let weight: F128 = r_1.iter().copied().product();
            let branch = &folds[Router::Branch.index()];
            assert_ne!(weight, F128::default());
            assert!(row.exit);
            assert_eq!(
                branch
                    .iter()
                    .filter(|&&value| value != F128::default())
                    .count(),
                (row.fall_through_pc.count_ones() + row.pc_plus_imm.count_ones()) as usize
            );
            assert!(branch
                .iter()
                .all(|&value| value == F128::default() || value == weight));
        }
        DeviceCase {
            folds,
            weights,
            r_1,
            layout: layout.clone(),
            bytecode: bytecode.to_vec(),
            words,
            index,
            rows: witness.bits().as_flattened().to_vec(),
        }
    };
    let columns = TraceLayout::new(layout);
    let program = FoldProgram::new(&shapes, &columns, &**trace.view(), bytecode).unwrap();
    let challenges = batch.draw_challenges(&mut tape()).unwrap();
    let inputs = RouterSlotsBatchInputClaims {
        router_short: RouterShortLaneInputClaims {
            az: F128::default(),
            bz: F128::default(),
            cz: F128::default(),
        },
    };
    let channels = ClaimChannels {
        inputs: Channel::Private,
        outputs: Channel::Public,
    };
    let degrees = batch.degree_schedule().unwrap();
    let recorder = ClearSumcheckRecorder::<F128>::new();
    let outputs = [F128::default(); SHAPES];
    let schedule = extract(recorder, channels, &degrees, &outputs, |rec, tape| {
        batch
            .begin_batch(&inputs, &challenges, rec, tape)
            .map(|(head, _)| head)
    })
    .unwrap();
    Case {
        shapes,
        schedule,
        program,
        #[cfg(feature = "cuda")]
        device,
    }
}

// keep: (a) at log T 26 the engine's declared tables fit the device beside the committed plan and stay below the 21 B per cycle router.slots estimate
#[test]
fn declared_tables_fit_at_log_t_26() {
    let case = case(Configuration::RV64I);
    let plan = RouterSlotsPlan::new(&case.schedule, &case.shapes).unwrap();
    let log_t = 26;
    let commit = CheckedCommitShape::trace(
        BitsGeometry { log_rows: log_t },
        ParameterSet::trace(1).unwrap(),
        TraceOpening::Public,
    )
    .unwrap();
    let mut shape = Shape::new(log_t as u32, 1, Vec::new());
    shape.commit(&commit).unwrap();
    shape.outer(1 << (log_t - 12)).unwrap();
    // A program of a million bytecode rows.
    let program = case.program.fields_len() + (3 << 20);
    let layout = RouterSlotsLayout::declare(&mut shape, &plan, log_t, program).unwrap();
    assert!(fits(&shape).unwrap().bytes() <= DEVICE_BYTES);
    assert!(layout.bytes() < 21 << log_t, "{}", layout.bytes());
}

#[cfg(feature = "cuda")]
mod device {
    use binary_jolt_arith::bytecode::BytecodeRow;
    use binary_jolt_kernels::round::eq::eq_table;
    use binary_jolt_kernels::router::short::RouterShortCore;
    use binary_jolt_transcript::schedule::{
        replay, run_host, OpSink, ProducerInputs, RoundMessage, Run, ValueRange, Values,
    };
    use binary_jolt_verifier::ids::Router;
    use binary_jolt_verifier::public::routes::VARIANT_COUNT_SOURCES;
    use jolt_poly::UnivariatePoly;
    use jolt_sumcheck::ProveRounds;

    use super::super::program::{Addresses, MAX_TRACE_WORDS, ROW_DIGITS};
    use super::*;
    use crate::device::expand::{ExpandCapacity, ExpandSource};
    use crate::device::schedule::TailMode;
    use crate::device::Device;
    use crate::CudaBackend;

    pub(super) struct DeviceCase {
        pub(super) folds: Vec<Vec<F128>>,
        pub(super) weights: Vec<F128>,
        pub(super) r_1: Vec<F128>,
        pub(super) layout: Layout,
        pub(super) bytecode: Vec<BytecodeRow>,
        pub(super) words: Vec<Vec<u64>>,
        pub(super) index: Vec<u32>,
        pub(super) rows: Vec<u64>,
    }

    /// The CPU prover's batch: `RouterShortCore` weighted by its batch coefficient.
    struct Host {
        core: RouterShortCore,
        coefficient_slot: u32,
        claim: F128,
        last: Option<UnivariatePoly<F128>>,
        outputs: Vec<F128>,
    }

    impl OpSink for Host {
        fn round_message(
            &mut self,
            round: u32,
            inputs: ProducerInputs<'_>,
        ) -> Result<RoundMessage, Failure> {
            let squeezed = inputs.recorded.squeezed;
            let bind = (round > 0).then(|| *squeezed.last().unwrap());
            if let (Some(r), Some(poly)) = (bind, &self.last) {
                self.claim = poly.evaluate(r);
            }
            let poly = (self.core)
                .prove_round(bind, round as usize, self.claim)
                .map_err(|_| Failure::Sink)?;
            let coefficient = inputs.values.read_field(self.coefficient_slot)?;
            let [c0, c1, c2] = [0, 1, 2].map(|k| coefficient * poly.coefficients()[k]);
            self.last = Some(poly);
            Ok(RoundMessage {
                compressed: vec![c0, c2],
                omitted: c1,
            })
        }

        fn computed_field(&mut self, _: u32, inputs: ProducerInputs<'_>) -> Result<F128, Failure> {
            if inputs.recorded.computed.is_empty() {
                let r = *inputs.recorded.squeezed.last().unwrap();
                self.core.finish_rounds(r).map_err(|_| Failure::Sink)?;
                let values = self.core.final_values().map_err(|_| Failure::Sink)?;
                self.outputs = values.iter().rev().map(|&(fold, _)| fold).collect();
            }
            self.outputs.pop().ok_or(Failure::Sink)
        }
    }

    /// The host run of `case`, its trusted values and its finished model.
    fn host_run(case: &Case) -> (Run, Values, Host) {
        let core = RouterShortCore::with_output_weights(
            &case.shapes,
            &case.device.weights,
            case.device.folds.clone(),
        )
        .unwrap();
        let claim = core.input_claim();
        let mut fields = vec![None; case.schedule.slot_counts().0 as usize];
        fields[case.schedule.batch_claim().unwrap().inputs.start as usize] = Some(claim);
        let values = Values::new(fields, Vec::new());
        let mut host = Host {
            core,
            coefficient_slot: case.schedule.batch_claim().unwrap().coefficients.start,
            claim,
            last: None,
            outputs: Vec::new(),
        };
        let run = run_host(&case.schedule, &mut tape(), &mut values.clone(), &mut host).unwrap();
        (run, values, host)
    }

    fn job_shape(case: &Case) -> (Shape, RouterSlotsJob) {
        let cycles = case.device.index.len();
        let sheets = case.device.rows.len() / 4 / cycles;
        let mut shape = Shape::new(u32::from(LOG_T), sheets as u32, Vec::new());
        let job = RouterSlotsJob::declare(
            &mut shape,
            case.schedule.clone(),
            &case.shapes,
            case.program.clone(),
        )
        .unwrap();
        (shape, job)
    }

    fn resident_shape(case: &Case) -> (Shape, RouterSlotsJob, Vec<TableId<u64>>, TableId<u32>) {
        let (mut shape, job) = job_shape(case);
        let cycles = case.device.index.len();
        let words = (0..MAX_TRACE_WORDS)
            .map(|_| {
                shape
                    .table::<u64>(cycles, ROUTER_SLOTS..=ROUTER_SLOTS)
                    .unwrap()
            })
            .collect();
        let index = shape
            .table::<u32>(cycles, ROUTER_SLOTS..=ROUTER_SLOTS)
            .unwrap();
        (shape, job, words, index)
    }

    const FOLD_THREADS: usize = 256;

    fn run_job_modes(
        case: &Case,
        configuration: Configuration,
        values: &Values,
    ) -> [(TailMode, Run); 2] {
        let (mut shape, job) = job_shape(case);
        let cycles = case.device.index.len();
        shape
            .expand(ExpandCapacity {
                zicclsm: configuration.zicclsm(),
                bytecode_rows: case.device.bytecode.len(),
                tape: cycles,
                patches: cycles * MAX_TRACE_WORDS,
            })
            .unwrap();
        let backend = CudaBackend::new(0, &shape).unwrap();
        let session = backend.session(&shape).unwrap();
        let ctx = session.context();
        let (rows, remainder) = case.device.rows.as_chunks::<4>();
        let empty: &[u64] = &[];
        assert_eq!(remainder, empty);
        let offset = whir::rows_offset(&ctx.device().plan, rows.len()).unwrap();
        let claimed = whir::stage_rows(ctx, offset, rows.len(), &case.device.rows).unwrap();
        let claim = claimed.share();
        drop(claimed);
        let words = &case.device.words;
        let source = ExpandSource {
            layout: &case.device.layout,
            bytecode: &case.device.bytecode,
            rows,
            claim,
            cycles,
            ram_trace: None,
            truth: &|cycle: usize| Some(std::array::from_fn(|word| words[word][cycle])),
            suffix: None,
        };
        session.publish_expansion(source).unwrap();
        let start = EndState::capture(&tape()).unwrap();
        [TailMode::Auto, TailMode::PerRound].map(|mode| {
            let run = job
                .run(
                    &session,
                    &case.device.r_1,
                    &case.device.weights,
                    &start,
                    values,
                    mode,
                )
                .unwrap();
            (mode, run)
        })
    }

    // Expansion only publishes power-of-two suffix starts. Supply the checked
    // fold builder directly so the first cycle past the block is testable too.
    fn check_suffix_fold(start: usize, groups: usize, warp: bool) {
        let case = case_for(Configuration::RV64I, Program::Separating);
        assert!(case.device.index[start..]
            .iter()
            .all(|&i| i == case.device.index[start]));
        for word in &case.device.words {
            assert!(word[start..].iter().all(|&w| w == word[start]));
        }
        let (mut shape, job, word_ids, index_id) = resident_shape(&case);
        let rows_id = shape
            .table::<u64>(case.device.rows.len(), ROUTER_SLOTS..=ROUTER_SLOTS)
            .unwrap();
        let device = Device::new(0, &shape).unwrap();
        let ctx = device.begin().unwrap();
        let words: Vec<_> = word_ids
            .into_iter()
            .zip(&case.device.words)
            .map(|(id, values)| DeviceTable::from_host(&ctx, id, values).unwrap())
            .collect();
        let index = DeviceTable::from_host(&ctx, index_id, &case.device.index).unwrap();
        let rows = DeviceTable::from_host(&ctx, rows_id, &case.device.rows).unwrap();
        let [fold_id, _, _, _, scratch_id, eq_id, program_id] = job.layout().tables;
        let eq =
            DeviceTable::from_host(&ctx, eq_id, &FoldProgram::equality(&case.device.r_1)).unwrap();
        let program =
            DeviceTable::from_host(&ctx, program_id, case.program.packed_fields()).unwrap();
        let fold = ctx.reserve(fold_id, case.program.fold_fields()).unwrap();
        let scratch = ctx.reserve(scratch_id, SCRATCH_FIELDS).unwrap();
        let cycles = case.device.index.len();
        let len =
            FoldProgram::partial_fields(cycles, fold.len(), case.program.bytecode_rows()).unwrap();
        let partials = ctx.reserve(job.layout().partials, len).unwrap();
        let mut inputs: Vec<_> = words.iter().map(DeviceTable::ordered_fields).collect();
        inputs.extend([index.ordered_fields(), rows.ordered_fields()]);
        let mut args = case
            .program
            .args(Addresses {
                words: std::array::from_fn(|i| words[i].device()),
                index: index.device(),
                rows: rows.device(),
                program: program.device(),
                eq: eq.device(),
                fold: fold.device(),
                partials: partials.device(),
                counter: counter(scratch.device()),
                cycles,
                constant_suffix: Some(start),
                crossings_bound: false,
                crossings: [ptr::null(); 2],
                history_fault: ptr::null(),
            })
            .unwrap();
        assert_eq!(args.blocks as usize, cycles.div_ceil(FOLD_THREADS));
        assert_eq!(args.warp_only, u32::from(warp));
        let count = args.column_count as usize;
        assert!((1..=ROW_DIGITS).contains(&count));
        if groups == 4 {
            let shift = MAX_COLUMNS - count;
            let filler = args.columns[0];
            args.columns[count..shift].fill(filler);
            args.columns.copy_within(..count, shift);
            args.column_count = MAX_COLUMNS as u32;
            let mut moved = false;
            for pass in &mut args.passes[..args.pass_count as usize] {
                for factor in &mut pass.factors[..pass.factor_count as usize] {
                    if (*factor & 0xff) as usize >= ROW_DIGITS {
                        *factor += shift as u32;
                        moved = true;
                    }
                }
            }
            assert!(moved);
        }
        assert_eq!((args.column_count as usize).div_ceil(ROW_DIGITS), groups);
        let tables = inputs
            .iter()
            .chain([&fold, &scratch, &eq, &program, &partials]);
        ctx.launch("bjg_router_slots_fold", tables, |stream| {
            // SAFETY: the job sizes all fold buffers and the context tracks
            // every input and output lease through the readback below.
            unsafe { Cuda.launch(Launch::Fold(&args), stream) }
        })
        .unwrap();
        assert_eq!(
            fold.to_host().unwrap(),
            case.device.folds.concat(),
            "suffix={start} groups={groups} warp={warp}"
        );
    }

    // keep: (c) the warp and block device folds must match CPU across both packed widths and the suffix cutoff
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn device_fold_matches_cpu() {
        for (start, groups, warp) in [
            (FOLD_THREADS / 2, 1, true),
            (FOLD_THREADS / 2, 4, true),
            (FOLD_THREADS, 1, true),
            (FOLD_THREADS + 1, 1, false),
            (FOLD_THREADS + 1, 4, false),
        ] {
            check_suffix_fold(start, groups, warp);
        }
    }

    // keep: (c) placed straddle counts in the device router.slots fold add into VARIANT_COUNT_SOURCES and gate on history_fault
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn placed_straddle_counts_fold_and_gate_on_fault() {
        let case = case_for(Configuration::RV64I, Program::Separating);
        let cycles = case.device.index.len();
        let eq = eq_table(&case.device.r_1, None);
        let variant_index = Router::Variant.index();
        let variant = &case.shapes[variant_index];
        let variant_base: usize = case.shapes[..variant_index]
            .iter()
            .map(RouterShape::fold_len)
            .sum();
        let bitmap_words = cycles.div_ceil(64);
        let mut load_bits = vec![0_u64; bitmap_words];
        let mut store_bits = vec![0_u64; bitmap_words];
        for c in (1..cycles).step_by(5) {
            load_bits[c / 64] |= 1_u64 << (c % 64);
        }
        for c in (2..cycles).step_by(7) {
            store_bits[c / 64] |= 1_u64 << (c % 64);
        }

        let (mut shape, job, word_ids, index_id) = resident_shape(&case);
        let rows_id = shape
            .table::<u64>(case.device.rows.len(), ROUTER_SLOTS..=ROUTER_SLOTS)
            .unwrap();
        let load_id = shape
            .table::<u64>(bitmap_words, ROUTER_SLOTS..=ROUTER_SLOTS)
            .unwrap();
        let store_id = shape
            .table::<u64>(bitmap_words, ROUTER_SLOTS..=ROUTER_SLOTS)
            .unwrap();
        let fault_id = shape.table::<u32>(1, ROUTER_SLOTS..=ROUTER_SLOTS).unwrap();
        let device = Device::new(0, &shape).unwrap();
        let ctx = device.begin().unwrap();
        let words: Vec<_> = word_ids
            .into_iter()
            .zip(&case.device.words)
            .map(|(id, values)| DeviceTable::from_host(&ctx, id, values).unwrap())
            .collect();
        let index = DeviceTable::from_host(&ctx, index_id, &case.device.index).unwrap();
        let rows = DeviceTable::from_host(&ctx, rows_id, &case.device.rows).unwrap();
        let load_table = DeviceTable::from_host(&ctx, load_id, &load_bits).unwrap();
        let store_table = DeviceTable::from_host(&ctx, store_id, &store_bits).unwrap();
        let fault_table = ctx.reserve(fault_id, 1).unwrap();
        let [fold_id, _, _, _, scratch_id, eq_id, program_id] = job.layout().tables;
        let eq_buf =
            DeviceTable::from_host(&ctx, eq_id, &FoldProgram::equality(&case.device.r_1)).unwrap();
        let program =
            DeviceTable::from_host(&ctx, program_id, case.program.packed_fields()).unwrap();
        let fold = ctx.reserve(fold_id, case.program.fold_fields()).unwrap();
        let scratch = ctx.reserve(scratch_id, SCRATCH_FIELDS).unwrap();
        let partials_len =
            FoldProgram::partial_fields(cycles, fold.len(), case.program.bytecode_rows()).unwrap();
        let partials = ctx.reserve(job.layout().partials, partials_len).unwrap();
        let base_fold = case.device.folds.concat();

        for (has_load, has_store, fault_val) in [
            (true, false, 0_u32),
            (false, true, 0_u32),
            (true, true, 0_u32),
            (true, true, 1_u32),
        ] {
            ctx.write_host(&fault_table, &[fault_val]).unwrap();
            let mut inputs: Vec<_> = words.iter().map(DeviceTable::ordered_fields).collect();
            inputs.extend([
                index.ordered_fields(),
                rows.ordered_fields(),
                fault_table.ordered_fields(),
            ]);
            if has_load {
                inputs.push(load_table.ordered_fields());
            }
            if has_store {
                inputs.push(store_table.ordered_fields());
            }
            let args = case
                .program
                .args(Addresses {
                    words: std::array::from_fn(|i| words[i].device()),
                    index: index.device(),
                    rows: rows.device(),
                    program: program.device(),
                    eq: eq_buf.device(),
                    fold: fold.device(),
                    partials: partials.device(),
                    counter: counter(scratch.device()),
                    cycles,
                    constant_suffix: None,
                    crossings_bound: true,
                    crossings: [
                        if has_load {
                            load_table.device()
                        } else {
                            ptr::null()
                        },
                        if has_store {
                            store_table.device()
                        } else {
                            ptr::null()
                        },
                    ],
                    history_fault: fault_table.device(),
                })
                .unwrap();
            assert_eq!(args.crossings_bound, 1);
            let tables = inputs
                .iter()
                .chain([&fold, &scratch, &eq_buf, &program, &partials]);
            ctx.launch("bjg_router_slots_fold", tables, |stream| {
                // SAFETY: all fold, crossing bitmap, and fault buffers come from
                // the shaped arena and stay leased through the readback below.
                unsafe { Cuda.launch(Launch::Fold(&args), stream) }
            })
            .unwrap();
            let mut expected = base_fold.clone();
            if fault_val == 0 {
                for (c, (&row, &w)) in case.device.index.iter().zip(&eq).enumerate() {
                    let Some(sel) = case.device.bytecode[row as usize]
                        .variant
                        .and_then(|v| case.device.layout.configuration().selector(v))
                    else {
                        continue;
                    };
                    if has_load && (load_bits[c / 64] >> (c % 64)) & 1 != 0 {
                        let at = variant_base + variant.fold_index(VARIANT_COUNT_SOURCES[0], sel);
                        expected[at] += w;
                    }
                    if has_store && (store_bits[c / 64] >> (c % 64)) & 1 != 0 {
                        let at = variant_base + variant.fold_index(VARIANT_COUNT_SOURCES[1], sel);
                        expected[at] += w;
                    }
                }
                assert_ne!(expected, base_fold, "load={has_load} store={has_store}");
            }
            assert_eq!(
                fold.to_host().unwrap(),
                expected,
                "load={has_load} store={has_store} fault={fault_val}"
            );
        }
    }

    // keep: (e) the public CUDA job reproduces the CPU receipt, including a nonzero Exit output and the final sponge, in both submission modes
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn device_job_matches_the_cpu_prover() {
        for configuration in [Configuration::RV64I, Configuration::from_mask(63).unwrap()] {
            let case = case(configuration);
            let (host, values, _) = host_run(&case);
            let branch = Router::Branch.index();
            if configuration.ap() {
                assert_ne!(host.records.computed[branch], F128::default());
            }
            let wire: Vec<_> = host
                .records
                .rounds
                .iter()
                .flat_map(|round| round.compressed.iter().copied())
                .collect();
            let replay_claim = |run: &Run| {
                replay(
                    &case.schedule,
                    &mut tape(),
                    &mut values.clone(),
                    run,
                    &wire,
                    |_, inputs| Ok(host.records.computed[inputs.recorded.computed.len()]),
                )
                .unwrap()
                .unwrap()
            };
            let expected_claim = replay_claim(&host);
            for (mode, run) in run_job_modes(&case, configuration, &values) {
                assert_eq!(run, host, "{configuration:?} {mode:?}");
                assert_eq!(
                    replay_claim(&run),
                    expected_claim,
                    "{configuration:?} {mode:?}"
                );
            }
        }
    }

    // keep: (d) an unrelated leading draw shifts the native coefficient and every bind without changing CPU/CUDA byte parity
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn shifted_coefficient_draw_matches_cpu_receipt() {
        let mut case = case(Configuration::RV64I);
        let (fields, digests, nonces) = case.schedule.slot_counts();
        let mut builder = Schedule::builder(fields + 1, digests, nonces);
        builder
            .push(Op::Squeeze {
                into: ValueRange {
                    start: fields,
                    len: 1,
                },
            })
            .unwrap();
        for &op in case.schedule.ops() {
            builder.push(op).unwrap();
        }
        case.schedule = builder.build(case.schedule.batch_claim()).unwrap();
        let (host, values, _) = host_run(&case);
        assert_ne!(host.records.squeezed[0], host.records.squeezed[1]);
        for (mode, run) in run_job_modes(&case, Configuration::RV64I, &values) {
            assert_eq!(run, host, "{mode:?}");
        }
    }
}
