use binary_jolt_arith::{Configuration, TraceExponent};
#[cfg(all(test, feature = "cuda", feature = "test-utils"))]
use binary_jolt_cuda::device::telemetry::ProofExecution;
use binary_jolt_cuda::{
    continuation_plan::{AdvisedCut, StrictReleaseStreamPlan},
    strict_release_configuration_capability, CapabilityMiss, CudaBackend, MemoryWork,
};
#[cfg(feature = "test-utils")]
use binary_jolt_cuda::{
    continuation_plan::{ReleaseOracles, ReleaseStream, WorkingCut},
    ContinuationPlanError, CudaSession, DeviceHandles,
};
#[cfg(feature = "test-utils")]
use binary_jolt_isa::DecodeMode;
#[cfg(feature = "test-utils")]
use binary_jolt_prover::{
    continuation::{
        AssembledChunk, ChunkSealer, ChunkingError, OverlappedStream, PlannedChunk, ScoutTimings,
        StreamChunk,
    },
    error::BinaryJoltProverError,
    prover::{ClearSends, ProverPreprocessing, ProvingBackend},
};
#[cfg(feature = "test-utils")]
use binary_jolt_tracer::{BinaryJoltProgram, WorkerPanicContext};
use binary_jolt_verifier::{
    admission::{Admission, AdmissionError, ContinuationPolicy, DescriptorPolicy},
    advice::AdviceRegion,
};
#[cfg(feature = "test-utils")]
use binary_jolt_verifier::{
    advice::check_context,
    statement::Statement,
    whir::{params::ParameterSet, WhirBits},
};
#[cfg(feature = "test-utils")]
use common::jolt_device::MemoryLayout;
#[cfg(all(unix, feature = "test-utils"))]
use libc::{clock_gettime, timespec, CLOCK_THREAD_CPUTIME_ID};
#[cfg(feature = "test-utils")]
use serde_json::Value;
#[cfg(feature = "test-utils")]
use std::any::Any;
#[cfg(feature = "test-utils")]
use std::cell::Cell;
#[cfg(feature = "test-utils")]
use std::panic::{catch_unwind, AssertUnwindSafe};
#[cfg(feature = "test-utils")]
use std::sync::{
    atomic::{AtomicBool, Ordering},
    mpsc::{channel, sync_channel, SyncSender},
    Arc,
};
#[cfg(feature = "test-utils")]
use std::thread::{self, Builder, JoinHandle};
#[cfg(feature = "test-utils")]
use std::time::{Duration, Instant};
use std::{
    error::Error,
    fmt::{Display, Formatter, Result as FmtResult},
};

#[cfg(feature = "test-utils")]
use super::{
    check_guest_layout, monotonic_ns, AdmittedBlockProgram, BlockChunkTiming, BlockChunkWire,
    BlockProgram, BlockSource, CutPlanner, PreStartedScout, PreparedBlock, PreparedProgram,
    RamPlan, ScoutRetentionOutcome, ScoutSource, ScoutWorkerPanic, ScoutedBlock, StreamResult,
};
use super::{ProgramRequest, StreamEvent, StreamPurpose};
use crate::{tree::check_chunks, ChunkSource, PipelineResult};

#[cfg(feature = "test-utils")]
struct PrecheckedReleaseStream {
    region: AdviceRegion,
    trace: TraceExponent,
    genesis: Statement,
    parameters: ParameterSet,
}

#[cfg(feature = "test-utils")]
fn precheck_release_stream(
    scout_program: &BlockProgram,
    public_input: &[u8],
    expected_output: &[u8],
    advice_len: usize,
    chunk_cap: u32,
    log_t: u8,
) -> PipelineResult<PrecheckedReleaseStream> {
    let layout = MemoryLayout::try_new(&scout_program.memory)?;
    let region = AdviceRegion::new(&layout, u64::try_from(advice_len)?)?;
    let trace = TraceExponent::try_from(u64::from(log_t))?;
    let genesis = scout_program
        .genesis(public_input.to_vec(), expected_output.to_vec())
        .map_err(|error| -> Box<dyn Error> { error })?;
    let parameters = scout_program.preprocessing.registered_parameters()?;
    if chunk_cap == 0 {
        return Err(ChunkingError::Dimension.into());
    }
    check_context(scout_program.preprocessing.verifier(), &genesis, trace)
        .map_err(|error| ChunkingError::from(BinaryJoltProverError::from(error)))?;
    Ok(PrecheckedReleaseStream {
        region,
        trace,
        genesis,
        parameters,
    })
}

#[cfg(feature = "test-utils")]
fn run_scoped_pair<A, B>(
    background_panic: &'static str,
    foreground_panic: &'static str,
    background: impl FnOnce() -> StreamResult<A> + Send,
    foreground: impl FnOnce() -> StreamResult<B>,
) -> StreamResult<(A, B)>
where
    A: Send,
{
    thread::scope(|scope| {
        let handle = Builder::new().spawn_scoped(scope, background)?;
        let fg = catch_unwind(AssertUnwindSafe(foreground))
            .unwrap_or_else(|_| Err(foreground_panic.into()));
        let bg = handle
            .join()
            .unwrap_or_else(|_| Err(background_panic.into()));
        Ok((bg?, fg?))
    })
}

#[cfg(feature = "test-utils")]
struct JoinOnDrop<T>(Option<JoinHandle<T>>);

#[cfg(feature = "test-utils")]
impl<T> JoinOnDrop<T> {
    const fn new(handle: JoinHandle<T>) -> Self {
        Self(Some(handle))
    }

    fn join(mut self) -> Result<T, Box<dyn Any + Send>> {
        match self.0.take() {
            Some(handle) => handle.join(),
            None => Err(Box::new("thread handle already joined")),
        }
    }
}

#[cfg(feature = "test-utils")]
impl<T> Drop for JoinOnDrop<T> {
    fn drop(&mut self) {
        if let Some(handle) = self.0.take() {
            let _ = handle.join();
        }
    }
}

/// A failed live proof may have already delivered a prefix to the wire observer.
#[cfg(feature = "test-utils")]
#[derive(Debug)]
pub struct ReleaseStreamError {
    pub published: usize,
    pub source: Box<dyn Error>,
}

#[cfg(feature = "test-utils")]
impl Display for ReleaseStreamError {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(
            f,
            "stream failed after {} publications: {}",
            self.published, self.source
        )
    }
}

#[cfg(feature = "test-utils")]
impl Error for ReleaseStreamError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        Some(self.source.as_ref())
    }
}

#[cfg(feature = "test-utils")]
pub(super) struct Streaming<'a> {
    session: &'a ReleaseStream<'a>,
    trace: TraceExponent,
    #[cfg(all(test, feature = "cuda"))]
    hold_plan_until_assemble: bool,
}

#[cfg(feature = "test-utils")]
impl Streaming<'_> {
    pub(super) fn prove(
        &self,
        request: ProgramRequest<'_>,
        prepared: PreparedBlock<'_>,
        admission: &Admission,
        (run, workload, route): (&str, &str, &str),
        mut observe: impl FnMut(BlockChunkTiming, BlockChunkWire<'_>) -> PipelineResult<()>,
        emit_marker: impl FnMut(Value) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        let mut published = 0;
        request
            .prove_markers_inner(
                Some(prepared),
                admission,
                (self.session.oracles(), self),
                run,
                workload,
                route,
                |timing, wire| {
                    observe(timing, wire)?;
                    published += 1;
                    Ok(())
                },
                emit_marker,
            )
            .map_err(|source| ReleaseStreamError { published, source }.into())
    }
}

#[cfg(feature = "test-utils")]
impl CutPlanner for Streaming<'_> {
    type Plan = WorkingCut;
    const BUFFERED_CUTS: usize = 1;

    fn prepare(&self, plan: &WorkingCut, chunk: &AssembledChunk) {
        plan.prepare_expansion(chunk.witness());
        self.session.prepare_ingress(plan, chunk);
    }

    fn plan(
        &self,
        preprocessing: &ProverPreprocessing<WhirBits>,
        genesis: &Statement,
        cut: &PlannedChunk,
    ) -> StreamResult<WorkingCut> {
        let _span = tracing::info_span!("continuation.cut.plan", chunk = cut.index()).entered();
        let families = cut.family_descriptor(preprocessing, genesis, self.trace)?;
        let refusal = |error: Box<dyn Error>| ContinuationPlanError::StreamCut {
            index: cut.index(),
            reason: error.to_string(),
        };
        let descriptor =
            AdvisedCut::new(&families, cut.snapshot_out_log_words()?).map_err(refusal)?;
        self.session
            .plan_cut(
                preprocessing,
                self.trace.get(),
                cut.index(),
                cut.geometry().role,
                &descriptor,
            )
            .map_err(|error| refusal(error).into())
    }

    fn plan_and_assemble(
        &self,
        preprocessing: &ProverPreprocessing<WhirBits>,
        genesis: &Statement,
        cut: PlannedChunk,
        assemble: impl FnOnce(PlannedChunk) -> StreamResult<AssembledChunk>,
    ) -> StreamResult<(WorkingCut, AssembledChunk)> {
        let index = cut.index();
        let role = cut.geometry().role;
        let families = cut.family_descriptor(preprocessing, genesis, self.trace)?;
        let refusal = |error: Box<dyn Error>| ContinuationPlanError::StreamCut {
            index,
            reason: error.to_string(),
        };
        let descriptor =
            AdvisedCut::new(&families, cut.snapshot_out_log_words()?).map_err(refusal)?;
        self.session
            .prepare_snapshot_slots(role, &descriptor)
            .map_err(refusal)?;
        let dispatch = tracing::dispatcher::get_default(Clone::clone);
        #[cfg(all(test, feature = "cuda"))]
        let (release, wait) = self.hold_plan_until_assemble.then(channel::<()>).unzip();
        run_scoped_pair(
            "cut planning thread panicked",
            "chunk assembly panicked",
            move || {
                #[cfg(all(test, feature = "cuda"))]
                if let Some(rx) = wait {
                    let _ = rx.recv();
                }
                tracing::dispatcher::with_default(&dispatch, || {
                    let _span =
                        tracing::info_span!("continuation.cut.plan", chunk = index).entered();
                    self.session
                        .plan_cut(preprocessing, self.trace.get(), index, role, &descriptor)
                        .map_err(|error| -> Box<dyn Error + Send + Sync> {
                            ContinuationPlanError::StreamCut {
                                index,
                                reason: error.to_string(),
                            }
                            .into()
                        })
                })
            },
            move || {
                #[cfg(all(test, feature = "cuda"))]
                let _release = release;
                assemble(cut)
            },
        )
    }

    fn push(
        &self,
        plan: WorkingCut,
        preprocessing: &ProverPreprocessing<WhirBits>,
        stream: &mut OverlappedStream,
        sealer: &mut ChunkSealer<'_, WhirBits, impl ProvingBackend<Sink = ClearSends>>,
        witness: AssembledChunk,
    ) -> StreamResult<Option<StreamChunk>> {
        self.session
            .with_cut(plan, preprocessing, |session| {
                sealer.with_cut_backend(session, |cut| stream.push(cut, witness))
            })?
            .map_err(Into::into)
    }
}

#[cfg(all(unix, feature = "test-utils"))]
fn thread_cpu_ns() -> u64 {
    let mut stamp = timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `stamp` is a writable, properly aligned `timespec` on the stack.
    if unsafe { clock_gettime(CLOCK_THREAD_CPUTIME_ID, &raw mut stamp) } != 0 {
        return 0;
    }
    let secs = u64::try_from(stamp.tv_sec).unwrap_or(0);
    let nanos = u64::try_from(stamp.tv_nsec).unwrap_or(0);
    secs.saturating_mul(1_000_000_000).saturating_add(nanos)
}

#[cfg(all(not(unix), feature = "test-utils"))]
fn thread_cpu_ns() -> u64 {
    0
}

#[cfg(feature = "test-utils")]
pub(super) struct PrestartedScoutInput<'a> {
    pub(super) scout: &'a BlockProgram,
    pub(super) genesis: &'a Statement,
    pub(super) parameters: &'a ParameterSet,
    pub(super) advice: &'a [u8],
    pub(super) ram: RamPlan<'a>,
    pub(super) chunk_cap: u32,
    pub(super) log_t: u8,
    pub(super) native_scout: ScoutSource<'a>,
    pub(super) stream_started: Instant,
    pub(super) cancel: Arc<AtomicBool>,
}

#[cfg(all(
    test,
    feature = "test-utils",
    unix,
    any(target_arch = "aarch64", target_arch = "x86_64")
))]
pub(super) fn run_prestarted_scout(
    input: PrestartedScoutInput<'_>,
    send: SyncSender<PlannedChunk>,
) -> StreamResult<()> {
    run_prestarted_scout_checked(input, send).0
}

#[cfg(feature = "test-utils")]
pub(super) fn run_prestarted_scout_checked(
    input: PrestartedScoutInput<'_>,
    send: SyncSender<PlannedChunk>,
) -> (StreamResult<()>, Option<&'static str>) {
    let PrestartedScoutInput {
        scout: scout_ref,
        genesis,
        parameters,
        advice,
        ram,
        chunk_cap,
        log_t,
        native_scout: scout_source,
        stream_started,
        cancel,
    } = input;
    let scout_spawned = Instant::now();
    let _span =
        tracing::info_span!("continuation.block.trace", start_ns = monotonic_ns()).entered();
    let preprocessing = &scout_ref.preprocessing;
    let body_result = (|| -> StreamResult<()> {
        let builder = ram
            .builder(preprocessing, genesis, log_t, parameters)?
            .with_scout_advice(advice, chunk_cap)?;
        let cutter = builder
            .into_scout_cutter()?
            .with_chunk0_streaming()
            .with_cancel(Arc::clone(&cancel));
        let source = BlockSource {
            genesis,
            source: &scout_ref.source,
            preprocessing,
            memory: scout_ref.memory,
            protected: &scout_ref.protected,
            advice,
            native_scout: scout_source,
        };
        let native_scout = Cell::new(false);
        let chunk_start = Cell::new(Instant::now());
        let chunk_cpu_start = Cell::new(0_u64);
        let builder_ms = Cell::new(0.0_f64);
        let native_load_ms = Cell::new(0.0_f64);
        let interp_start_ms = Cell::new(0.0_f64);
        let mut exec_elapsed = Duration::ZERO;
        let mut total_cpu_ns = 0_u64;
        let mut total_timings = ScoutTimings::default();
        let _ = cutter.plan_execution(
            |domains, image| {
                let b_ms = scout_spawned.elapsed().as_secs_f64() * 1e3;
                builder_ms.set(b_ms);
                if cancel.load(Ordering::Acquire) {
                    return Err("scout cancelled".into());
                }
                let (scout, status) = source.start_with_mode(domains, image)?;
                native_scout.set(status.used_native);
                native_load_ms.set(status.load_ms);
                interp_start_ms.set(status.interp_ms);
                tracing::info_span!(
                    "continuation.block.pre.native_scout",
                    used_native = status.used_native,
                    reason = status.reason,
                    builder_ms = b_ms,
                    load_ms = status.load_ms,
                    interp_ms = status.interp_ms,
                    since_stream_ms = stream_started.elapsed().as_secs_f64() * 1e3
                )
                .in_scope(|| {});
                chunk_start.set(Instant::now());
                chunk_cpu_start.set(thread_cpu_ns());
                Ok(scout)
            },
            |scout| source.check_halt(scout, None),
            |cut| {
                let chunk_elapsed = chunk_start.get().elapsed();
                let chunk_cpu_ns = thread_cpu_ns().saturating_sub(chunk_cpu_start.get());
                exec_elapsed += chunk_elapsed;
                total_cpu_ns = total_cpu_ns.saturating_add(chunk_cpu_ns);
                let timings = cut.scout_timings();
                total_timings.cut_state_ms += timings.cut_state_ms;
                total_timings.next_seg_ms += timings.next_seg_ms;
                total_timings.try_seg_ms += timings.try_seg_ms;
                total_timings.boundary_ms += timings.boundary_ms;
                total_timings.publish_ms += timings.publish_ms;
                total_timings.stream_ms += timings.stream_ms;
                total_timings.segments += timings.segments;
                total_timings.boundary_replays += timings.boundary_replays;
                let chunk_idx = cut.index();
                let chunk_rows = cut.admitted_rows() as u64;
                let total_rows = cut.geometry().end;
                let is_last = cut.is_terminal();
                let chunk_ms = chunk_elapsed.as_secs_f64() * 1e3;
                let chunk_cpu_ms = chunk_cpu_ns as f64 / 1e6;
                let chunk_cps = if chunk_elapsed.is_zero() {
                    0.0
                } else {
                    chunk_rows as f64 / chunk_elapsed.as_secs_f64()
                };
                let since_stream_ms = stream_started.elapsed().as_secs_f64() * 1e3;
                let is_native = native_scout.get();
                tracing::info_span!(
                    "continuation.block.pre.trace_chunk",
                    chunk = chunk_idx,
                    last = is_last,
                    rows = chunk_rows,
                    total_rows,
                    chunk_trace_ms = chunk_ms,
                    cpu_ms = chunk_cpu_ms,
                    cut_state_ms = timings.cut_state_ms,
                    next_seg_ms = timings.next_seg_ms,
                    try_seg_ms = timings.try_seg_ms,
                    boundary_ms = timings.boundary_ms,
                    publish_ms = timings.publish_ms,
                    stream_ms = timings.stream_ms,
                    segments = timings.segments,
                    boundary_replays = timings.boundary_replays,
                    cycles_per_sec = chunk_cps,
                    mips = chunk_cps / 1e6,
                    since_stream_ms,
                    native_scout = is_native,
                    end_ns = monotonic_ns()
                )
                .in_scope(|| {});
                if is_last {
                    let trace_exec_ms = exec_elapsed.as_secs_f64() * 1e3;
                    let trace_wall_ms = scout_spawned.elapsed().as_secs_f64() * 1e3;
                    let total_cps = if exec_elapsed.is_zero() {
                        0.0
                    } else {
                        total_rows as f64 / exec_elapsed.as_secs_f64()
                    };
                    tracing::info_span!(
                        "continuation.block.pre.trace_done",
                        chunks = chunk_idx + 1,
                        rows = total_rows,
                        trace_exec_ms,
                        trace_wall_ms,
                        cpu_ms = total_cpu_ns as f64 / 1e6,
                        builder_ms = builder_ms.get(),
                        load_ms = native_load_ms.get(),
                        interp_ms = interp_start_ms.get(),
                        cut_state_ms = total_timings.cut_state_ms,
                        next_seg_ms = total_timings.next_seg_ms,
                        try_seg_ms = total_timings.try_seg_ms,
                        boundary_ms = total_timings.boundary_ms,
                        publish_ms = total_timings.publish_ms,
                        stream_ms = total_timings.stream_ms,
                        segments = total_timings.segments,
                        boundary_replays = total_timings.boundary_replays,
                        cycles_per_sec = total_cps,
                        mips = total_cps / 1e6,
                        since_stream_ms,
                        native_scout = is_native,
                        end_ns = monotonic_ns()
                    )
                    .in_scope(|| {});
                }
                tracing::info_span!(
                    "continuation.block.trace_wait",
                    chunk = chunk_idx,
                    start_ns = monotonic_ns()
                )
                .in_scope(|| send.send(cut).map_err(|_| "chunk assembler stopped"))?;
                chunk_start.set(Instant::now());
                chunk_cpu_start.set(thread_cpu_ns());
                Ok::<_, Box<dyn Error + Send + Sync>>(true)
            },
        )?;
        Ok(())
    })();
    let worker_panic = body_result
        .as_ref()
        .err()
        .and_then(|error| error.downcast_ref::<ScoutWorkerPanic>())
        .map(|panic| panic.0);
    drop(send);
    (body_result, worker_panic)
}

#[cfg(feature = "test-utils")]
fn combine_worker_panic<T>(
    result: PipelineResult<T>,
    worker_panic: Result<(), &'static str>,
) -> PipelineResult<T> {
    match (result, worker_panic) {
        (Ok(value), Ok(())) => Ok(value),
        (Ok(_), Err(msg)) => Err(msg.into()),
        (Err(error), Ok(())) => Err(error),
        (Err(error), Err(msg)) => {
            if error.to_string().contains(msg) {
                Err(error)
            } else {
                Err(format!("{error}; {msg}").into())
            }
        }
    }
}

#[cfg(feature = "test-utils")]
fn finish_fresh_release_stream<T>(
    run_result: PipelineResult<T>,
    scout_join: Result<Option<&'static str>, Box<dyn Any + Send>>,
    prebuilt: Result<(), &'static str>,
) -> PipelineResult<T> {
    let scout_result = match scout_join {
        Ok(None) => Ok(()),
        Ok(Some(msg)) => Err(msg),
        Err(_) => Err("block scout thread panicked"),
    };
    let result = combine_worker_panic(run_result, scout_result);
    combine_worker_panic(result, prebuilt)
}

#[cfg(feature = "test-utils")]
impl ProgramRequest<'_> {
    /// Supply a live block and its oracle backend to the flat runner. Both are
    /// scoped to this request, even when a later cut fails after publication.
    pub fn with_release_stream<T>(
        self,
        admission: &Admission,
        max_log_words: u8,
        run: impl FnOnce(ScoutedBlock<'_>, &CudaSession<'_>) -> PipelineResult<T>,
    ) -> PipelineResult<T> {
        let stream_started = Instant::now();
        let log_t = self.log_T;
        let warmup = JoinOnDrop::new(thread::spawn(move || DeviceHandles::for_log_t(0, log_t)));
        if self.replay_cuts.is_some() {
            let program =
                tracing::info_span!("continuation.block.pre.admit_program").in_scope(|| {
                    AdmittedBlockProgram::admit(
                        self.program.clone(),
                        self.memory,
                        self.configuration,
                        admission,
                    )
                })?;
            let layout = MemoryLayout::try_new(&program.program.memory)?;
            let region = AdviceRegion::new(&layout, u64::try_from(self.advice.len())?)?;
            let handles = warmup
                .join()
                .map_err(|_| "CUDA device warmup thread panicked")??;
            let oracles = tracing::info_span!("continuation.block.pre.oracles")
                .in_scope(|| ReleaseOracles::new(program.preprocessing(), region, max_log_words))?;
            let session = oracles.stream(handles)?;
            let run_result = {
                let planner = Streaming {
                    session: &session,
                    trace: TraceExponent::try_from(u64::from(log_t))?,
                    #[cfg(all(test, feature = "cuda"))]
                    hold_plan_until_assemble: HOLD_PLAN_UNTIL_ASSEMBLE.get(),
                };
                let block = ScoutedBlock {
                    streaming: Some(planner),
                    retention: ScoutRetentionOutcome::Disabled,
                    request: self,
                    prepared: PreparedBlock {
                        admitted: PreparedProgram::Borrowed(&program),
                        plans: None,
                        prestarted: None,
                    },
                };
                run(block, session.oracles())
            };
            let session_finish = session.finish();
            let oracles_finish = oracles.finish();
            let value = run_result?;
            session_finish?;
            oracles_finish?;
            return Ok(value);
        }

        let prepared = tracing::info_span!("continuation.block.pre.admit_program")
            .in_scope(|| -> StreamResult<(BlockProgram, _)> {
                let elf = self.program.clone();
                let memory = self.memory;
                let ((), (scout, pending, admitted)) = {
                    let elf_ref = &elf;
                    run_scoped_pair(
                        "guest layout check thread panicked",
                        "advice scout preparation panicked",
                        move || check_guest_layout(elf_ref, memory),
                        || {
                            ProverPreprocessing::<WhirBits>::prepare_advice_scout(
                                elf_ref,
                                memory,
                                DecodeMode::DataHoles,
                                self.configuration.ap(),
                                self.configuration,
                                admission,
                            )
                            .map_err(Into::into)
                        },
                    )?
                };
                let _span = tracing::info_span!("continuation.block.pre.program").entered();
                let (mut decoded, memory, protected) = admitted.into_parts();
                decoded.memory_init = Vec::new();
                let source = BinaryJoltProgram::from_predecoded_with_mode(
                    elf,
                    decoded,
                    scout.bytecode().configuration().source_profile(),
                    DecodeMode::DataHoles,
                );
                Ok((
                    BlockProgram {
                        source,
                        preprocessing: scout,
                        memory,
                        protected,
                    },
                    pending,
                ))
            })
            .map_err(|error| -> Box<dyn Error> { error });
        let (scout_program, pending) = prepared?;
        let PrecheckedReleaseStream {
            region,
            trace,
            genesis,
            parameters,
        } = match precheck_release_stream(
            &scout_program,
            &self.public_input,
            &self.expected_output,
            self.advice.len(),
            self.chunk_cap,
            log_t,
        ) {
            Ok(prechecked) => prechecked,
            Err(error) => {
                return combine_worker_panic(
                    Err(error),
                    scout_program.source.join_prebuilt_segment_source(),
                );
            }
        };
        thread::scope(|scope| {
            let (send, receive) = sync_channel::<PlannedChunk>(Streaming::BUFFERED_CUTS);
            let (done_tx, done_rx) = channel::<StreamResult<()>>();
            let cancel = Arc::new(AtomicBool::new(false));
            let scout_ref = &scout_program;
            let scout_input = PrestartedScoutInput {
                scout: scout_ref,
                genesis: &genesis,
                parameters: &parameters,
                advice: self.advice,
                ram: self.ram,
                chunk_cap: self.chunk_cap,
                log_t,
                native_scout: ScoutSource::from_dir(self.native_scout),
                stream_started,
                cancel: Arc::clone(&cancel),
            };
            let dispatch = tracing::dispatcher::get_default(Clone::clone);
            let panic_context = WorkerPanicContext::current();
            let scout_handle = scope.spawn(move || {
                panic_context.in_scope(|| {
                    tracing::dispatcher::with_default(&dispatch, || {
                        let (result, worker_panic) =
                            run_prestarted_scout_checked(scout_input, send);
                        let _ = done_tx.send(result);
                        worker_panic
                    })
                })
            });
            let prestarted = Some(PreStartedScout {
                receive: Some(receive),
                cancel,
                done: done_rx,
            });
            let run_result = (|| -> PipelineResult<T> {
                let preprocessing = match pending.finish(admission) {
                    Ok(preprocessing) => preprocessing,
                    Err(error) => {
                        drop(prestarted);
                        drop(warmup);
                        return Err(error.into());
                    }
                };
                let program = AdmittedBlockProgram {
                    program: BlockProgram {
                        source: scout_ref.source.clone(),
                        preprocessing,
                        memory: scout_ref.memory,
                        protected: scout_ref.protected.clone(),
                    },
                    requested_memory: self.memory,
                    configuration: self.configuration,
                };
                let handles = warmup
                    .join()
                    .map_err(|_| "CUDA device warmup thread panicked")??;
                let oracles =
                    tracing::info_span!("continuation.block.pre.oracles").in_scope(|| {
                        ReleaseOracles::new(program.preprocessing(), region, max_log_words)
                    })?;
                let session = oracles.stream(handles)?;
                let run_result = {
                    let planner = Streaming {
                        session: &session,
                        trace,
                        #[cfg(all(test, feature = "cuda"))]
                        hold_plan_until_assemble: HOLD_PLAN_UNTIL_ASSEMBLE.get(),
                    };
                    let block = ScoutedBlock {
                        streaming: Some(planner),
                        retention: ScoutRetentionOutcome::Disabled,
                        request: self,
                        prepared: PreparedBlock {
                            admitted: PreparedProgram::Borrowed(&program),
                            plans: None,
                            prestarted,
                        },
                    };
                    run(block, session.oracles())
                };
                let session_finish = session.finish();
                let oracles_finish = oracles.finish();
                let value = run_result?;
                session_finish?;
                oracles_finish?;
                Ok(value)
            })();
            finish_fresh_release_stream(
                run_result,
                scout_handle.join(),
                scout_program.source.join_prebuilt_segment_source(),
            )
        })
    }
}

#[cfg(all(test, feature = "cuda", feature = "test-utils"))]
pub(super) fn check_seam(request: ProgramRequest<'_>, admission: &Admission) -> PipelineResult<()> {
    use binary_jolt_prover::prover::CpuBackend;

    let mut expected = Vec::new();
    request
        .clone()
        .prove_with_backend_wire(admission, &CpuBackend, |_, wire| {
            expected.push((wire.proof.to_vec(), wire.certificate.map(ToOwned::to_owned)));
            Ok(())
        })?;
    assert_eq!(expected.len(), 2);
    let mut wrong = request.clone();
    wrong.expected_output.clear();
    let mut expected = expected.into_iter();
    request.with_release_stream(admission, 16, |block, proving| {
        block.prove_with_backend_markers(
            admission,
            proving,
            "stream",
            "advice",
            "strict_release_cuda_stream",
            |_, wire| {
                let (proof, certificate) = expected.next().ok_or("unexpected chunk")?;
                assert_eq!(wire.proof, proof.as_slice());
                assert_eq!(wire.certificate, certificate.as_deref());
                Ok(())
            },
            |_| Ok(()),
        )
    })?;
    assert!(expected.next().is_none());

    let mut prefix = Vec::new();
    let mut failed = false;
    let result = wrong.with_release_stream(admission, 16, |block, proving| {
        block.prove_with_backend_markers(
            admission,
            proving,
            "stream",
            "wrong_output",
            "strict_release_cuda_stream",
            |timing, wire| {
                prefix.push((timing.index, wire.certificate.is_some()));
                Ok(())
            },
            |row| {
                if row["kind"] == "runner_failure" {
                    assert_eq!(row["cut"], 1);
                    assert_eq!(row["published_chunks"], 1);
                    assert_eq!(row["released"].as_bool(), Some(false));
                    failed = true;
                }
                assert_ne!(row["kind"], "exclusive_summary");
                Ok(())
            },
        )
    });
    let Err(error) = result else {
        return Err("accepted unexpected terminal output".into());
    };
    let error = error.downcast::<ReleaseStreamError>()?;
    assert_eq!(
        error.source.to_string(),
        "trace public I/O differs from statement"
    );
    assert_eq!(error.published, 1);
    assert_eq!(prefix, [(0, false)]);
    assert!(failed);
    Ok(())
}

#[cfg(all(test, feature = "cuda", feature = "test-utils"))]
pub(super) fn check_seam_with_late_plan(
    request: ProgramRequest<'_>,
    admission: &Admission,
) -> PipelineResult<()> {
    struct ResetHold(bool);
    impl Drop for ResetHold {
        fn drop(&mut self) {
            HOLD_PLAN_UNTIL_ASSEMBLE.set(self.0);
        }
    }
    let _reset = ResetHold(HOLD_PLAN_UNTIL_ASSEMBLE.replace(true));
    check_seam(request, admission)
}

#[cfg(all(test, feature = "cuda", feature = "test-utils"))]
type ExecutionCheck = fn(&[ProofExecution]);

#[cfg(all(test, feature = "cuda", feature = "test-utils"))]
thread_local! {
    pub(crate) static CHECK_EXECUTIONS: Cell<Option<ExecutionCheck>> = const { Cell::new(None) };
    static HOLD_PLAN_UNTIL_ASSEMBLE: Cell<bool> = const { Cell::new(false) };
}

/// Typed refusal for strict release CUDA chunk proving before or after device execution.
#[derive(Debug, PartialEq, Eq)]
pub enum CudaChunkError {
    UnsupportedSource(&'static str),
    StageImage,
    Incomplete {
        expected_chunks: usize,
        generation: u64,
        published: bool,
        work: MemoryWork,
        fallbacks: MemoryWork,
    },
}

impl Display for CudaChunkError {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        match self {
            Self::UnsupportedSource(source) => {
                write!(f, "strict CUDA chunk proving does not support {source}")
            }
            Self::StageImage => {
                f.write_str("the CUDA session could not stage the committed program image")
            }
            Self::Incomplete {
                expected_chunks,
                generation,
                published,
                work,
                fallbacks,
            } => write!(
                f,
                "incomplete strict CUDA chunk stream: expected {expected_chunks} chunks, \
                 generation {generation}, published {published}, work {work:?}, \
                 fallbacks {fallbacks:?}"
            ),
        }
    }
}

impl Error for CudaChunkError {}

/// Re-admits the caller's base descriptor under `DescriptorPolicy::release()`
/// so strict CUDA chunk planning checks certification before scouting or device setup.
fn strict_release_admission(
    admission: &Admission,
    configuration: Configuration,
) -> PipelineResult<Admission> {
    strict_release_configuration_capability(configuration)?;
    let row = admission
        .continuation_advice_row(configuration)
        .ok_or(CapabilityMiss::Configuration { configuration })?;
    Ok(Admission::admit(
        DescriptorPolicy::release(),
        &row.encode(),
    )?)
}

/// Checks source, configuration, and release-policy preconditions before guest build or CUDA setup.
pub(crate) fn validate_source(
    source: &ChunkSource<'_>,
    admission: &Admission,
) -> PipelineResult<()> {
    let (request, purpose) = match source {
        ChunkSource::Stream(request) => (request, StreamPurpose::Recursive),
        ChunkSource::Profiled(request, profile) => (request, StreamPurpose::Profiled(profile)),
        ChunkSource::Export(_) => return Ok(()),
    };
    validate_request(request, &purpose, admission).map(|_| ())
}

fn validate_request(
    request: &ProgramRequest<'_>,
    purpose: &StreamPurpose<'_>,
    admission: &Admission,
) -> PipelineResult<Admission> {
    if request.replay_cuts.is_some() {
        return Err(CudaChunkError::UnsupportedSource("replay cuts").into());
    }
    if matches!(purpose, StreamPurpose::Profiled(_)) {
        return Err(CudaChunkError::UnsupportedSource("profiled streams").into());
    }
    let continuation = admission.policy().continuation;
    if matches!(purpose, StreamPurpose::Recursive) {
        check_chunks(request.chunk_cap as usize)?;
        if continuation == ContinuationPolicy::RequireCertified {
            return Err(AdmissionError::ContinuationNotCertified.into());
        }
    }
    if !continuation.allows_horizon(request.chunk_cap) {
        return Err(match continuation {
            ContinuationPolicy::Experimental { chunk_cap: limit } => {
                AdmissionError::ChunkCapExceeded {
                    cap: request.chunk_cap,
                    limit,
                }
            }
            ContinuationPolicy::RequireCertified => AdmissionError::ContinuationNotCertified,
        }
        .into());
    }
    strict_release_admission(admission, request.configuration)
}

/// Scouts, plans, and proves every chunk on CUDA `ordinal`, verifies strict completion
/// with zero fallbacks, releases the chunk session before emitting `StreamEvent::Released`,
/// and returns the idle [`CudaBackend`] so node proving can replan the same device setup.
pub(crate) fn run_strict_release_stream(
    ordinal: usize,
    retain_scout: bool,
    request: ProgramRequest<'_>,
    admission: &Admission,
    purpose: StreamPurpose<'_>,
    mut publish: impl FnMut(StreamEvent<'_>) -> PipelineResult<()>,
) -> PipelineResult<CudaBackend> {
    let release_admission = validate_request(&request, &purpose, admission)?;
    let mut cuts = Vec::new();
    let mut advice_region = None;
    let log_t = request.log_T;
    let advice_bytes = u64::try_from(request.advice.len())?;
    let trace = TraceExponent::try_from(u64::from(log_t))?;
    let (execution, prepared) = request.clone().scout_for_stream(
        &release_admission,
        retain_scout,
        |prep, statement, cut| {
            if advice_region.is_none() {
                advice_region = Some(AdviceRegion::new(
                    &statement.device.memory_layout,
                    advice_bytes,
                )?);
            }
            let families = cut.family_descriptor(prep, statement, trace)?;
            cuts.push(AdvisedCut::new(&families, cut.snapshot_out_log_words()?)?);
            Ok(())
        },
    )?;
    if execution.device.panic {
        return Err("an advised terminal chunk must end at a SUCCESS halt".into());
    }
    if matches!(purpose, StreamPurpose::Recursive) {
        check_chunks(cuts.len())?;
    }
    let advice = advice_region.ok_or("admitted scout produced no cuts")?;
    let plan = StrictReleaseStreamPlan::new(log_t, prepared.preprocessing(), advice, &cuts)?;
    let device = CudaBackend::new(ordinal, plan.shape())?;
    let proving = plan.session(&device)?;
    if !proving.stage_image(prepared.preprocessing()) {
        return Err(CudaChunkError::StageImage.into());
    }
    let expected_chunks = cuts.len();
    let mut saw_released = false;
    request.run_with_backend_prepared(
        prepared,
        &release_admission,
        &proving,
        purpose,
        |event| match event {
            StreamEvent::Chunk(chunk) => publish(StreamEvent::Chunk(chunk)),
            StreamEvent::Released => {
                saw_released = true;
                Ok(())
            }
        },
    )?;
    let completions = proving.strict_release_completions();
    let work = proving.memory_work();
    let fallbacks = proving.memory_fallbacks();
    let expected_work = MemoryWork {
        read: expected_chunks,
        image: 1,
        value: expected_chunks,
        bytecode: expected_chunks,
    };
    if completions.generation != u64::try_from(expected_chunks)?
        || !completions.published
        || work != expected_work
        || fallbacks != MemoryWork::default()
    {
        return Err(CudaChunkError::Incomplete {
            expected_chunks,
            generation: completions.generation,
            published: completions.published,
            work,
            fallbacks,
        }
        .into());
    }
    #[cfg(all(test, feature = "cuda", feature = "test-utils"))]
    if let Some(check) = CHECK_EXECUTIONS.take() {
        check(&proving.executions());
    }
    // Release the chunk session and plan before notifying the caller; return the idle device.
    drop(proving);
    drop(plan);
    if saw_released {
        publish(StreamEvent::Released)?;
    }
    Ok(device)
}

#[cfg(all(test, feature = "test-utils"))]
mod tests {
    use super::{finish_fresh_release_stream, run_scoped_pair, StreamResult};
    use std::{
        sync::{
            atomic::{AtomicBool, Ordering},
            Barrier,
        },
        thread,
    };

    // keep: (a) fresh release stream surfaces prebuild, scout, key-prep, and warmup panics
    #[test]
    #[expect(clippy::panic, reason = "test injects scoped worker panics")]
    fn fresh_release_stream_reports_worker_panics() {
        let prebuilt_err = finish_fresh_release_stream(
            Ok(7_usize),
            Ok(None),
            Err("scout prebuild thread panicked"),
        );
        assert_eq!(
            prebuilt_err.err().map(|err| err.to_string()).as_deref(),
            Some("scout prebuild thread panicked")
        );

        let key_prep_err = finish_fresh_release_stream(
            Ok(7_usize),
            Ok(Some("native key-prep thread panicked")),
            Ok(()),
        );
        assert_eq!(
            key_prep_err.err().map(|err| err.to_string()).as_deref(),
            Some("native key-prep thread panicked")
        );

        let loader_err =
            finish_fresh_release_stream(Ok(7_usize), Ok(Some("native loader panicked")), Ok(()));
        assert_eq!(
            loader_err.err().map(|err| err.to_string()).as_deref(),
            Some("native loader panicked")
        );

        let dedup_err = finish_fresh_release_stream(
            Err::<usize, _>("native loader panicked".into()),
            Ok(Some("native loader panicked")),
            Ok(()),
        );
        assert_eq!(
            dedup_err.err().map(|err| err.to_string()).as_deref(),
            Some("native loader panicked")
        );

        let scout_join = thread::spawn(|| -> Option<&'static str> {
            panic!("injected scout panic");
        })
        .join();
        let scout_err = finish_fresh_release_stream(Ok(7_usize), scout_join, Ok(()));
        assert_eq!(
            scout_err.err().map(|err| err.to_string()).as_deref(),
            Some("block scout thread panicked")
        );
    }

    // keep: (b) scoped pair joins its background worker before converting panics into errors
    #[test]
    #[expect(clippy::panic, reason = "regression test injects worker panics")]
    fn scoped_pair_converts_panics_after_worker_cleanup() {
        let barrier = Barrier::new(2);
        let worker_finished = AtomicBool::new(false);
        let result = run_scoped_pair(
            "bg panicked",
            "fg panicked",
            || {
                let _ = barrier.wait();
                worker_finished.store(true, Ordering::Release);
                Ok(())
            },
            || -> StreamResult<()> {
                let _ = barrier.wait();
                panic!("injected foreground panic");
            },
        );
        assert!(worker_finished.load(Ordering::Acquire));
        assert_eq!(
            result.err().map(|error| error.to_string()).as_deref(),
            Some("fg panicked")
        );

        let both = run_scoped_pair(
            "bg panicked",
            "fg panicked",
            || -> StreamResult<()> { panic!("injected background panic") },
            || -> StreamResult<()> { panic!("injected foreground panic") },
        );
        assert_eq!(
            both.err().map(|error| error.to_string()).as_deref(),
            Some("bg panicked")
        );
    }
}
