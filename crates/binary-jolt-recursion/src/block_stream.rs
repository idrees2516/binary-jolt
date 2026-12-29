//! Stream an advised program through the continuation prover.

use binary_jolt_arith::Configuration;
use binary_jolt_isa::DecodeMode;
use binary_jolt_prover::{
    continuation::{
        capacity::CapacityProfile, AssembledChunk, ChunkBuilder, PlannedChunk, ScoutedExecution,
    },
    prover::{ClearSends, CpuBackend, ProverPreprocessing, ProvingBackend},
};
#[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
use binary_jolt_tracer::transpile::{NativeSegmentOptions, NativeSegmentProgram, TranspileError};
use binary_jolt_tracer::{
    segment::{RecordDomains, Scout},
    BinaryJoltProgram, SourceTracerBackend, WorkerPanicContext,
};
#[cfg(test)]
use binary_jolt_verifier::admission::{descriptor::rows, DescriptorPolicy};
use binary_jolt_verifier::{admission::Admission, statement::Statement, whir::WhirBits};
use common::{
    jolt_device::{JoltDevice, MemoryConfig, MemoryLayout},
    protected_words::ProtectedWords,
};
use jolt_program::execution::TraceInputs;
use serde_json::Value;
#[cfg(any(
    feature = "cuda-plan",
    all(unix, any(target_arch = "aarch64", target_arch = "x86_64"))
))]
use std::fmt::{Display, Formatter, Result as FmtResult};
#[cfg(feature = "cuda-plan")]
use std::sync::{
    atomic::{AtomicBool, Ordering},
    mpsc::Receiver,
    Arc,
};
use std::{
    cell::RefCell,
    error::Error,
    path::Path,
    sync::mpsc::sync_channel,
    thread,
    time::{Duration, Instant},
};
use tracing::field::Empty;

use crate::{guest::fixture::FixtureExecution, tree::check_chunks, PipelineResult};
#[cfg(feature = "cuda-plan")]
pub(crate) mod cuda;
#[cfg(all(feature = "cuda-plan", feature = "test-utils"))]
pub use cuda::ReleaseStreamError;
#[cfg(all(feature = "cuda-plan", feature = "test-utils"))]
use cuda::Streaming;
mod cuts;
pub use cuts::{ChunkCut, CutRefusal};
mod driver;
mod fixture;
#[cfg(feature = "scoped-eth")]
pub(crate) use scoped::replay_scoped_base;
mod guest_layout;
mod markers;
#[path = "scoped_eth/base_stream.rs"]
pub(crate) mod scoped;
mod types;
#[cfg(test)]
use driver::TestFault;
use driver::{prove_inner, MarkerOutput};
use guest_layout::check_guest_layout;
pub use guest_layout::BlockGuestLayoutError;
use markers::monotonic_ns;
pub(crate) use types::{
    advised_block_memory, BaseCounters, ChunkPublication, StreamEvent, StreamPurpose,
};
pub use types::{BlockChunkTiming, BlockChunkWire, ChunkProfile, RamPlan};
use types::{CutPlanner, Fixed};

type StreamResult<T> = Result<T, Box<dyn Error + Send + Sync>>;
type PreparedChunk<P> = (AssembledChunk, ChunkCut, Option<CapacityProfile>, P);

#[cfg(any(
    feature = "cuda-plan",
    all(unix, any(target_arch = "aarch64", target_arch = "x86_64"))
))]
#[derive(Debug)]
pub(super) struct ScoutWorkerPanic(pub(super) &'static str);

#[cfg(any(
    feature = "cuda-plan",
    all(unix, any(target_arch = "aarch64", target_arch = "x86_64"))
))]
impl Display for ScoutWorkerPanic {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        f.write_str(self.0)
    }
}

#[cfg(any(
    feature = "cuda-plan",
    all(unix, any(target_arch = "aarch64", target_arch = "x86_64"))
))]
impl Error for ScoutWorkerPanic {}

pub(crate) const CHUNK_CAP: u32 = 256;

/// An advised execution and its continuation dimensions. Public input, advice
/// and output use the program's encoding.
#[derive(Clone)]
pub struct ProgramRequest<'a> {
    pub program: Vec<u8>,
    pub public_input: Vec<u8>,
    pub advice: &'a [u8],
    /// Maximum number of chunks. Recursive requests require a cap in `2..=256`.
    pub chunk_cap: u32,
    pub expected_output: Vec<u8>,
    pub memory: MemoryConfig,
    pub configuration: Configuration,
    pub log_T: u8,
    pub ram: RamPlan<'a>,
    /// Require exact replay of these cuts before publishing the requests to the tree.
    pub replay_cuts: Option<(&'a MemoryLayout, &'a [ChunkCut])>,
    /// Directory containing a prebuilt native scout shared object and manifest.
    /// `None` selects the interpreter scout for CPU tests and oracle runs.
    pub native_scout: Option<&'a Path>,
}

/// Benchmark request for an advice-only block with no public input.
#[cfg(feature = "test-utils")]
pub struct BlockChunksRequest<'a> {
    pub program: Vec<u8>,
    pub advice: &'a [u8],
    pub expected_output: Vec<u8>,
    pub memory: MemoryConfig,
    pub configuration: Configuration,
    pub log_T: u8,
    pub ram_exponents: Option<&'a [u8]>,
}

#[cfg(feature = "test-utils")]
impl<'a> BlockChunksRequest<'a> {
    fn program(self) -> ProgramRequest<'a> {
        ProgramRequest {
            program: self.program,
            public_input: Vec::new(),
            advice: self.advice,
            chunk_cap: CHUNK_CAP,
            expected_output: self.expected_output,
            memory: advised_block_memory(self.memory),
            configuration: self.configuration,
            log_T: self.log_T,
            ram: self
                .ram_exponents
                .map_or(RamPlan::Automatic, RamPlan::PerChunk),
            replay_cuts: None,
            native_scout: None,
        }
    }

    pub fn scout_chunks(
        self,
        admission: &Admission,
        observe: impl FnMut(usize, &PlannedChunk) -> PipelineResult<()>,
    ) -> PipelineResult<(ScoutedExecution, Duration)> {
        self.program().scout_chunks(admission, observe)
    }

    pub fn prove_with_backend_wire(
        self,
        admission: &Admission,
        proving: &impl ProvingBackend<Sink = ClearSends>,
        observe: impl FnMut(BlockChunkTiming, BlockChunkWire<'_>) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        self.program()
            .prove_with_backend_wire(admission, proving, observe)
    }
}

struct BlockProgram {
    source: BinaryJoltProgram,
    preprocessing: ProverPreprocessing<WhirBits>,
    memory: MemoryConfig,
    protected: ProtectedWords,
}

/// An admitted ELF, its static preprocessing, and its decoded tracer image,
/// reusable across scouting and proving without repeating static WHIR setup.
pub struct AdmittedBlockProgram {
    program: BlockProgram,
    requested_memory: MemoryConfig,
    configuration: Configuration,
}

#[cfg(feature = "cuda-plan")]
pub(super) struct PreStartedScout {
    pub(super) receive: Option<Receiver<PlannedChunk>>,
    pub(super) cancel: Arc<AtomicBool>,
    pub(super) done: Receiver<StreamResult<()>>,
}

#[cfg(feature = "cuda-plan")]
impl Drop for PreStartedScout {
    fn drop(&mut self) {
        self.cancel.store(true, Ordering::Release);
        drop(self.receive.take());
    }
}

pub(super) enum PreparedProgram<'a> {
    Owned(Box<AdmittedBlockProgram>),
    #[cfg_attr(
        not(feature = "cuda-plan"),
        expect(dead_code, reason = "only used by the CUDA release stream pre-scout")
    )]
    Borrowed(&'a AdmittedBlockProgram),
}

pub(super) struct PreparedBlock<'a> {
    pub(super) admitted: PreparedProgram<'a>,
    #[cfg(feature = "cuda-plan")]
    pub(super) prestarted: Option<PreStartedScout>,
}

impl PreparedBlock<'static> {
    fn owned(admitted: AdmittedBlockProgram) -> Self {
        Self {
            admitted: PreparedProgram::Owned(Box::new(admitted)),
            #[cfg(feature = "cuda-plan")]
            prestarted: None,
        }
    }
}

struct ScoutResult {
    execution: ScoutedExecution,
    elapsed: Duration,
    admitted: AdmittedBlockProgram,
}

/// The original request owns the inputs and borrows the same advice and RAM
/// schedule through live streaming assembly.
#[cfg(all(feature = "cuda-plan", feature = "test-utils"))]
pub struct ScoutedBlock<'a> {
    request: ProgramRequest<'a>,
    prepared: PreparedBlock<'a>,
    streaming: Streaming<'a>,
}

#[cfg(all(feature = "cuda-plan", feature = "test-utils"))]
impl ScoutedBlock<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "same backend, marker session and observers as the live stream"
    )]
    pub fn prove_with_backend_markers(
        self,
        admission: &Admission,
        _proving: &impl ProvingBackend<Sink = ClearSends>,
        run: &str,
        workload: &str,
        route: &str,
        observe: impl FnMut(BlockChunkTiming, BlockChunkWire<'_>) -> PipelineResult<()>,
        emit_marker: impl FnMut(Value) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        self.streaming.prove(
            self.request,
            self.prepared,
            admission,
            (run, workload, route),
            observe,
            emit_marker,
        )
    }
}

impl AdmittedBlockProgram {
    /// Admits an ELF once under `admission` so subsequent stream runs reuse its static setup.
    pub fn admit(
        elf: Vec<u8>,
        memory: MemoryConfig,
        configuration: Configuration,
        admission: &Admission,
    ) -> PipelineResult<Self> {
        let program = BlockProgram::admit(elf, memory, configuration, admission)
            .map_err(|error| -> Box<dyn Error> { error })?;
        Ok(Self {
            program,
            requested_memory: memory,
            configuration,
        })
    }

    pub fn preprocessing(&self) -> &ProverPreprocessing<WhirBits> {
        &self.program.preprocessing
    }

    fn check_match(
        &self,
        elf: &[u8],
        memory: MemoryConfig,
        configuration: Configuration,
        admission: &Admission,
    ) -> StreamResult<()> {
        if self.program.source.elf_bytes() != elf
            || self.requested_memory != memory
            || self.configuration != configuration
            || self.program.preprocessing.verifier().admission() != admission
        {
            return Err("admitted block program does not match request".into());
        }
        Ok(())
    }

    fn into_matched(
        self,
        elf: &[u8],
        memory: MemoryConfig,
        configuration: Configuration,
        admission: &Admission,
    ) -> StreamResult<BlockProgram> {
        self.check_match(elf, memory, configuration, admission)?;
        Ok(self.program)
    }
}

impl BlockProgram {
    fn admit(
        elf: Vec<u8>,
        memory: MemoryConfig,
        configuration: Configuration,
        admission: &Admission,
    ) -> StreamResult<Self> {
        tracing::info_span!("continuation.block.pre.layout")
            .in_scope(|| check_guest_layout(&elf, memory))?;
        let (preprocessing, admitted) = ProverPreprocessing::new_advice_descriptor(
            &elf,
            memory,
            DecodeMode::DataHoles,
            (),
            configuration.ap(),
            configuration,
            admission,
        )?;
        let _span = tracing::info_span!("continuation.block.pre.program").entered();
        let (mut decoded, memory, protected) = admitted.into_parts();
        // Byte-level memory_init is only needed when building RAM from ELF bytes;
        // block_stream always supplies the admitted word image.
        decoded.memory_init = Vec::new();
        let source = BinaryJoltProgram::from_rv64_image_with_mode(
            elf,
            Vec::new(),
            decoded,
            preprocessing.bytecode().configuration().source_profile(),
            DecodeMode::DataHoles,
        );
        Ok(Self {
            source,
            preprocessing,
            memory,
            protected,
        })
    }

    fn genesis(&self, inputs: Vec<u8>, outputs: Vec<u8>) -> StreamResult<Statement> {
        genesis_statement(&self.memory, inputs, outputs)
    }
}

fn genesis_statement(
    memory: &MemoryConfig,
    inputs: Vec<u8>,
    outputs: Vec<u8>,
) -> StreamResult<Statement> {
    Ok(Statement {
        continuation: None,
        device: JoltDevice {
            memory_layout: MemoryLayout::try_new(memory)?,
            inputs,
            outputs,
            trusted_advice: Vec::new(),
            untrusted_advice: Vec::new(),
            panic: false,
        },
    })
}

#[cfg(test)]
pub(crate) fn prove_block_chunks(
    request: ProgramRequest<'_>,
    publish: impl FnMut(StreamEvent<'_>) -> PipelineResult<()>,
) -> PipelineResult<()> {
    let row = rows::continuation_advice_benchmark(request.configuration)?;
    let admission = Admission::admit(DescriptorPolicy::experimental(), &row.encode())?;
    request.run_admitted(&admission, StreamPurpose::Flat(None), publish)
}

impl ProgramRequest<'_> {
    /// Measures an admitted execution and reports each planned cut without expanding witnesses.
    /// Checks the output bytes if the request supplies them.
    #[cfg(feature = "test-utils")]
    pub fn scout_chunks(
        self,
        admission: &Admission,
        mut observe: impl FnMut(usize, &PlannedChunk) -> PipelineResult<()>,
    ) -> PipelineResult<(ScoutedExecution, Duration)> {
        let (execution, elapsed, _) = self
            .scout_chunks_with_program(admission, |prep, _, cut| {
                observe(prep.bytecode().log_K(), cut)
            })?;
        Ok((execution, elapsed))
    }

    /// Scouts the execution and returns the full admitted program so a subsequent
    /// proof can skip re-decoding and static WHIR setup.
    pub fn scout_chunks_with_program(
        self,
        admission: &Admission,
        observe: impl FnMut(
            &ProverPreprocessing<WhirBits>,
            &Statement,
            &PlannedChunk,
        ) -> PipelineResult<()>,
    ) -> PipelineResult<(ScoutedExecution, Duration, AdmittedBlockProgram)> {
        let result = self.scout(admission, observe)?;
        Ok((result.execution, result.elapsed, result.admitted))
    }
}

impl ProgramRequest<'_> {
    fn scout(
        self,
        admission: &Admission,
        mut observe: impl FnMut(
            &ProverPreprocessing<WhirBits>,
            &Statement,
            &PlannedChunk,
        ) -> PipelineResult<()>,
    ) -> PipelineResult<ScoutResult> {
        let ProgramRequest {
            program,
            public_input,
            chunk_cap,
            advice,
            expected_output,
            memory,
            configuration,
            log_T,
            ram,
            replay_cuts,
            native_scout,
        } = self;
        if replay_cuts.is_some() {
            return Err("replaying cuts requires proving the verified stream".into());
        }
        let admitted = tracing::info_span!("continuation.block.pre.admit_program")
            .in_scope(|| AdmittedBlockProgram::admit(program, memory, configuration, admission))?;
        let setup = tracing::info_span!("continuation.block.pre.builder").entered();
        let program = &admitted.program;
        let genesis = program
            .genesis(public_input, expected_output)
            .map_err(|error| -> Box<dyn Error> { error })?;
        let source = BlockSource {
            genesis: &genesis,
            source: &program.source,
            preprocessing: &program.preprocessing,
            memory: program.memory,
            protected: &program.protected,
            advice,
            native_scout: ScoutSource::from_dir(native_scout),
        };
        let parameters = program.preprocessing.registered_parameters()?;
        let builder = ram
            .builder(&program.preprocessing, &genesis, log_T, &parameters)
            .map_err(|error| -> Box<dyn Error> { error })?
            .with_untrusted_advice(advice, chunk_cap)?;
        let (cutter, _) = builder.into_scout_stages()?;
        drop(setup);
        let require_output = !genesis.device.outputs.is_empty();
        let _span = tracing::info_span!("continuation.block.pre.scout").entered();
        let next_cut =
            |chunk: usize| tracing::info_span!("continuation.block.pre.scout_cut", chunk).entered();
        let mut active = Some(next_cut(0));
        let started = Instant::now();
        let traced = cutter.plan_execution(
            |domains, image| -> PipelineResult<Scout> {
                tracing::info_span!("continuation.block.pre.scout_start")
                    .in_scope(|| source.start(domains, image))
                    .map_err(|error| -> Box<dyn Error> { error })
            },
            |scout| {
                let _span = tracing::info_span!("continuation.block.pre.halt_io").entered();
                if require_output || scout.device().panic {
                    source
                        .check_halt(scout, None)
                        .map_err(|error| -> Box<dyn Error> { error })?;
                }
                Ok(())
            },
            |cut| {
                let chunk = cut.index();
                let terminal = cut.is_terminal();
                tracing::info_span!("continuation.block.pre.size_cut", chunk)
                    .in_scope(|| observe(&program.preprocessing, &genesis, &cut))?;
                tracing::info_span!("continuation.block.pre.release_cut", chunk)
                    .in_scope(|| drop(cut));
                drop(active.take());
                if !terminal {
                    active = Some(next_cut(chunk + 1));
                }
                Ok(true)
            },
        );
        let elapsed = started.elapsed();
        let execution = traced?.ok_or("block scout stopped before the terminal cut")?;
        Ok(ScoutResult {
            execution,
            elapsed,
            admitted,
        })
    }
}

impl ProgramRequest<'_> {
    /// Proves and verifies the admitted block with one caller-supplied session.
    /// The host uses optimized CPU kernels for batches the session leaves on the CPU.
    pub fn prove_with_backend(
        self,
        admission: &Admission,
        proving: &impl ProvingBackend<Sink = ClearSends>,
    ) -> PipelineResult<()> {
        self.prove_with_backend_wire(admission, proving, |_, _| Ok(()))
    }

    /// Publishes canonical proof and certificate bytes alongside the chunk timing.
    /// The final join verifies the certificates before this method returns successfully.
    pub fn prove_with_backend_wire(
        self,
        admission: &Admission,
        proving: &impl ProvingBackend<Sink = ClearSends>,
        mut observe: impl FnMut(BlockChunkTiming, BlockChunkWire<'_>) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        self.run_stream(
            None,
            admission,
            (proving, &Fixed),
            StreamPurpose::Flat(None),
            None,
            |event| match event {
                StreamEvent::Chunk(publication) => {
                    let index = publication.timing.index;
                    observe(
                        publication.timing,
                        BlockChunkWire {
                            proof: publication.proof(index)?,
                            certificate: publication.certificate(index)?,
                        },
                    )
                }
                StreamEvent::Released => Ok(()),
            },
        )
    }

    /// Runs the shared overlapped continuation stream and `FlatDecoded` join,
    /// emitting standalone marker rows alongside chunk wire callbacks.
    #[expect(
        clippy::too_many_arguments,
        reason = "runner session metadata and both observer callbacks stay explicit"
    )]
    pub fn prove_with_backend_markers(
        self,
        admission: &Admission,
        proving: &impl ProvingBackend<Sink = ClearSends>,
        run: &str,
        workload: &str,
        route: &str,
        observe: impl FnMut(BlockChunkTiming, BlockChunkWire<'_>) -> PipelineResult<()>,
        emit_marker: impl FnMut(Value) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        self.prove_markers_inner(
            None,
            admission,
            (proving, &Fixed),
            run,
            workload,
            route,
            observe,
            emit_marker,
        )
    }

    /// Like [`Self::prove_with_backend_markers`], reusing a previously admitted
    /// [`AdmittedBlockProgram`] instead of repeating ELF decode and static WHIR setup.
    #[expect(
        clippy::too_many_arguments,
        reason = "pre-admitted program, runner session metadata, and both observer callbacks stay explicit"
    )]
    pub fn prove_with_backend_markers_admitted(
        self,
        admitted: AdmittedBlockProgram,
        admission: &Admission,
        proving: &impl ProvingBackend<Sink = ClearSends>,
        run: &str,
        workload: &str,
        route: &str,
        observe: impl FnMut(BlockChunkTiming, BlockChunkWire<'_>) -> PipelineResult<()>,
        emit_marker: impl FnMut(Value) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        self.prove_markers_inner(
            Some(PreparedBlock::owned(admitted)),
            admission,
            (proving, &Fixed),
            run,
            workload,
            route,
            observe,
            emit_marker,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "optional pre-admitted program, runner session metadata, and both observer callbacks"
    )]
    fn prove_markers_inner(
        self,
        prepared: Option<PreparedBlock<'_>>,
        admission: &Admission,
        proving: (&impl ProvingBackend<Sink = ClearSends>, &impl CutPlanner),
        run: &str,
        workload: &str,
        route: &str,
        mut observe: impl FnMut(BlockChunkTiming, BlockChunkWire<'_>) -> PipelineResult<()>,
        mut emit_marker: impl FnMut(Value) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        if rayon::current_thread_index().is_some() {
            return Err("the CPU continuation stream must run outside Rayon workers".into());
        }
        let mut marker_sink = |row: Value| emit_marker(row).map_err(|error| error.to_string());
        prove_inner(
            self,
            prepared,
            admission,
            proving,
            StreamPurpose::Flat(None),
            None,
            |source, domains, image| source.start(domains, image),
            |event| match event {
                StreamEvent::Chunk(publication) => {
                    let index = publication.timing.index;
                    observe(
                        publication.timing,
                        BlockChunkWire {
                            proof: publication.proof(index)?,
                            certificate: publication.certificate(index)?,
                        },
                    )
                }
                StreamEvent::Released => Ok(()),
            },
            Some(MarkerOutput {
                run,
                workload,
                route,
                sink: &mut marker_sink,
            }),
            #[cfg(test)]
            TestFault::None,
        )
        .map_err(|error| -> Box<dyn Error> { error })
    }

    pub(crate) fn run_admitted(
        self,
        admission: &Admission,
        purpose: StreamPurpose<'_>,
        publish: impl FnMut(StreamEvent<'_>) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        self.run_admitted_with_counters(admission, purpose, None, publish)
    }

    pub(crate) fn run_admitted_with_counters(
        self,
        admission: &Admission,
        purpose: StreamPurpose<'_>,
        counters: Option<&BaseCounters>,
        publish: impl FnMut(StreamEvent<'_>) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        self.run_stream(
            None,
            admission,
            (&CpuBackend, &Fixed),
            purpose,
            counters,
            publish,
        )
    }

    fn run_stream(
        self,
        prepared: Option<PreparedBlock<'_>>,
        admission: &Admission,
        proving: (&impl ProvingBackend<Sink = ClearSends>, &impl CutPlanner),
        purpose: StreamPurpose<'_>,
        counters: Option<&BaseCounters>,
        publish: impl FnMut(StreamEvent<'_>) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        if rayon::current_thread_index().is_some() {
            return Err("the CPU continuation stream must run outside Rayon workers".into());
        }
        prove_inner(
            self,
            prepared,
            admission,
            proving,
            purpose,
            counters,
            |source, domains, image| source.start(domains, image),
            publish,
            None,
            #[cfg(test)]
            TestFault::None,
        )
        .map_err(|error| -> Box<dyn Error> { error })
    }

    #[cfg(all(test, feature = "test-utils"))]
    fn run_with_backend(
        self,
        admission: &Admission,
        proving: &impl ProvingBackend<Sink = ClearSends>,
        purpose: StreamPurpose<'_>,
        publish: impl FnMut(StreamEvent<'_>) -> PipelineResult<()>,
    ) -> PipelineResult<()> {
        self.run_stream(None, admission, (proving, &Fixed), purpose, None, publish)
    }

    #[cfg(test)]
    fn prove(
        self,
        admission: &Admission,
        proving: &impl ProvingBackend<Sink = ClearSends>,
        purpose: StreamPurpose<'_>,
        start: impl FnOnce(&BlockSource<'_>, RecordDomains, &[(u64, u64)]) -> StreamResult<Scout> + Send,
        publish: impl FnMut(StreamEvent<'_>) -> PipelineResult<()>,
    ) -> StreamResult<()> {
        prove_inner(
            self,
            None,
            admission,
            (proving, &Fixed),
            purpose,
            None,
            start,
            publish,
            None,
            TestFault::None,
        )
    }

    #[cfg(test)]
    pub(crate) fn prove_with_fault(
        self,
        admission: &Admission,
        proving: &impl ProvingBackend<Sink = ClearSends>,
        publish: impl FnMut(StreamEvent<'_>) -> PipelineResult<()>,
        mut emit_marker: impl FnMut(Value) -> PipelineResult<()>,
        fault: TestFault,
    ) -> StreamResult<()> {
        let mut marker_sink = |row: Value| emit_marker(row).map_err(|error| error.to_string());
        prove_inner(
            self,
            None,
            admission,
            (proving, &Fixed),
            StreamPurpose::Flat(None),
            None,
            |source, domains, image| source.start(domains, image),
            publish,
            Some(MarkerOutput {
                run: "c3-fault",
                workload: "block_stream_fault",
                route: "cpu_stream",
                sink: &mut marker_sink,
            }),
            fault,
        )
    }
}

#[derive(Clone, Copy)]
pub(super) enum ScoutSource<'a> {
    Interpreter,
    PrebuiltDir(&'a Path),
}

impl<'a> ScoutSource<'a> {
    pub(super) const fn from_dir(dir: Option<&'a Path>) -> Self {
        match dir {
            Some(dir) => Self::PrebuiltDir(dir),
            None => Self::Interpreter,
        }
    }
}

struct NativeScoutStatus {
    used_native: bool,
    reason: &'static str,
    load_ms: f64,
    interp_ms: f64,
}

struct BlockSource<'a> {
    genesis: &'a Statement,
    source: &'a BinaryJoltProgram,
    preprocessing: &'a ProverPreprocessing<WhirBits>,
    memory: MemoryConfig,
    protected: &'a ProtectedWords,
    advice: &'a [u8],
    native_scout: ScoutSource<'a>,
}

impl BlockSource<'_> {
    fn tracer(&self) -> SourceTracerBackend {
        let bytecode = self.preprocessing.bytecode();
        SourceTracerBackend::for_bytecode(bytecode, DecodeMode::DataHoles)
            .with_protected_words(self.protected.clone())
    }

    fn inputs(&self) -> TraceInputs {
        TraceInputs::new(
            self.genesis.device.inputs.clone(),
            self.advice.to_vec(),
            Vec::new(),
            self.memory,
        )
    }

    fn start(&self, domains: RecordDomains, image: &[(u64, u64)]) -> StreamResult<Scout> {
        let (scout, status) = self.start_with_mode(domains, image)?;
        tracing::info_span!(
            "continuation.block.pre.native_scout",
            used_native = status.used_native,
            reason = status.reason,
            load_ms = status.load_ms,
            interp_ms = status.interp_ms,
        )
        .in_scope(|| {});
        Ok(scout)
    }

    fn start_with_mode(
        &self,
        domains: RecordDomains,
        image: &[(u64, u64)],
    ) -> StreamResult<(Scout, NativeScoutStatus)> {
        match self.native_scout {
            ScoutSource::Interpreter => {
                let interp_started = Instant::now();
                let scout = self.tracer().start_interpreter_scout(
                    self.source,
                    self.inputs(),
                    domains,
                    Some(image),
                )?;
                let interp_ms = interp_started.elapsed().as_secs_f64() * 1e3;
                Ok((
                    scout,
                    NativeScoutStatus {
                        used_native: false,
                        reason: "interpreter",
                        load_ms: 0.0,
                        interp_ms,
                    },
                ))
            }
            #[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
            ScoutSource::PrebuiltDir(dir) => {
                let load_started = Instant::now();
                let program = tracing::info_span!("continuation.native_scout.load")
                    .in_scope(|| {
                        NativeSegmentProgram::load_prebuilt_dir(
                            dir,
                            self.source,
                            DecodeMode::DataHoles,
                            self.preprocessing.bytecode(),
                            Some(self.protected.clone()),
                            &domains,
                            NativeSegmentOptions::default(),
                        )
                    })
                    .map_err(|error| -> Box<dyn Error + Send + Sync> {
                        match error {
                            TranspileError::WorkerPanicked(reason) => {
                                Box::new(ScoutWorkerPanic(reason))
                            }
                            other => Box::new(other),
                        }
                    })?;
                let scout = program.start_with_ram(self.inputs(), Some(image))?;
                let load_ms = load_started.elapsed().as_secs_f64() * 1e3;
                Ok((
                    scout,
                    NativeScoutStatus {
                        used_native: true,
                        reason: "prebuilt",
                        load_ms,
                        interp_ms: 0.0,
                    },
                ))
            }
            #[cfg(not(all(unix, any(target_arch = "aarch64", target_arch = "x86_64"))))]
            ScoutSource::PrebuiltDir(_) => Err(
                "prebuilt native scout is only supported on unix x86_64 and aarch64 targets".into(),
            ),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "stream assembly keeps builder, start callback, optional prestarted scout, planner, counters, and publisher explicit"
    )]
    fn assemble_stream<P: CutPlanner>(
        self,
        builder: ChunkBuilder<'_, WhirBits>,
        start: impl FnOnce(&Self, RecordDomains, &[(u64, u64)]) -> StreamResult<Scout> + Send,
        planner: &P,
        #[cfg(feature = "cuda-plan")] prestarted: Option<PreStartedScout>,
        purpose: StreamPurpose<'_>,
        expected: Option<&[ChunkCut]>,
        counters: Option<&BaseCounters>,
        publish: &mut dyn FnMut(PreparedChunk<P::Plan>) -> StreamResult<()>,
    ) -> StreamResult<()> {
        let (cutter, mut assembler) = builder.into_scout_stages()?;
        let profiled = matches!(purpose, StreamPurpose::Profiled(_));
        let (execution, recursive) = match purpose {
            StreamPurpose::Flat(execution) => (execution, false),
            StreamPurpose::Recursive | StreamPurpose::Profiled(_) => (None, true),
        };
        let (preprocessing, genesis) = (self.preprocessing, self.genesis);
        let assembly = tracing::info_span!("continuation.block.assemble");
        let mut assemble = |cut: PlannedChunk, release: &mut dyn FnMut()| -> StreamResult<()> {
            let active = assembly.enter();
            let chunk = tracing::info_span!(
                "continuation.block.assemble_chunk",
                chunk = cut.index(),
                start_ns = monotonic_ns()
            )
            .entered();
            let geometry = ChunkCut::from(cut.geometry());
            if let Some(cuts) = expected {
                geometry.check_geometry(cut.index(), cuts)?;
            }
            if recursive && cut.is_terminal() {
                check_chunks(cut.index() + 1)?;
            }
            let declared = cut.declared_profile().cloned();
            if profiled && declared.is_none() {
                return Err(CutRefusal {
                    index: cut.index(),
                    check: "missing planned capacities".into(),
                }
                .into());
            }
            let (plan, witness) =
                planner.plan_and_assemble(preprocessing, genesis, cut, |cut| {
                    assembler.assemble_planned(cut, release).map_err(Into::into)
                })?;
            let (plan, witness) = assembler.run_in_expansion_pool(|| {
                planner.prepare(&plan, &witness);
                (plan, witness)
            });
            drop(chunk);
            drop(active);
            publish((witness, geometry, declared, plan))
        };
        #[cfg(feature = "cuda-plan")]
        if let Some(mut prestarted) = prestarted {
            drop(cutter);
            drop(start);
            let expanded = (|| -> StreamResult<()> {
                let Some(receive) = prestarted.receive.as_ref() else {
                    return Err("missing prestarted scout channel".into());
                };
                loop {
                    let wait = tracing::info_span!("continuation.block.plan_wait", chunk = Empty)
                        .entered();
                    let Ok(cut) = receive.recv() else {
                        break;
                    };
                    let _ = wait.record("chunk", cut.index());
                    drop(wait);
                    assemble(cut, &mut || {})?;
                }
                Ok(())
            })();
            if expanded.is_err() {
                prestarted.cancel.store(true, Ordering::Release);
            }
            drop(prestarted.receive.take());
            expanded?;
            tracing::info_span!("continuation.block.trace_join")
                .in_scope(|| prestarted.done.recv())
                .map_err(|_| "block scout panicked")??;
            return Ok(());
        }
        let cutter = if !profiled && expected.is_none() {
            cutter.with_chunk0_streaming()
        } else {
            cutter
        };
        let dispatch = tracing::dispatcher::get_default(Clone::clone);
        let panic_context = WorkerPanicContext::current();
        // Buffered cuts own immutable RAM versions. Only the rendezvous path
        // holds the scout at the boundary until the assembler releases RAM.
        let (send, receive) = sync_channel::<PlannedChunk>(P::BUFFERED_CUTS);
        let (release_ram, wait_ram) = sync_channel(0);
        thread::scope(|scope| {
            let trace = scope.spawn(move || {
                panic_context.in_scope(|| {
                    tracing::dispatcher::with_default(&dispatch, || {
                        let _span = tracing::info_span!(
                            "continuation.block.trace",
                            start_ns = monotonic_ns()
                        )
                        .entered();
                        let execution = RefCell::new(execution);
                        cutter.plan_execution(
                            |domains, image| {
                                let scout = start(&self, domains, image)?;
                                if let Some(counters) = counters {
                                    counters.record_execution_start();
                                }
                                Ok(scout)
                            },
                            |scout| self.check_halt(scout, execution.borrow_mut().as_deref_mut()),
                            |cut| {
                                if let Some(counters) = counters {
                                    counters.record_cut_ready(cut.admitted_rows() as u64);
                                }
                                if let Some(execution) = execution
                                    .borrow_mut()
                                    .as_deref_mut()
                                    .filter(|_| !cut.is_terminal())
                                {
                                    execution.count_rows(cut.admitted_rows())?;
                                }
                                tracing::info_span!(
                                    "continuation.block.trace_wait",
                                    chunk = cut.index(),
                                    start_ns = monotonic_ns()
                                )
                                .in_scope(|| {
                                    send.send(cut).map_err(|_| "chunk assembler stopped")?;
                                    if P::BUFFERED_CUTS == 0 {
                                        wait_ram.recv().map_err(|_| "chunk assembler stopped")?;
                                    }
                                    Ok::<_, &'static str>(())
                                })?;
                                Ok::<_, Box<dyn Error + Send + Sync>>(true)
                            },
                        )
                    })
                })
            });
            let expanded = (move || -> StreamResult<()> {
                loop {
                    let wait = tracing::info_span!("continuation.block.plan_wait", chunk = Empty)
                        .entered();
                    let Ok(cut) = receive.recv() else {
                        break;
                    };
                    let _ = wait.record("chunk", cut.index());
                    drop(wait);
                    assemble(cut, &mut || {
                        if P::BUFFERED_CUTS == 0 {
                            let _ = release_ram.send(());
                        }
                    })?;
                }
                Ok(())
            })();
            let traced =
                tracing::info_span!("continuation.block.trace_join").in_scope(|| trace.join());
            expanded?;
            let _ = traced.map_err(|_| "block scout panicked")??;
            Ok(())
        })
    }

    fn check_halt(
        &self,
        scout: &Scout,
        execution: Option<&mut FixtureExecution>,
    ) -> StreamResult<()> {
        let device = scout.device();
        let expected = &self.genesis.device;
        if device.panic {
            return Err("an advised terminal chunk must end at a SUCCESS halt".into());
        }
        if device.inputs != expected.inputs
            || device.trusted_advice != expected.trusted_advice
            || device.outputs != expected.outputs
            || device.memory_layout != expected.memory_layout
        {
            return Err("trace public I/O differs from statement".into());
        }
        if let Some(execution) = execution {
            let rows = scout
                .dimensions()
                .trace_length
                .checked_sub(execution.rows)
                .ok_or("fixture row count exceeds execution")?;
            execution.count_rows(rows)?;
            execution.check_halt(self.preprocessing.bytecode(), scout.checkpoint().pc)?;
        }
        Ok(())
    }
}

#[cfg(test)]
pub(crate) mod tests;
