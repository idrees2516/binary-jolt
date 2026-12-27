//! Prove a jeth block via the shared resident continuation stream/join path
//! (`--flat`) or verify its recursion root (`ELF ...` / `--export`).

#![expect(
    clippy::print_stdout,
    reason = "the benchmark runner emits structured JSON timing and marker records"
)]

#[path = "prove_block/cuts.rs"]
mod cuts;
#[path = "prove_block/events.rs"]
mod events;
#[path = "prove_block/options.rs"]
mod options;
#[cfg(any(feature = "cuda", test))]
#[path = "prove_block/pool.rs"]
mod pool;
#[path = "shared/run_scope.rs"]
mod run_scope;

use std::{
    collections::VecDeque,
    env,
    ffi::OsString,
    fs::{self, File},
    io::{BufWriter, Read, Result as IoResult, Write},
    iter,
    path::{Path, PathBuf},
    thread::{self, Builder, ScopedJoinHandle},
    time::Instant,
};

use binary_jolt_arith::{Addon, Configuration, LOG_T_MAX};
#[cfg(feature = "cuda")]
use binary_jolt_cuda::{
    continuation_plan::{AdvisedCut, StrictReleaseStreamPlan},
    prefer_eager_module_loading, virtual_operand_capability, CudaBackend, DeviceHandles,
    RELEASE_CONFIGURATION,
};
use binary_jolt_prover::{
    profiling::{Profile, SpanProfiler},
    prover::{ClearSends, CpuBackend, ProvingBackend},
};
use binary_jolt_recursion::{
    ethblock_memory::{expected_output_bytes, RESULT_BYTES},
    guest::CensusGuestBuilder,
    pin_host_allocator, prove_program_with_backends, BlockChunkTiming, BlockChunkWire,
    ChunkBackend, ChunkSource, CpuNodeProver, CutRefusal, NodeProver, PipelineResult,
    PrebuiltGuest, ProgramRequest, ProofEvent, ScoutRetentionOutcome, ETHEREUM_BLOCK_MEMORY,
};
#[cfg(feature = "cuda")]
use binary_jolt_recursion::{GpuNodeProver, ScoutedBlock};
#[cfg(any(feature = "cuda", test))]
use binary_jolt_recursion::{ScoutRetention, DEFAULT_SCOUT_RETENTION_MAX_BYTES};
use binary_jolt_verifier::{
    admission::{
        descriptor::rows::{self, RV64IM_ALL_XBIGINT, RV64IM_ZICCLSM_XKECCAK},
        Admission, DescriptorPolicy,
    },
    format::FORMAT_EPOCH,
    HashSuite,
};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::{advice::AdviceRegion, statement::TraceExponent};
use clap::Parser;
use cuts::{Inputs, Manifest};
use events::Events;
use options::{Args, BuildNodeGuestArgs, Row};
use run_scope::policy_name;
use serde_json::{json, Value};
use tracing::{
    dispatcher::{self, DefaultGuard},
    info_span,
};

fn main() -> PipelineResult<()> {
    // SAFETY: first statement of `main` in a standalone binary with no
    // library-constructor threads, before spawning any thread or calling CUDA.
    let _ = unsafe { pin_host_allocator() };
    #[cfg(feature = "cuda")]
    {
        // SAFETY: before any thread or CUDA call; `pin_host_allocator` is single-threaded.
        let _ = unsafe { prefer_eager_module_loading() };
    }
    let started = Instant::now();
    let args: Vec<OsString> = env::args_os().skip(1).collect();
    if try_run_flat(&args, started)? {
        return Ok(());
    }
    if try_build_node_guest(&args, started)? {
        return Ok(());
    }
    let args = Args::parse();
    if args.cuda {
        #[cfg(feature = "cuda")]
        {
            return run_recursive(
                ChunkBackend::Cuda {
                    ordinal: 0,
                    retain_scout: args.retain_scout,
                },
                args,
                GpuNodeProver::default(),
            );
        }
        #[cfg(not(feature = "cuda"))]
        return Err("prove_block --cuda requires building with --features cuda".into());
    }
    run_recursive(ChunkBackend::Cpu, args, CpuNodeProver)
}

fn try_build_node_guest(args: &[OsString], started: Instant) -> PipelineResult<bool> {
    if args.first().is_none_or(|arg| arg != "build-node-guest") {
        return Ok(false);
    }
    let cli = BuildNodeGuestArgs::parse_from(
        iter::once(OsString::from("prove_block build-node-guest"))
            .chain(args.iter().skip(1).cloned()),
    );
    let temp_target;
    let target = if let Some(path) = cli.target {
        path
    } else if let Some(dir) = env::var_os("CARGO_TARGET_DIR") {
        PathBuf::from(dir).join("rv64im-node-guest")
    } else {
        temp_target = tempfile::tempdir()?;
        temp_target.path().to_path_buf()
    };
    let llvm_objdump = if let Some(path) = cli.llvm_objdump {
        path
    } else {
        CensusGuestBuilder::default_llvm_objdump()?
    };
    let builder = CensusGuestBuilder {
        target,
        build_runner: cli.build_runner,
        llvm_objdump,
    };
    let manifest = builder.write_dir(&cli.output, cli.chunk_cap)?;
    println!(
        "{}",
        json!({
            "kind": "node_guest",
            "output": cli.output,
            "format_epoch": manifest.format_epoch,
            "chunk_cap": manifest.chunk_cap,
            "node_descriptor_digest": manifest.node_descriptor_digest,
            "node_key_digest": manifest.node_key_digest,
            "elf_sha256": manifest.elf_sha256,
            "traps_sha256": manifest.traps_sha256,
            "key_sha256": manifest.key_sha256,
            "build_record_sha256": manifest.build_record_sha256,
            "elapsed_seconds": started.elapsed().as_secs_f64(),
        })
    );
    Ok(true)
}

fn load_recursive_guest(
    directory: &Path,
    cap: u32,
    args: &Args,
    events: &Events,
    run: &mut Value,
) -> PipelineResult<PrebuiltGuest> {
    let guest = PrebuiltGuest::load_dir(directory, cap)?;
    #[cfg(feature = "cuda")]
    if args.cuda {
        pool::configure_cuda_pool()?;
    }
    if args.events.is_some() {
        run["threads"] = json!(rayon::current_num_threads());
        events.write(run)?;
    }
    Ok(guest)
}

fn run_recursive(
    chunk_backend: ChunkBackend,
    args: Args,
    prover: impl NodeProver,
) -> PipelineResult<()> {
    let (files, [output]) = args
        .paths
        .split_last_chunk::<1>()
        .ok_or("missing output directory")?;
    fs::create_dir_all(output)?;
    let events = Events::new(args.events.as_ref().map(File::create).transpose()?);
    let scope = args.scope()?;
    let (policy, profile) = args.supported_policy(scope.base.selected_row(), scope.log_t)?;
    let advice;
    let mut inputs = None;
    let mut replay = None;
    let chunks = match (args.export.as_deref(), files) {
        (Some(directory), []) => ChunkSource::Export(directory),
        (None, [elf, input, expected]) => {
            let native_scout = args
                .native_scout
                .as_deref()
                .ok_or("missing --native-scout DIR")?;
            let program = fs::read(elf)?;
            let input = fs::read(input)?;
            let expected_output = fs::read(expected)?;
            if args.export_cuts.is_some() || args.replay_cuts.is_some() {
                let digests = Inputs::new(&program, &input, &expected_output);
                if let Some(directory) = &args.replay_cuts {
                    replay = Some(Manifest::read(
                        directory,
                        &digests,
                        scope.chunk_cap,
                        &events,
                    )?);
                }
                inputs = Some(digests);
            }
            advice = postcard::to_stdvec(&input)?;
            drop(input);
            let expected_output = expected_output_bytes(
                &expected_output,
                usize::try_from(ETHEREUM_BLOCK_MEMORY.max_output_size)? - RESULT_BYTES,
            )?;
            let request = ProgramRequest {
                program,
                advice: &advice,
                expected_output,
                memory: ETHEREUM_BLOCK_MEMORY,
                configuration: scope.configuration,
                public_input: Vec::new(),
                chunk_cap: scope.chunk_cap,
                log_T: scope.log_t,
                ram: Default::default(),
                replay_cuts: replay
                    .as_ref()
                    .map(|plan| (&plan.memory_layout, plan.chunks.as_slice())),
                native_scout: Some(native_scout),
            };
            match &profile {
                Some(profile) => ChunkSource::Profiled(request, profile),
                None => ChunkSource::Stream(request),
            }
        }
        _ => return Err("provide ELF INPUT EXPECTED or --export DIR".into()),
    };
    let directory = args.export_cuts.as_ref().unwrap_or(output);
    fs::create_dir_all(directory)?;
    if let Some(source) = &args.replay_cuts {
        if source.canonicalize()? == directory.canonicalize()? {
            return Err("replay output must be separate from the control export".into());
        }
    }
    let chunk_route = if args.export.is_some() {
        "export"
    } else {
        chunk_backend.route()
    };
    let node_route = prover.route();
    let retained_scout = args.retain_scout && args.export.is_none();
    let mut run = json!({
        "kind": "run",
        "cuda_chunks": args.cuda && args.export.is_none(),
        "cuda_nodes": args.cuda,
        "retained_scout": retained_scout,
        "chunk_route": chunk_route,
        "node_route": node_route,
        "experimental": args.row == Row::Benchmark,
        "chunk_admission": policy_name(*scope.base.policy()), "node_admission": "release",
        "log_t": scope.log_t, "chunk_cap": scope.chunk_cap,
        "base_digest": hex::encode(scope.base.selected_row().digest().0),
        "node_digest": hex::encode(scope.node.digest().0),
        "source": if args.export.is_some() { "export" } else if replay.is_some() { "replay" } else { "stream" },
        "capacity_policy": policy,
        "run_profile": profile.as_ref().map(|p| p.run.capacities().iter().map(|(ty, n)| [u32::from(ty.id()), n]).collect::<Vec<_>>()),
        "block": inputs.as_ref().map(|digests| &digests.input),
    });
    let profiler = SpanProfiler::install()?;
    let started = Instant::now();
    let guest = load_recursive_guest(&args.node_guest, scope.chunk_cap, &args, &events, &mut run)?;
    let mut nodes = 0usize;
    let mut observed = Vec::new();
    let result = prove_program_with_backends(
        chunks,
        chunk_backend,
        &scope.base,
        &scope.node,
        guest,
        prover,
        |event| {
            match event {
                ProofEvent::Chunk {
                    index,
                    route,
                    proof,
                    context,
                    request,
                    cut,
                    records,
                    memory_layout,
                    native_key,
                    prove_seconds,
                    verify_seconds,
                    ..
                } => {
                    events.write(&json!({
                        "kind": "chunk", "index": index, "route": route,
                        "proof_bytes": proof.len(),
                        "request_bytes": request.len(), "context_bytes": context.len(),
                        "cut": cut, "native_key": hex::encode(native_key),
                        "capacities": records.iter().map(|e| [u32::from(e.ty().id()), e.capacity()]).collect::<Vec<_>>(),
                        "prove_seconds": prove_seconds, "verify_seconds": verify_seconds,
                    }))?;
                    if let (Some(control), Some(plan)) = (&args.replay_cuts, &replay) {
                        plan.check_request(policy, control, index, context, request)?;
                    }
                    fs::write(output.join(format!("chunk-{index}.bin")), proof)?;
                    cuts::write_request(directory, index, context, request)?;
                    if inputs.is_some() {
                        observed.push(*cut);
                    }
                    if !cut.role.has_output() {
                        if let Some(inputs) = inputs.take() {
                            let manifest = Manifest {
                                inputs,
                                format_epoch: FORMAT_EPOCH,
                                capacity_policy: policy,
                                memory_layout: memory_layout.clone(),
                                chunks: std::mem::take(&mut observed),
                            };
                            manifest.write(directory, scope.chunk_cap)?;
                        }
                        cuts::write_index(directory, index + 1)?;
                    }
                }
                ProofEvent::BaseStreamReleased => events.write(&json!({
                    "kind": "base_stream_released",
                }))?,
                ProofEvent::NodeAttempt(attempt) => events.node(attempt)?,
                ProofEvent::RootVerified { verify_seconds } => events.write(&json!({
                    "kind": "root", "verify_seconds": verify_seconds,
                }))?,
                ProofEvent::Node {
                    interval: (start, end),
                    frame,
                    expanded_rows,
                } => {
                    nodes += 1;
                    let name = format!("node-{start}-{end}");
                    fs::write(output.join(format!("{name}.frame")), frame)?;
                    println!(
                        "{}",
                        json!({
                            "kind": "node", "name": name, "expanded_rows": expanded_rows,
                            "elapsed_seconds": started.elapsed().as_secs_f64(),
                        })
                    );
                }
            }
            Ok(())
        },
    );
    if let Err(error) = &result {
        if let (Some(plan), Some(refusal)) = (&replay, error.downcast_ref::<CutRefusal>()) {
            cuts::log_refusal(&events, &plan.inputs.input, refusal)?;
        }
    }
    let root = result?;
    let elapsed = started.elapsed();
    let profile = profiler.finish(elapsed);
    events.summary(root.chunks.len())?;
    fs::write(output.join("root.frame"), &root.root.frame)?;
    let mut summary = json!({
        "kind": "block", "root_verified": true, "nodes": nodes,
        "retained_scout": retained_scout,
        "chunk_route": chunk_route, "node_route": node_route,
        "threads": rayon::current_num_threads(),
        "experimental": args.row == Row::Benchmark,
        "chunk_admission": policy_name(*scope.base.policy()), "node_admission": "release",
        "log_t": scope.log_t, "chunk_cap": scope.chunk_cap,
        "base_digest": hex::encode(scope.base.selected_row().digest().0),
        "node_digest": hex::encode(scope.node.digest().0),
        "chunks": root.interval.receipt().end,
        "interval": [root.interval.receipt().start, root.interval.receipt().end],
        "elapsed_seconds": elapsed.as_secs_f64(),
    });
    if let Some(path) = &args.perfetto {
        profile.write_perfetto_json(path)?;
        summary["perfetto_trace"] = json!(path);
    }
    profile.add_to(&mut summary)?;
    events.write(&summary)?;
    println!("{summary}");
    Ok(())
}

#[derive(Parser)]
#[command(
    bin_name = "prove_block --flat",
    about = "Prove and verify a flat continuation stream"
)]
struct FlatArgs {
    #[arg(long)]
    release: bool,
    /// Stream strict release cuts as they arrive (mask 63, log T 26).
    #[arg(long)]
    cuda: bool,
    /// Size the whole block and retain bounded replay data and RAM through CUDA setup.
    #[arg(long, requires = "cuda", overrides_with = "no_retain_scout")]
    retain_scout: bool,
    /// Size the whole block, discard the plans and execute again for proving.
    #[arg(long, requires = "cuda", overrides_with = "retain_scout")]
    no_retain_scout: bool,
    /// Select whole-block retention with this byte limit (default 8 GiB).
    /// Exceeding the limit falls back to two passes.
    #[arg(long, requires = "cuda", conflicts_with = "no_retain_scout")]
    retain_scout_max_bytes: Option<u64>,
    #[arg(long)]
    verify_parity: bool,
    #[arg(long, default_value = "sha3_256", value_parser = parse_suite)]
    suite: HashSuite,
    #[arg(long, default_value_t = 26, value_parser = clap::value_parser!(u8).range(1..=i64::from(LOG_T_MAX)))]
    log_t: u8,
    #[arg(long, default_value_t = size_of::<u64>())]
    phase_bytes: usize,
    #[arg(long)]
    configuration_mask: Option<u16>,
    #[arg(long)]
    markers_out: Option<PathBuf>,
    #[arg(long, value_name = "PATH")]
    perfetto: Option<PathBuf>,
    /// Directory holding the prebuilt native scout object and manifest.
    #[arg(long, value_name = "DIR")]
    native_scout: Option<PathBuf>,
    elf: PathBuf,
    input: PathBuf,
    expected: PathBuf,
    output: Option<PathBuf>,
}

fn parse_suite(value: &str) -> Result<HashSuite, &'static str> {
    match value {
        "sha3_256" => Ok(HashSuite::Sha3_256),
        "keccak256" => Ok(HashSuite::Keccak256),
        _ => Err("expected sha3_256 or keccak256"),
    }
}

impl FlatArgs {
    fn configuration(&self) -> PipelineResult<Configuration> {
        Ok(match self.configuration_mask {
            Some(mask) => Configuration::from_mask(mask).ok_or("invalid --configuration-mask")?,
            None if self.release => RV64IM_ALL_XBIGINT,
            None => RV64IM_ZICCLSM_XKECCAK.with(Addon::Xbigint),
        })
    }
}

#[cfg(any(feature = "cuda", test))]
#[derive(Debug, PartialEq, Eq)]
enum CudaScout {
    Stream,
    Whole(ScoutRetention),
}

#[cfg(any(feature = "cuda", test))]
impl FlatArgs {
    fn cuda_scout(&self, configuration: Configuration) -> CudaScout {
        if self.cuda
            && self.release
            && configuration == RV64IM_ALL_XBIGINT
            && self.log_t == 26
            && !self.retain_scout
            && !self.no_retain_scout
            && self.retain_scout_max_bytes.is_none()
        {
            CudaScout::Stream
        } else {
            CudaScout::Whole(self.scout_retention())
        }
    }

    fn scout_retention(&self) -> ScoutRetention {
        if !self.cuda || (self.no_retain_scout && !self.retain_scout) {
            ScoutRetention::Disabled
        } else {
            let max_bytes = self
                .retain_scout_max_bytes
                .unwrap_or(DEFAULT_SCOUT_RETENTION_MAX_BYTES);
            ScoutRetention::Bounded { max_bytes }
        }
    }
}

struct FlatRun<'a> {
    started: Instant,
    startup: SpanProfiler,
    guard: DefaultGuard,
    retention: ScoutRetentionOutcome,
    output: Option<&'a Path>,
    perfetto: Option<&'a Path>,
    baseline: Option<VecDeque<BaselineChunk>>,
    markers: Option<BufWriter<File>>,
}

enum FlatSource<'a> {
    Live(Box<ProgramRequest<'a>>),
    #[cfg(feature = "cuda")]
    Scouted(Box<ScoutedBlock<'a>>),
}

fn admit_flat(
    configuration: Configuration,
    suite: HashSuite,
    release: bool,
) -> PipelineResult<Admission> {
    if release {
        let row = rows::scoped_eth_block_for(configuration, suite)?;
        return Ok(Admission::admit(
            DescriptorPolicy::release(),
            &row.encode(),
        )?);
    }
    if suite != HashSuite::Sha3_256 {
        return Err("experimental continuation rows require --suite sha3_256".into());
    }
    let row = rows::continuation_advice_benchmark(configuration)?;
    Ok(Admission::admit(
        DescriptorPolicy::experimental(),
        &row.encode(),
    )?)
}

fn encode_postcard_varint(mut value: usize) -> ([u8; 10], usize) {
    let mut buf = [0_u8; 10];
    let mut len = 0_usize;
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        if value == 0 {
            buf[len] = byte;
            len += 1;
            break;
        }
        buf[len] = byte | 0x80;
        len += 1;
    }
    (buf, len)
}

fn read_framed_advice(path: &Path) -> Result<Vec<u8>, String> {
    let mut file = File::open(path).map_err(|error| error.to_string())?;
    let expected = file
        .metadata()
        .ok()
        .and_then(|meta| usize::try_from(meta.len()).ok());
    if let Some(len) = expected {
        let (prefix, prefix_len) = encode_postcard_varint(len);
        let mut framed = Vec::new();
        if prefix_len
            .checked_add(len)
            .is_some_and(|total| framed.try_reserve_exact(total).is_ok())
        {
            framed.extend_from_slice(&prefix[..prefix_len]);
            let read = file
                .read_to_end(&mut framed)
                .map_err(|error| error.to_string())?;
            if read == len {
                return Ok(framed);
            }
            return postcard::to_stdvec(&framed[prefix_len..]).map_err(|error| error.to_string());
        }
    }
    let mut input = Vec::new();
    let _ = file
        .read_to_end(&mut input)
        .map_err(|error| error.to_string())?;
    postcard::to_stdvec(&input).map_err(|error| error.to_string())
}

fn join_reader(
    handle: IoResult<ScopedJoinHandle<'_, Result<Vec<u8>, String>>>,
    panic_message: &'static str,
) -> PipelineResult<Vec<u8>> {
    let handle = handle?;
    if let Ok(result) = handle.join() {
        result.map_err(Into::into)
    } else {
        Err(panic_message.into())
    }
}

struct FlatInputs<T> {
    program: Vec<u8>,
    advice: Vec<u8>,
    expected_raw: Vec<u8>,
    foreground: T,
}

fn load_flat_inputs<E, A, X, F, T>(
    read_elf: E,
    read_advice: A,
    read_expected: X,
    prepare_foreground: F,
) -> PipelineResult<FlatInputs<T>>
where
    E: FnOnce() -> Result<Vec<u8>, String> + Send,
    A: FnOnce() -> Result<Vec<u8>, String> + Send,
    X: FnOnce() -> Result<Vec<u8>, String> + Send,
    F: FnOnce() -> PipelineResult<T>,
{
    thread::scope(|scope| {
        let elf_handle = Builder::new().spawn_scoped(scope, read_elf);
        let advice_handle = Builder::new().spawn_scoped(scope, read_advice);
        let expected_handle = Builder::new().spawn_scoped(scope, read_expected);
        let foreground = prepare_foreground();
        let expected = join_reader(expected_handle, "expected-output reader thread panicked");
        let advice = join_reader(advice_handle, "advice reader thread panicked");
        let program = join_reader(elf_handle, "ELF reader thread panicked");
        let foreground = foreground?;
        let expected_raw = expected?;
        let advice = advice?;
        let program = program?;
        Ok(FlatInputs {
            program,
            advice,
            expected_raw,
            foreground,
        })
    })
}

fn try_run_flat(argv: &[OsString], started: Instant) -> PipelineResult<bool> {
    if argv.first().is_none_or(|arg| arg != "--flat") {
        return Ok(false);
    }
    let startup = SpanProfiler::default();
    let guard = startup.scoped_prefix("continuation.block.pre.");
    let cli = info_span!("continuation.block.pre.cli").entered();
    let args = FlatArgs::try_parse_from(argv)?;
    let native_scout = args
        .native_scout
        .as_deref()
        .ok_or("missing --native-scout DIR")?;
    let configuration = args.configuration()?;
    drop(cli);

    let dispatch = dispatcher::get_default(Clone::clone);
    let loaded = load_flat_inputs(
        || {
            dispatcher::with_default(&dispatch, || {
                info_span!("continuation.block.pre.elf_read")
                    .in_scope(|| fs::read(&args.elf).map_err(|error| error.to_string()))
            })
        },
        || {
            dispatcher::with_default(&dispatch, || {
                info_span!("continuation.block.pre.advice")
                    .in_scope(|| read_framed_advice(&args.input))
            })
        },
        || {
            dispatcher::with_default(&dispatch, || {
                info_span!("continuation.block.pre.expected")
                    .in_scope(|| fs::read(&args.expected).map_err(|error| error.to_string()))
            })
        },
        || {
            #[cfg(feature = "cuda")]
            if args.cuda {
                info_span!("continuation.block.pre.pool").in_scope(pool::configure_cuda_pool)?;
            }
            info_span!("continuation.block.pre.admission")
                .in_scope(|| admit_flat(configuration, args.suite, args.release))
        },
    )?;
    let FlatInputs {
        program,
        advice,
        expected_raw,
        foreground: admission,
    } = loaded;
    let expected_output = expected_output_bytes(&expected_raw, args.phase_bytes)?;
    let markers = {
        let _span = info_span!("continuation.block.pre.output").entered();
        if let Some(output) = &args.output {
            fs::create_dir_all(output)?;
        }
        args.markers_out
            .as_deref()
            .map(open_marker_sink)
            .transpose()?
    };
    let request = info_span!("continuation.block.pre.request").in_scope(|| ProgramRequest {
        program,
        public_input: Vec::new(),
        advice: &advice,
        chunk_cap: 256,
        expected_output,
        memory: ETHEREUM_BLOCK_MEMORY,
        configuration,
        log_T: args.log_t,
        ram: Default::default(),
        replay_cuts: None,
        native_scout: Some(native_scout),
    });
    let baseline = if args.verify_parity {
        let _span = info_span!("continuation.block.pre.parity").entered();
        Some(cpu_baseline(request.clone(), &admission)?)
    } else {
        None
    };

    let run = FlatRun {
        started,
        startup,
        guard,
        retention: ScoutRetentionOutcome::Disabled,
        output: args.output.as_deref(),
        perfetto: args.perfetto.as_deref(),
        baseline,
        markers,
    };
    #[cfg(feature = "cuda")]
    if args.cuda {
        let scout = args.cuda_scout(configuration);
        run_flat_cuda(request, &admission, args.release, scout, run)?;
        return Ok(true);
    }
    #[cfg(not(feature = "cuda"))]
    if args.cuda {
        return Err("prove_block --flat --cuda requires building with --features cuda".into());
    }

    run_flat_with_backend(
        FlatSource::Live(Box::new(request)),
        &admission,
        &CpuBackend,
        "cpu_stream",
        run,
    )?;
    Ok(true)
}

#[cfg(feature = "cuda")]
fn run_flat_cuda(
    scout_request: ProgramRequest<'_>,
    admission: &Admission,
    release: bool,
    scout: CudaScout,
    mut run: FlatRun<'_>,
) -> PipelineResult<()> {
    let CudaScout::Whole(retention) = scout else {
        return scout_request.with_release_stream(admission, 25, |block, proving| {
            run_flat_with_backend(
                FlatSource::Scouted(Box::new(block)),
                admission,
                proving,
                "strict_release_cuda_stream",
                run,
            )
        });
    };
    let mut cuts = Vec::new();
    let mut advice_region = None;
    let log_t = scout_request.log_T;
    let warmup = thread::spawn(move || DeviceHandles::for_log_t(0, log_t));
    let configuration = scout_request.configuration;
    let advice_bytes = u64::try_from(scout_request.advice.len())?;
    let trace = TraceExponent::try_from(u64::from(log_t))?;
    let scout = scout_request.scout_for_proof(admission, retention, |prep, statement, cut| {
        if advice_region.is_none() {
            advice_region = Some(AdviceRegion::new(
                &statement.device.memory_layout,
                advice_bytes,
            )?);
        }
        let families = cut.family_descriptor(prep, statement, trace)?;
        if release || configuration == RELEASE_CONFIGURATION {
            virtual_operand_capability(&families)?;
        }
        cuts.push(AdvisedCut::new(&families, cut.snapshot_out_log_words()?)?);
        Ok(())
    });
    let handles = warmup
        .join()
        .map_err(|_| "CUDA device warmup thread panicked")?;
    let (execution, block) = scout?;
    let handles = handles?;
    run.retention = block.retention();
    if execution.device.panic {
        return Err("an advised terminal chunk must end at a SUCCESS halt".into());
    }
    let advice = advice_region.ok_or("admitted scout produced no cuts")?;
    let plan = info_span!("continuation.block.pre.plan")
        .in_scope(|| StrictReleaseStreamPlan::new(log_t, block.preprocessing(), advice, &cuts))?;
    let device = info_span!("continuation.block.pre.device")
        .in_scope(|| CudaBackend::from_handles(handles, plan.shape()))?;
    let result = (|| -> PipelineResult<()> {
        let proving =
            info_span!("continuation.block.pre.session").in_scope(|| plan.session(&device))?;
        if !info_span!("continuation.block.pre.image")
            .in_scope(|| proving.stage_image(block.preprocessing()))
        {
            return Err("the CUDA session could not stage the committed program image".into());
        }
        run_flat_with_backend(
            FlatSource::Scouted(Box::new(block)),
            admission,
            &proving,
            "strict_release_cuda",
            run,
        )
    })();
    let finish = device.finish_idle();
    result?;
    finish?;
    Ok(())
}

fn run_flat_with_backend(
    source: FlatSource<'_>,
    admission: &Admission,
    proving: &impl ProvingBackend<Sink = ClearSends>,
    route: &str,
    run: FlatRun<'_>,
) -> PipelineResult<()> {
    let FlatRun {
        started: main_start,
        startup,
        guard,
        retention,
        output,
        perfetto,
        mut baseline,
        mut markers,
    } = run;
    let profiler = info_span!("continuation.block.pre.profiler").in_scope(SpanProfiler::install)?;
    drop(guard);
    let started = Instant::now();
    let init = info_span!("continuation.block.init").entered();
    let mut chunks = 0_usize;
    let mut certificates = 0_usize;
    let run_id = env::var("BINARY_JOLT_VRAM_RUN").unwrap_or_default();
    let mut observe = |timing: BlockChunkTiming, wire: BlockChunkWire<'_>| {
        write_chunk_artifacts(output, timing.index, &wire)?;
        let parity = compare_parity(baseline.as_mut(), &wire)?;
        if wire.certificate.is_some() {
            certificates += 1;
        }
        chunks += 1;
        println!("{}", flat_chunk_record(timing, parity));
        Ok(())
    };
    let mut emit_marker = |row: Value| {
        if let Some(sink) = markers.as_mut() {
            writeln!(sink, "{row}")?;
            sink.flush()?;
        }
        if row["kind"] == "exclusive_summary" || row["kind"] == "runner_failure" {
            println!("{row}");
        }
        Ok(())
    };
    drop(init);
    match source {
        #[cfg(feature = "cuda")]
        FlatSource::Scouted(block) => block.prove_with_backend_markers(
            admission,
            proving,
            &run_id,
            "prove_block",
            route,
            &mut observe,
            &mut emit_marker,
        )?,
        FlatSource::Live(request) => request.prove_with_backend_markers(
            admission,
            proving,
            &run_id,
            "prove_block",
            route,
            &mut observe,
            &mut emit_marker,
        )?,
    }
    let elapsed = started.elapsed();
    let profile = profiler.finish(elapsed);
    if let Some(remaining) = baseline {
        if !remaining.is_empty() {
            return Err("stream did not consume every CPU baseline chunk".into());
        }
    }
    let pre = startup.finish(started.duration_since(main_start));
    let mut summary = json!({
        "kind": "block_flat",
        "retained_scout": retention.is_retained(),
        "scout_retention": retention_json(retention),
        "pre_prove_ms": pre.prove_ms,
        "pre_prove_spans": pre.spans,
        "pre_prove_unaccounted_ms": pre.unaccounted_ms,
        "pre_prove_overlap_ms": pre.overlap_ms,
        "route": route,
        "threads": rayon::current_num_threads(),
        "chunks": chunks,
        "certificates": certificates,
        "join_verified": true,
        "elapsed_seconds": elapsed.as_secs_f64(),
    });
    if let Some(path) = perfetto {
        Profile::write_perfetto_profiles(path, &[&pre, &profile])?;
        summary["perfetto_trace"] = json!(path);
    }
    profile.add_to(&mut summary)?;
    println!("{summary}");
    Ok(())
}

fn retention_json(outcome: ScoutRetentionOutcome) -> Value {
    match outcome {
        ScoutRetentionOutcome::Retained { bytes, limit_bytes } => json!({
            "status": "retained",
            "bytes": bytes,
            "limit_bytes": limit_bytes,
        }),
        ScoutRetentionOutcome::Disabled => json!({
            "status": "disabled",
        }),
        ScoutRetentionOutcome::FallbackToLive {
            cut,
            bytes,
            limit_bytes,
        } => json!({
            "status": "fallback_to_live",
            "cut": cut,
            "bytes": bytes,
            "limit_bytes": limit_bytes,
        }),
    }
}

fn write_chunk_artifacts(
    output: Option<&Path>,
    index: usize,
    wire: &BlockChunkWire<'_>,
) -> PipelineResult<()> {
    let Some(dir) = output else {
        return Ok(());
    };
    fs::write(dir.join(format!("chunk-{index}.bin")), wire.proof)?;
    if let Some(certificate) = wire.certificate {
        fs::write(dir.join(format!("chunk-{index}.cert")), certificate)?;
    }
    Ok(())
}

fn flat_chunk_record(timing: BlockChunkTiming, parity: Option<(bool, Option<bool>)>) -> Value {
    let mut record = json!({
        "kind": "chunk",
        "chunk": timing.index,
        "last": timing.last,
        "stage_ms": {
            "seal": timing.prove.as_secs_f64() * 1e3,
            "certificate_wait": timing.certificate_wait.map(|d| d.as_secs_f64() * 1e3),
            "proof_wire": timing.wire.as_secs_f64() * 1e3,
            "verify_receipt": timing.verify.as_secs_f64() * 1e3,
            "certificate_wire": timing.certificate_wire.map(|d| d.as_secs_f64() * 1e3),
        },
        "verified": true,
    });
    if let Some((proof_equal, cert_equal)) = parity {
        record["proof_bytes_equal"] = json!(proof_equal);
        record["certificate_bytes_equal"] = json!(cert_equal);
    }
    record
}

struct BaselineChunk {
    proof: Box<[u8]>,
    certificate: Option<Box<[u8]>>,
}

fn cpu_baseline(
    request: ProgramRequest<'_>,
    admission: &Admission,
) -> PipelineResult<VecDeque<BaselineChunk>> {
    let mut chunks = VecDeque::new();
    request.prove_with_backend_wire(admission, &CpuBackend, |_, wire| {
        chunks.push_back(BaselineChunk {
            proof: wire.proof.into(),
            certificate: wire.certificate.map(Into::into),
        });
        Ok(())
    })?;
    Ok(chunks)
}

fn compare_parity(
    baseline: Option<&mut VecDeque<BaselineChunk>>,
    wire: &BlockChunkWire<'_>,
) -> PipelineResult<Option<(bool, Option<bool>)>> {
    let Some(baseline) = baseline else {
        return Ok(None);
    };
    let cpu = baseline.pop_front().ok_or("missing CPU baseline chunk")?;
    let proof_equal = wire.proof == cpu.proof.as_ref();
    let cert_equal = match (wire.certificate, cpu.certificate.as_deref()) {
        (None, None) => None,
        (observed, expected) => Some(observed == expected),
    };
    if !proof_equal || cert_equal == Some(false) {
        return Err("stream bytes differ from the canonical CPU baseline".into());
    }
    Ok(Some((proof_equal, cert_equal)))
}

fn open_marker_sink(path: &Path) -> PipelineResult<BufWriter<File>> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)?;
    }
    Ok(BufWriter::new(File::create(path)?))
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "runner integration and CLI checks")]
mod tests {
    use super::*;
    use common::jolt_device::{MemoryConfig, MemoryLayout};
    use tempfile::NamedTempFile;
    use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

    // keep: (b) guest setup failure precedes the thread report on either route
    #[test]
    fn guest_load_precedes_thread_report() -> PipelineResult<()> {
        let missing = NamedTempFile::new()?;
        let cli = [
            "prove_block",
            "--events",
            "log",
            "--node-guest",
            "guests",
            "out",
        ];
        let mut args = Args::try_parse_from(cli)?;
        let events = Events::new(None);
        for cuda in [false, true] {
            args.cuda = cuda;
            let mut run = json!({});
            assert!(load_recursive_guest(missing.path(), 2, &args, &events, &mut run).is_err());
            assert!(run.get("threads").is_none());
        }
        Ok(())
    }

    // keep: (a) both explicit whole-block scouts remain selectable on the streaming default
    #[test]
    fn flat_release_cuda_scout_routes() -> PipelineResult<()> {
        let route = |flags: &[&str]| -> PipelineResult<CudaScout> {
            let cli = ["--flat", "--release", "--cuda", "elf", "input", "expected"];
            let args = FlatArgs::try_parse_from(cli.into_iter().chain(flags.iter().copied()))?;
            Ok(args.cuda_scout(args.configuration()?))
        };
        let retained = CudaScout::Whole(ScoutRetention::default());
        let two_pass = CudaScout::Whole(ScoutRetention::Disabled);
        assert_eq!(route(&[])?, CudaScout::Stream);
        assert_eq!(route(&["--retain-scout"])?, retained);
        assert_eq!(route(&["--no-retain-scout"])?, two_pass);
        assert_eq!(route(&["--no-retain-scout", "--retain-scout"])?, retained);
        assert_eq!(route(&["--retain-scout", "--no-retain-scout"])?, two_pass);
        assert_eq!(
            route(&["--retain-scout-max-bytes", "4096"])?,
            CudaScout::Whole(ScoutRetention::Bounded { max_bytes: 4096 })
        );
        assert_eq!(route(&["--log-t", "25"])?, retained);
        assert_eq!(route(&["--configuration-mask", "19"])?, retained);
        Ok(())
    }

    // keep: (a) prove_block --flat runs the shared continuation stream, join, parity, and runner marker emission
    #[test]
    fn prove_block_flat_mode_cli_framing_and_join_markers() -> PipelineResult<()> {
        assert!(expected_output_bytes(&[0; 71], 8).is_err());
        assert!(expected_output_bytes(&[0; 72], 4).is_err());
        assert_eq!(expected_output_bytes(&[7; 72], 8)?.len(), 80);

        let dir = tempfile::tempdir()?;
        let elf = dir.path().join("guest.elf");
        let input = dir.path().join("input.bin");
        let expected = dir.path().join("expected.bin");
        let out_dir = dir.path().join("out");
        let markers_path = dir.path().join("stage-timings.jsonl");
        let trace_path = dir.path().join("block.perfetto.json");
        fs::write(&input, [1_u8, 2, 3, 4])?;
        let expected_72 = [42_u64.to_le_bytes(); 9].concat();
        fs::write(&expected, &expected_72)?;

        let layout = MemoryLayout::try_new(&MemoryConfig {
            program_size: Some(0),
            ..ETHEREUM_BLOCK_MEMORY
        })?;
        let output_hi = u32::try_from(layout.output_start)?;
        let mut words = vec![output_hi | 0xb7, 0x02a0_0113];
        words.extend(
            (0_u32..72)
                .step_by(8)
                .map(|offset| ((offset >> 5) << 25) | ((offset & 31) << 7) | 0x0020_b023),
        );
        words.push(0x0400_b423); // sd x0, 72(x1)
        words.resize(70, 0x0000_0013); // nop to span 2 chunks at log_T = 6
        words.push(0x0000_305b); // jolt.success
        let elf_bytes = build_elf64(&words, &[], StrtabOrder::GnuLd);
        fs::write(&elf, &elf_bytes)?;
        #[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
        let scout_dir = {
            use binary_jolt_isa::DecodeMode;
            use binary_jolt_prover::{continuation::RecordBudget, prover::ProverPreprocessing};
            use binary_jolt_tracer::{
                transpile::{NativeSegmentOptions, NativeSegmentProgram},
                BinaryJoltProgram,
            };
            use binary_jolt_verifier::whir::WhirBits;

            let configuration = Configuration::from_mask(19).unwrap();
            let admission = admit_flat(configuration, HashSuite::Sha3_256, false)?;
            let (preprocessing, admitted) = ProverPreprocessing::<WhirBits>::new_advice_descriptor(
                &elf_bytes,
                ETHEREUM_BLOCK_MEMORY,
                DecodeMode::DataHoles,
                (),
                configuration.ap(),
                configuration,
                &admission,
            )?;
            let (mut decoded, _, protected) = admitted.into_parts();
            decoded.memory_init = Vec::new();
            let source = BinaryJoltProgram::from_rv64_image_with_mode(
                elf_bytes,
                Vec::new(),
                decoded,
                preprocessing.bytecode().configuration().source_profile(),
                DecodeMode::DataHoles,
            );
            let domains = RecordBudget::scout_domains_for(&preprocessing, 6)?;
            let scout_dir = dir.path().join("scout");
            let _ = NativeSegmentProgram::build_prebuilt_dir(
                &scout_dir,
                &source,
                DecodeMode::DataHoles,
                preprocessing.bytecode(),
                Some(protected),
                &domains,
                NativeSegmentOptions::default(),
            )?;
            scout_dir
        };

        let cli: Vec<OsString> = vec![
            "--flat".into(),
            "--log-t".into(),
            "6".into(),
            "--configuration-mask".into(),
            "19".into(),
            "--verify-parity".into(),
            #[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
            "--native-scout".into(),
            #[cfg(all(unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
            scout_dir.as_os_str().to_owned(),
            "--perfetto".into(),
            trace_path.as_os_str().to_owned(),
            "--markers-out".into(),
            markers_path.as_os_str().to_owned(),
            elf.as_os_str().to_owned(),
            input.as_os_str().to_owned(),
            expected.as_os_str().to_owned(),
            out_dir.as_os_str().to_owned(),
        ];
        assert!(!FlatArgs::try_parse_from(&cli)?.retain_scout);
        let mut retained = cli.clone();
        retained.push("--retain-scout".into());
        assert!(FlatArgs::try_parse_from(&retained).is_err());
        retained.push("--cuda".into());
        assert!(FlatArgs::try_parse_from(&retained)?.retain_scout);
        assert_eq!(
            FlatArgs::try_parse_from(&retained)?.scout_retention(),
            ScoutRetention::default()
        );
        assert_eq!(
            FlatArgs::try_parse_from(&cli)?.scout_retention(),
            ScoutRetention::Disabled
        );
        let mut without_cuda = cli.clone();
        without_cuda.push("--no-retain-scout".into());
        assert!(FlatArgs::try_parse_from(&without_cuda).is_err());
        let mut cuda = cli.clone();
        cuda.push("--cuda".into());
        assert_eq!(
            FlatArgs::try_parse_from(&cuda)?.scout_retention(),
            ScoutRetention::default()
        );
        let mut disabled = cuda.clone();
        disabled.push("--no-retain-scout".into());
        assert_eq!(
            FlatArgs::try_parse_from(&disabled)?.scout_retention(),
            ScoutRetention::Disabled
        );
        let mut reenabled = disabled.clone();
        reenabled.push("--retain-scout".into());
        assert!(FlatArgs::try_parse_from(&reenabled)?.retain_scout);
        assert_eq!(
            FlatArgs::try_parse_from(&reenabled)?.scout_retention(),
            ScoutRetention::default()
        );
        let mut redisabled = reenabled.clone();
        redisabled.push("--no-retain-scout".into());
        assert_eq!(
            FlatArgs::try_parse_from(&redisabled)?.scout_retention(),
            ScoutRetention::Disabled
        );
        let mut bounded = cuda.clone();
        bounded.extend([
            OsString::from("--retain-scout-max-bytes"),
            OsString::from("4096"),
        ]);
        assert_eq!(
            FlatArgs::try_parse_from(&bounded)?.scout_retention(),
            ScoutRetention::Bounded { max_bytes: 4096 }
        );
        bounded.push("--no-retain-scout".into());
        assert!(FlatArgs::try_parse_from(&bounded).is_err());
        if !try_run_flat(&cli, Instant::now())? {
            return Err("expected --flat command".into());
        }

        let trace: Value = serde_json::from_slice(&fs::read(trace_path)?)?;
        let entries = trace["traceEvents"].as_array().unwrap();
        for (index, name) in ["continuation.block.pre.cli", "continuation.block.join"]
            .iter()
            .enumerate()
        {
            assert!(entries.iter().any(|e| e["name"] == *name
                && e["ph"] == "X"
                && e["args"]["profile_index"] == index));
        }
        assert!(out_dir.join("chunk-0.bin").exists());
        assert!(!out_dir.join("chunk-0.cert").exists());
        assert!(out_dir.join("chunk-1.bin").exists());
        assert!(out_dir.join("chunk-1.cert").exists());

        let rows: Vec<Value> = fs::read_to_string(&markers_path)?
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let ops: Vec<&str> = rows
            .iter()
            .filter(|r| r["kind"] == "exclusive_receipt")
            .map(|r| r["operation"].as_str().unwrap())
            .collect();
        assert_eq!(
            ops,
            vec![
                "continuation.seal",
                "continuation.certificate.wait",
                "continuation.block.publish.proof_wire",
                "continuation.block.publish.verify",
                "continuation.block.publish.certificate_wire",
                "continuation.seal",
                "continuation.certificate.wait",
                "continuation.block.publish.proof_wire",
                "continuation.block.publish.verify",
                "continuation.block.publish.certificate_wire",
                "continuation.block.join",
            ]
        );
        let summary = rows.last().unwrap();
        assert_eq!(summary["kind"], "exclusive_summary");
        assert_eq!(summary["chunks"], 2);
        assert_eq!(summary["seams"], 1);
        assert_eq!(summary["released"], true);
        assert_eq!(summary["verified"], true);
        Ok(())
    }

    // keep: (c) direct advice framing matches postcard::to_stdvec across varint boundaries
    #[test]
    fn framed_advice_reader_matches_postcard() -> PipelineResult<()> {
        let dir = tempfile::tempdir()?;
        for len in [0_usize, 1, 127, 128, 16_383, 16_384, 1 << 21] {
            let bytes: Vec<_> = std::iter::successors(Some(7_u8), |b| Some(b.wrapping_add(31)))
                .take(len)
                .collect();
            let path = dir.path().join(format!("in-{len}.bin"));
            fs::write(&path, &bytes)?;
            let expected = postcard::to_stdvec(&bytes)?;
            let actual = read_framed_advice(&path)?;
            assert_eq!(actual, expected, "len={len}");
        }
        Ok(())
    }

    // keep: (b) flat CLI input loaders drain all reader threads on foreground error and worker panic
    #[test]
    fn flat_input_loader_drains_readers_on_error_and_panic() {
        use std::{
            panic::{catch_unwind, AssertUnwindSafe},
            sync::atomic::{AtomicUsize, Ordering},
        };

        let seen = AtomicUsize::new(0);
        let mixed = catch_unwind(AssertUnwindSafe(|| {
            load_flat_inputs(
                || {
                    let count = seen.fetch_add(1, Ordering::AcqRel);
                    assert_eq!(count, usize::MAX, "injected ELF reader panic");
                    Ok(Vec::new())
                },
                || {
                    let _ = seen.fetch_add(1, Ordering::AcqRel);
                    Err("injected advice failure".to_owned())
                },
                || {
                    let _ = seen.fetch_add(1, Ordering::AcqRel);
                    Ok(Vec::new())
                },
                || -> PipelineResult<()> { Err("injected foreground failure".into()) },
            )
        }))
        .unwrap();
        assert_eq!(seen.load(Ordering::Acquire), 3);
        assert!(mixed.is_err());

        let seen_both = AtomicUsize::new(0);
        let both = catch_unwind(AssertUnwindSafe(|| {
            load_flat_inputs(
                || {
                    let count = seen_both.fetch_add(1, Ordering::AcqRel);
                    assert_eq!(count, usize::MAX, "injected ELF panic");
                    Ok(Vec::new())
                },
                || {
                    let count = seen_both.fetch_add(1, Ordering::AcqRel);
                    assert_eq!(count, usize::MAX, "injected advice panic");
                    Ok(Vec::new())
                },
                || {
                    let _ = seen_both.fetch_add(1, Ordering::AcqRel);
                    Ok(Vec::new())
                },
                || -> PipelineResult<()> { Ok(()) },
            )
        }))
        .unwrap();
        assert_eq!(seen_both.load(Ordering::Acquire), 3);
        assert!(both.is_err());
    }
}
