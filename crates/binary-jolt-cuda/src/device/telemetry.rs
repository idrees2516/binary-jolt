//! Process-wide counts of the device work this crate enqueues through
//! [`ffi`](super::ffi): kernel launcher calls, graph launches and the bytes of
//! every host-device copy. Only the `cuda` build counts, because a featureless
//! build enqueues nothing.
//!
//! A launcher call counts once even when it enqueues two kernels
//! (`bjg_outer_rows` with irregular patches). A launcher call that a thread
//! makes inside [`capturing`] records into a graph rather than submitting work,
//! so it counts in [`DeviceTelemetry::graph_nodes`], and the captured graph
//! counts as one launch each time it is launched. `graph_nodes` therefore
//! counts captured launcher calls, not CUDA graph nodes: a captured
//! `bjg_outer_rows` call with irregular patches records two kernel nodes and
//! counts once. A copy counts only when the runtime accepted it.

use binary_jolt_prover::state::ProofScope;
use std::cell::{Cell, RefCell};
use std::fmt::Debug;
#[cfg(any(test, feature = "test-utils"))]
use std::ops::Range;
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(any(test, feature = "test-utils"))]
use std::sync::OnceLock;
#[cfg(any(test, feature = "test-utils"))]
use std::time::Instant;

pub(crate) use super::ffi::{MEMCPY_DEVICE_TO_HOST, MEMCPY_HOST_TO_DEVICE};

static LAUNCHES: AtomicU64 = AtomicU64::new(0);
static GRAPH_LAUNCHES: AtomicU64 = AtomicU64::new(0);
static GRAPH_NODES: AtomicU64 = AtomicU64::new(0);
static GRAPH_CAPTURED_LAUNCHES: AtomicU64 = AtomicU64::new(0);
static GRAPH_INSTANTIATES: AtomicU64 = AtomicU64::new(0);
static BLOCKING_SYNCS: AtomicU64 = AtomicU64::new(0);
static H2D_BYTES: AtomicU64 = AtomicU64::new(0);
static D2H_BYTES: AtomicU64 = AtomicU64::new(0);
#[cfg(any(test, feature = "test-utils"))]
static NEXT_SESSION: AtomicU64 = AtomicU64::new(1);
#[cfg(any(test, feature = "test-utils"))]
static NEXT_THREAD: AtomicU64 = AtomicU64::new(1);
#[cfg(any(test, feature = "test-utils"))]
static CLOCK_ORIGIN: OnceLock<Instant> = OnceLock::new();

macro_rules! bump {
    ($total:ident, $field:ident, $amount:expr) => {{
        let amount = $amount;
        if amount != 0 {
            DeviceTelemetry {
                $field: amount,
                ..DeviceTelemetry::default()
            }
            .add_local();
            let _ = $total.fetch_add(amount, Ordering::Relaxed);
        }
    }};
}

// The stage audit samples the submitting thread, while device tests also
// inspect process totals. Publish each WHIR event to both views together.
macro_rules! whir_counter {
    ($field:ident, $total:ident) => {
        static $total: AtomicU64 = AtomicU64::new(0);

        pub(super) fn $field(amount: u64) {
            bump!($total, $field, amount);
        }
    };
}

whir_counter!(static_rows_h2d, STATIC_ROWS_H2D);
whir_counter!(whir_level_zero_rounds, WHIR_LEVEL_ZERO_ROUNDS);
whir_counter!(whir_query_waits, WHIR_QUERY_WAITS);
whir_counter!(whir_scalar_windows, WHIR_SCALAR_WINDOWS);
whir_counter!(whir_query_d2h, WHIR_QUERY_D2H);
whir_counter!(whir_terminal_d2h, WHIR_TERMINAL_D2H);
whir_counter!(whir_interleaves, WHIR_INTERLEAVES);

#[derive(Clone, Copy)]
struct ProofWindow {
    start: DeviceTelemetry,
    gap_base: Option<DeviceTelemetry>,
    excluded: DeviceTelemetry,
}

thread_local! {
    static LOCAL: Cell<DeviceTelemetry> = Cell::default();
    static WAITS: Cell<u64> = const { Cell::new(0) };
    static ATTEMPT: RefCell<Attempt> = RefCell::default();
    static OBSERVATION_DEPTH: Cell<usize> = const { Cell::new(0) };
    static ISOLATED_DEPTH: Cell<usize> = const { Cell::new(0) };
    static PROOF_WINDOW: Cell<Option<ProofWindow>> = const { Cell::new(None) };
    /// Whether this thread's stream is in a thread-local graph capture.
    static CAPTURING: Cell<bool> = const { Cell::new(false) };
    #[cfg(any(test, feature = "test-utils"))]
    /// Whether this thread opted into diagnostic interval receipts.
    static DIAGNOSTIC: Cell<bool> = const { Cell::new(false) };
    #[cfg(any(test, feature = "test-utils"))]
    static THREAD_ID: Cell<u64> = const { Cell::new(0) };
}

#[cfg(any(test, feature = "test-utils"))]
pub(crate) fn next_session_id() -> u64 {
    NEXT_SESSION.fetch_add(1, Ordering::Relaxed)
}

/// Stable per-thread numeric identifier for exclusive host-clock receipts.
#[cfg(any(test, feature = "test-utils"))]
pub fn thread_clock_id() -> u64 {
    let id = THREAD_ID.get();
    if id != 0 {
        return id;
    }
    let assigned = NEXT_THREAD.fetch_add(1, Ordering::Relaxed);
    THREAD_ID.set(assigned);
    assigned
}

/// Process-calibrated monotonic timestamp in nanoseconds.
#[cfg(any(test, feature = "test-utils"))]
pub fn monotonic_ns() -> u64 {
    let origin = CLOCK_ORIGIN.get_or_init(Instant::now);
    Instant::now().saturating_duration_since(*origin).as_nanos() as u64
}

/// Returns whether diagnostic interval collection is enabled on this thread.
#[cfg(any(test, feature = "test-utils"))]
pub fn diagnostic_enabled() -> bool {
    DIAGNOSTIC.get()
}

/// Runs `body` with thread-local diagnostic instrumentation set to `enabled`.
/// Disabled runs skip timestamp capture and step-event recording.
#[cfg(any(test, feature = "test-utils"))]
pub fn with_diagnostic<R>(enabled: bool, body: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            DIAGNOSTIC.set(self.0);
        }
    }
    let _restore = Restore(DIAGNOSTIC.replace(enabled));
    body()
}

/// Kernel launches and host-device copy bytes, either since process start
/// ([`DeviceTelemetry::now`]) or between two readings ([`DeviceTelemetry::since`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DeviceTelemetry {
    /// Kernel launcher calls outside a graph capture, and graph launches.
    pub launches: u64,
    /// CUDA graph launches (`cudaGraphLaunch`).
    pub graph_launches: u64,
    /// Kernel launcher calls recorded into captured graphs. One call may record
    /// two kernel nodes, so this can be below the graphs' node count.
    pub graph_nodes: u64,
    /// Captured launcher calls executed through `cudaGraphLaunch` (cold or replayed).
    pub graph_captured_launches: u64,
    /// CUDA graph instantiations (`cudaGraphInstantiateWithFlags`).
    pub graph_instantiates: u64,
    /// Host-blocking CUDA synchronizations (`cudaStreamSynchronize`, `cudaEventSynchronize`).
    pub blocking_syncs: u64,
    /// Bytes copied from host to device.
    pub h2d_bytes: u64,
    /// Bytes copied from device to host.
    pub d2h_bytes: u64,
    pub whir_interleaves: u64,
    pub whir_terminal_d2h: u64,
    pub whir_level_zero_rounds: u64,
    pub whir_query_waits: u64,
    pub whir_scalar_windows: u64,
    pub whir_query_d2h: u64,
    pub static_rows_h2d: u64,
}

impl DeviceTelemetry {
    /// Submissions made on this thread, independent of concurrent workers.
    pub fn local() -> Self {
        LOCAL.get()
    }

    pub fn local_waits() -> u64 {
        WAITS.get()
    }

    fn add_local(self) {
        LOCAL.set(LOCAL.get().plus(self));
    }

    /// Direct kernel launcher calls submitted outside graph capture.
    pub fn direct_launches(self) -> u64 {
        self.launches.saturating_sub(self.graph_launches)
    }

    /// The counts so far in this process.
    pub fn now() -> Self {
        Self {
            launches: LAUNCHES.load(Ordering::Relaxed),
            graph_launches: GRAPH_LAUNCHES.load(Ordering::Relaxed),
            graph_nodes: GRAPH_NODES.load(Ordering::Relaxed),
            graph_captured_launches: GRAPH_CAPTURED_LAUNCHES.load(Ordering::Relaxed),
            graph_instantiates: GRAPH_INSTANTIATES.load(Ordering::Relaxed),
            blocking_syncs: BLOCKING_SYNCS.load(Ordering::Relaxed),
            h2d_bytes: H2D_BYTES.load(Ordering::Relaxed),
            static_rows_h2d: STATIC_ROWS_H2D.load(Ordering::Relaxed),
            whir_level_zero_rounds: WHIR_LEVEL_ZERO_ROUNDS.load(Ordering::Relaxed),
            whir_query_waits: WHIR_QUERY_WAITS.load(Ordering::Relaxed),
            whir_scalar_windows: WHIR_SCALAR_WINDOWS.load(Ordering::Relaxed),
            whir_query_d2h: WHIR_QUERY_D2H.load(Ordering::Relaxed),
            whir_terminal_d2h: WHIR_TERMINAL_D2H.load(Ordering::Relaxed),
            whir_interleaves: WHIR_INTERLEAVES.load(Ordering::Relaxed),
            d2h_bytes: D2H_BYTES.load(Ordering::Relaxed),
        }
    }

    /// The sum of two counts.
    pub fn plus(self, other: Self) -> Self {
        self.combine(other, u64::saturating_add)
    }

    /// The work counted after `earlier` up to `self`.
    pub fn since(self, earlier: Self) -> Self {
        self.combine(earlier, u64::saturating_sub)
    }

    fn combine(self, other: Self, op: fn(u64, u64) -> u64) -> Self {
        Self {
            launches: op(self.launches, other.launches),
            graph_launches: op(self.graph_launches, other.graph_launches),
            graph_nodes: op(self.graph_nodes, other.graph_nodes),
            graph_captured_launches: op(
                self.graph_captured_launches,
                other.graph_captured_launches,
            ),
            graph_instantiates: op(self.graph_instantiates, other.graph_instantiates),
            blocking_syncs: op(self.blocking_syncs, other.blocking_syncs),
            h2d_bytes: op(self.h2d_bytes, other.h2d_bytes),
            static_rows_h2d: op(self.static_rows_h2d, other.static_rows_h2d),
            whir_level_zero_rounds: op(self.whir_level_zero_rounds, other.whir_level_zero_rounds),
            whir_query_waits: op(self.whir_query_waits, other.whir_query_waits),
            whir_scalar_windows: op(self.whir_scalar_windows, other.whir_scalar_windows),
            whir_query_d2h: op(self.whir_query_d2h, other.whir_query_d2h),
            whir_terminal_d2h: op(self.whir_terminal_d2h, other.whir_terminal_d2h),
            whir_interleaves: op(self.whir_interleaves, other.whir_interleaves),
            d2h_bytes: op(self.d2h_bytes, other.d2h_bytes),
        }
    }
}

/// Counts one call of the runtime or launcher `symbol`: `cudaGraphLaunch` is a
/// launch, and every `bjg_*`, `bje_*`, and `binary_jolt_launch_*` launcher is a launch,
/// or a captured launcher call when this thread is [`capturing`].
#[cfg_attr(
    not(any(feature = "cuda", test)),
    expect(
        dead_code,
        reason = "only cuda launches and telemetry unit tests record calls"
    )
)]
pub(crate) fn called(symbol: &str) {
    if matches!(
        symbol,
        "cudaStreamSynchronize" | "cudaEventSynchronize" | "cudaStreamWaitEvent"
    ) {
        WAITS.set(WAITS.get().saturating_add(1));
    }
    if matches!(symbol, "cudaStreamSynchronize" | "cudaEventSynchronize") {
        bump!(BLOCKING_SYNCS, blocking_syncs, 1);
        return;
    }
    if symbol == "cudaGraphInstantiateWithFlags" {
        bump!(GRAPH_INSTANTIATES, graph_instantiates, 1);
        return;
    }
    let (graph_launch, captured) = if symbol == "cudaGraphLaunch" {
        (true, false)
    } else if symbol.starts_with("bjg_")
        || symbol.starts_with("bje_")
        || symbol.starts_with("binary_jolt_launch_")
    {
        (false, CAPTURING.get())
    } else {
        return;
    };
    phase(Phase::Submission);
    if captured {
        bump!(GRAPH_NODES, graph_nodes, 1);
    } else {
        bump!(LAUNCHES, launches, 1);
        if graph_launch {
            bump!(GRAPH_LAUNCHES, graph_launches, 1);
        }
    }
}

/// Counts `captured_launches` launcher calls executed by a successful `cudaGraphLaunch`.
pub(crate) fn graph_executed(captured_launches: u64) {
    bump!(
        GRAPH_CAPTURED_LAUNCHES,
        graph_captured_launches,
        captured_launches
    );
}

/// Runs `enqueue`, which records this thread's launches into a thread-local
/// stream capture, with its launcher calls counted in `graph_nodes`.
pub(crate) fn capturing<R>(enqueue: impl FnOnce() -> R) -> R {
    /// Restores the previous capture state, also when `enqueue` unwinds.
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            CAPTURING.set(self.0);
        }
    }
    let _restore = Restore(CAPTURING.replace(true));
    enqueue()
}

/// Counts an accepted copy of `bytes` in direction `kind`
/// (`cudaMemcpyHostToDevice` or `cudaMemcpyDeviceToHost`).
pub(crate) fn copied(kind: i32, bytes: usize) {
    match kind {
        MEMCPY_HOST_TO_DEVICE => bump!(H2D_BYTES, h2d_bytes, bytes as u64),
        MEMCPY_DEVICE_TO_HOST => bump!(D2H_BYTES, d2h_bytes, bytes as u64),
        _ => {}
    }
}

/// Attributes H2D bytes already counted in process-wide `H2D_BYTES` on a
/// background staging thread to the current thread's local observation without
/// double-counting the process counter.
#[cfg(any(feature = "cuda", test))]
pub(crate) fn attribute_local_h2d(bytes: u64) {
    if bytes != 0 {
        DeviceTelemetry {
            h2d_bytes: bytes,
            ..DeviceTelemetry::default()
        }
        .add_local();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Ingress,
    Commit,
    Expand,
    Bitz,
    Outer,
    Slots,
    Cycles,
    Read,
    Image,
    Value,
    Bytecode,
    Reduce,
    Open,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Phase {
    #[default]
    Admission,
    Drawn,
    Preparation,
    Submission,
    Publication,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    Device,
    Cpu,
    HostPreparation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Resident,
    Prepared,
    CpuFailed(&'static str),
    CpuFallback(&'static str),
    Refused(&'static str),
    Failed,
    FailedAfterSubmission,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Producer {
    Batch,
    WitnessPayload,
    WitnessMetadata,
    HostPreparation(&'static str),
}

#[derive(Clone, Debug)]
pub struct Execution {
    pub stage: Stage,
    pub producer: Producer,
    pub phase: Phase,
    pub attempted: Route,
    pub outcome: Outcome,
    pub traffic: DeviceTelemetry,
    pub waits: u64,
    pub error: Option<String>,
    prior: DeviceTelemetry,
    /// Monotonic interval captured only when diagnostic instrumentation is enabled.
    #[cfg(any(test, feature = "test-utils"))]
    pub ns: Option<Range<u64>>,
}

#[derive(Debug, Clone)]
pub struct ProofExecution {
    #[cfg(any(test, feature = "test-utils"))]
    pub session: u64,
    pub proof: usize,
    pub cut: Option<u32>,
    pub scope: Option<ProofScope>,
    pub integer: bool,
    pub image: bool,
    #[cfg(any(test, feature = "test-utils"))]
    pub diagnostic: bool,
    pub events: Vec<Execution>,
}

impl ProofExecution {
    pub fn complete(&self) -> bool {
        self.scope.is_some() && self.valid_work()
    }

    fn chunk_totals(&self) -> DeviceTelemetry {
        self.events
            .iter()
            .fold(DeviceTelemetry::default(), |acc, event| {
                acc.plus(event.traffic).plus(event.prior)
            })
    }

    pub fn graph_instantiates(&self) -> u64 {
        self.chunk_totals().graph_instantiates
    }

    pub fn blocking_syncs(&self) -> u64 {
        self.chunk_totals().blocking_syncs
    }

    pub fn direct_launches(&self) -> u64 {
        self.chunk_totals().direct_launches()
    }

    pub fn graph_captured_launches(&self) -> u64 {
        self.chunk_totals().graph_captured_launches
    }

    pub fn graph_launches(&self) -> u64 {
        self.chunk_totals().graph_launches
    }

    #[cfg(any(test, feature = "test-utils"))]
    pub fn matches_session(&self, session: u64, proof: usize) -> bool {
        self.session == session && self.proof == proof
    }

    /// True when two runs executed the same stage/producer/outcome sequence,
    /// independent of diagnostic timestamps or session/generation identifiers.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn same_proof_structure(&self, other: &Self) -> bool {
        self.integer == other.integer
            && self.image == other.image
            && self.cut == other.cut
            && self.events.len() == other.events.len()
            && self.events.iter().zip(&other.events).all(|(a, b)| {
                a.stage == b.stage
                    && a.producer == b.producer
                    && a.attempted == b.attempted
                    && a.outcome == b.outcome
                    && a.error == b.error
            })
    }

    fn valid_work(&self) -> bool {
        let stages = [
            Stage::Ingress,
            Stage::Commit,
            Stage::Expand,
            Stage::Bitz,
            Stage::Outer,
            Stage::Slots,
            Stage::Cycles,
            Stage::Read,
            Stage::Image,
            Stage::Value,
            Stage::Bytecode,
            Stage::Reduce,
            Stage::Open,
        ];
        self.events.iter().all(|event| {
            let traffic = event.traffic;
            match event.producer {
                Producer::HostPreparation(_) => event.outcome == Outcome::Prepared,
                Producer::WitnessPayload => {
                    event.stage == Stage::Bitz
                        && event.outcome == Outcome::Resident
                        && traffic.launches > 0
                        && traffic.h2d_bytes == 0
                        && traffic.d2h_bytes == 0
                }
                Producer::WitnessMetadata => {
                    event.stage == Stage::Bitz
                        && event.outcome == Outcome::Resident
                        && traffic.h2d_bytes > 0
                        && traffic.d2h_bytes == 0
                }
                Producer::Batch => {
                    event.outcome == Outcome::Resident
                        && match event.stage {
                            Stage::Ingress => traffic.h2d_bytes > 0,
                            _ => traffic.launches > 0,
                        }
                }
            }
        }) && stages.into_iter().all(|stage| {
            let required = match stage {
                Stage::Bitz => self.integer,
                Stage::Image => self.image,
                _ => true,
            };
            self.events
                .iter()
                .filter(|e| e.stage == stage && e.producer == Producer::Batch)
                .count()
                == usize::from(required)
        }) && [Producer::WitnessPayload, Producer::WitnessMetadata]
            .into_iter()
            .all(|role| {
                self.events.iter().filter(|e| e.producer == role).count()
                    == usize::from(self.integer)
            })
    }

    pub(crate) fn first_failure(&self) -> Option<String> {
        for event in &self.events {
            let traffic = event.traffic;
            let ok = match event.producer {
                Producer::HostPreparation(_) => event.outcome == Outcome::Prepared,
                Producer::WitnessPayload => {
                    event.stage == Stage::Bitz
                        && event.outcome == Outcome::Resident
                        && traffic.launches > 0
                        && traffic.h2d_bytes == 0
                        && traffic.d2h_bytes == 0
                }
                Producer::WitnessMetadata => {
                    event.stage == Stage::Bitz
                        && event.outcome == Outcome::Resident
                        && traffic.h2d_bytes > 0
                        && traffic.d2h_bytes == 0
                }
                Producer::Batch => {
                    event.outcome == Outcome::Resident
                        && match event.stage {
                            Stage::Ingress => traffic.h2d_bytes > 0,
                            _ => traffic.launches > 0,
                        }
                }
            };
            if !ok {
                let error = event
                    .error
                    .as_deref()
                    .map_or_else(String::new, |error| format!(" error={error}"));
                return Some(format!(
                    "event stage={:?} producer={:?} outcome={:?} launches={} h2d_bytes={} d2h_bytes={}{error}",
                    event.stage,
                    event.producer,
                    event.outcome,
                    traffic.launches,
                    traffic.h2d_bytes,
                    traffic.d2h_bytes
                ));
            }
        }
        for stage in [
            Stage::Ingress,
            Stage::Commit,
            Stage::Expand,
            Stage::Bitz,
            Stage::Outer,
            Stage::Slots,
            Stage::Cycles,
            Stage::Read,
            Stage::Image,
            Stage::Value,
            Stage::Bytecode,
            Stage::Reduce,
            Stage::Open,
        ] {
            let expected = usize::from(match stage {
                Stage::Bitz => self.integer,
                Stage::Image => self.image,
                _ => true,
            });
            let found = self
                .events
                .iter()
                .filter(|e| e.stage == stage && e.producer == Producer::Batch)
                .count();
            if found != expected {
                return Some(format!(
                    "stage={stage:?} batch_count={found} expected={expected}"
                ));
            }
        }
        for role in [Producer::WitnessPayload, Producer::WitnessMetadata] {
            let expected = usize::from(self.integer);
            let found = self.events.iter().filter(|e| e.producer == role).count();
            if found != expected {
                return Some(format!(
                    "producer={role:?} count={found} expected={expected}"
                ));
            }
        }
        self.scope
            .is_none()
            .then(|| "missing proof scope".to_owned())
    }
}

#[derive(Default)]
struct Attempt {
    phase: Phase,
    decline: Option<(&'static str, bool)>,
    children: Vec<Execution>,
    nested: DeviceTelemetry,
    isolated: DeviceTelemetry,
    nested_waits: u64,
}

pub(crate) fn phase(phase: Phase) {
    ATTEMPT.with_borrow_mut(|attempt| attempt.phase = phase);
}

pub(crate) fn decline(stage: &'static str, refused: bool) {
    ATTEMPT.with_borrow_mut(|attempt| attempt.decline = Some((stage, refused)));
}

pub(crate) fn submitted_error() {
    phase(Phase::Submission);
}

fn emit_chunk_telemetry(chunk: DeviceTelemetry) {
    // Unentered marker spans record structured per-chunk fields in SpanProfiler
    // without touching stage coverage, overlap, or process-counter syscalls.
    let _ = tracing::info_span!(
        "cuda.proof.telemetry",
        graph_instantiates = chunk.graph_instantiates,
        blocking_syncs = chunk.blocking_syncs,
        direct_launches = chunk.direct_launches(),
        graph_captured_launches = chunk.graph_captured_launches,
        graph_launches = chunk.graph_launches,
    );
}

/// Each observation excludes the entire interval of its immediate children.
/// Only explicit producers publish their events into the enclosing batch.
pub(crate) struct Observation {
    parent: Attempt,
    before: DeviceTelemetry,
    waits: u64,
    top_level: bool,
    isolated: bool,
    outermost_isolated: bool,
    in_proof: bool,
    finished: bool,
    prior: DeviceTelemetry,
    propagated_isolated: DeviceTelemetry,
    #[cfg(any(test, feature = "test-utils"))]
    start_ns: Option<u64>,
}

impl Drop for Observation {
    fn drop(&mut self) {
        OBSERVATION_DEPTH.set(OBSERVATION_DEPTH.get().saturating_sub(1));
        let after = DeviceTelemetry::local();
        let delta = after.since(self.before);
        if self.isolated {
            ISOLATED_DEPTH.set(ISOLATED_DEPTH.get().saturating_sub(1));
            if self.outermost_isolated {
                if let Some(mut window) = PROOF_WINDOW.get() {
                    window.excluded = window.excluded.plus(delta);
                    if let Some(base) = window.gap_base {
                        window.gap_base = Some(base.plus(delta));
                    }
                    PROOF_WINDOW.set(Some(window));
                }
            }
        } else if self.top_level && !self.finished {
            PROOF_WINDOW.set(None);
        }
        let mut parent = std::mem::take(&mut self.parent);
        parent.nested = parent.nested.plus(delta);
        if self.isolated && self.outermost_isolated {
            parent.isolated = parent.isolated.plus(delta);
        } else {
            parent.isolated = parent.isolated.plus(self.propagated_isolated);
        }
        parent.nested_waits += DeviceTelemetry::local_waits() - self.waits;
        drop(ATTEMPT.replace(parent));
    }
}

impl Observation {
    fn enter(isolated: bool) -> Self {
        let depth = OBSERVATION_DEPTH.get();
        OBSERVATION_DEPTH.set(depth + 1);
        let before = DeviceTelemetry::local();
        let top_level = depth == 0;
        let outermost_isolated = if isolated {
            let iso = ISOLATED_DEPTH.get();
            ISOLATED_DEPTH.set(iso + 1);
            iso == 0
        } else {
            false
        };
        let (in_proof, prior) = if !isolated && top_level {
            if let Some(mut window) = PROOF_WINDOW.get() {
                let gap = window
                    .gap_base
                    .take()
                    .map_or_default(|base| before.since(base));
                PROOF_WINDOW.set(Some(window));
                (true, gap)
            } else {
                (false, DeviceTelemetry::default())
            }
        } else {
            (false, DeviceTelemetry::default())
        };
        Self {
            parent: ATTEMPT.take(),
            before,
            waits: DeviceTelemetry::local_waits(),
            top_level,
            isolated,
            outermost_isolated,
            in_proof,
            finished: false,
            prior,
            propagated_isolated: DeviceTelemetry::default(),
            #[cfg(any(test, feature = "test-utils"))]
            start_ns: (!isolated && diagnostic_enabled()).then(monotonic_ns),
        }
    }

    pub(crate) fn start() -> Self {
        Self::enter(false)
    }

    /// Isolates nested device counters without touching diagnostic clocks.
    pub(crate) fn isolate() -> Self {
        Self::enter(true)
    }

    pub(crate) fn finish(
        mut self,
        stage: Stage,
        producer: Producer,
        error: Option<String>,
    ) -> Vec<Execution> {
        self.finished = true;
        let prior = if self.top_level && stage != Stage::Ingress {
            self.prior
        } else {
            DeviceTelemetry::default()
        };
        let after = DeviceTelemetry::local();
        let Attempt {
            phase,
            decline,
            mut children,
            nested,
            isolated,
            nested_waits,
        } = ATTEMPT.take();
        self.propagated_isolated = isolated;
        if self.top_level {
            if error.is_some() {
                PROOF_WINDOW.set(None);
            } else if stage == Stage::Ingress {
                PROOF_WINDOW.set(Some(ProofWindow {
                    start: self.before,
                    gap_base: Some(after),
                    excluded: isolated,
                }));
            } else if stage == Stage::Open {
                if let Some(window) = PROOF_WINDOW.take() {
                    emit_chunk_telemetry(after.since(window.start).since(window.excluded));
                }
            } else if self.in_proof {
                if let Some(mut window) = PROOF_WINDOW.get() {
                    window.gap_base = Some(after);
                    PROOF_WINDOW.set(Some(window));
                }
            } else {
                PROOF_WINDOW.set(None);
            }
        }
        let traffic = after.since(self.before).since(nested);
        let waits = DeviceTelemetry::local_waits() - self.waits - nested_waits;
        #[cfg(any(test, feature = "test-utils"))]
        let ns = self.start_ns.map(|start| start..monotonic_ns());
        let attempted = match producer {
            Producer::HostPreparation(_) => Route::HostPreparation,
            _ if decline.is_some_and(|(_, refused)| !refused) => Route::Cpu,
            _ => Route::Device,
        };
        let outcome = match (error.is_none(), decline) {
            (true, None) if attempted == Route::HostPreparation => Outcome::Prepared,
            (true, None) => Outcome::Resident,
            (true, Some((role, _))) => Outcome::CpuFallback(role),
            (false, Some((role, true))) => Outcome::Refused(role),
            (false, Some((role, false))) => Outcome::CpuFailed(role),
            (false, None)
                if traffic != DeviceTelemetry::default()
                    || phase == Phase::Submission
                    || children
                        .iter()
                        .any(|event| event.traffic != DeviceTelemetry::default()) =>
            {
                Outcome::FailedAfterSubmission
            }
            (false, None) => Outcome::Failed,
        };
        children.push(Execution {
            stage,
            producer,
            phase,
            attempted,
            outcome,
            traffic,
            waits,
            error,
            prior,
            #[cfg(any(test, feature = "test-utils"))]
            ns,
        });
        children
    }
}

pub(crate) fn observe<R, E: Debug>(
    stage: Stage,
    producer: Producer,
    body: impl FnOnce() -> Result<R, E>,
) -> (Result<R, E>, Vec<Execution>) {
    let observation = Observation::start();
    let result = body();
    let events = observation.finish(
        stage,
        producer,
        result.as_ref().err().map(|error| format!("{error:?}")),
    );
    (result, events)
}

pub(crate) fn child<R, E: Debug>(
    stage: Stage,
    producer: Producer,
    body: impl FnOnce() -> Result<R, E>,
) -> Result<R, E> {
    let (result, events) = observe(stage, producer, body);
    ATTEMPT.with_borrow_mut(|attempt| attempt.children.extend(events));
    result
}

#[cfg(test)]
mod tests {
    use super::{
        called, capturing, child, copied, decline, graph_executed, observe, phase, DeviceTelemetry,
        Execution, Observation, Outcome, Phase, Producer, ProofExecution, Route, Stage, CAPTURING,
        MEMCPY_DEVICE_TO_HOST, MEMCPY_HOST_TO_DEVICE,
    };
    use std::collections::BTreeMap;
    use std::fmt::Debug;
    use std::sync::{Arc, Mutex, PoisonError};
    use tracing::field::{Field, Visit};
    use tracing::span::{Attributes, Id};
    use tracing::Subscriber;
    use tracing_subscriber::layer::{Context, Layer, SubscriberExt};

    impl Execution {
        pub(crate) fn for_test(
            stage: Stage,
            producer: Producer,
            phase: Phase,
            attempted: Route,
            outcome: Outcome,
            traffic: DeviceTelemetry,
            waits: u64,
        ) -> Self {
            Self {
                stage,
                producer,
                phase,
                attempted,
                outcome,
                traffic,
                waits,
                error: None,
                prior: DeviceTelemetry::default(),
                ns: None,
            }
        }
    }

    // keep: (b) the audit samples thread-local counters for both spans and whole proofs.
    #[test]
    fn resident_whir_counts_reach_the_audit_thread() {
        let before = DeviceTelemetry::local();
        super::static_rows_h2d(1);
        super::whir_level_zero_rounds(3);
        super::whir_query_waits(4);
        super::whir_scalar_windows(5);
        super::whir_query_d2h(6);
        super::whir_terminal_d2h(7);
        super::whir_interleaves(9);
        assert_eq!(
            DeviceTelemetry::local().since(before),
            DeviceTelemetry {
                static_rows_h2d: 1,
                whir_level_zero_rounds: 3,
                whir_query_waits: 4,
                whir_scalar_windows: 5,
                whir_query_d2h: 6,
                whir_terminal_d2h: 7,
                whir_interleaves: 9,
                ..DeviceTelemetry::default()
            }
        );
    }

    // keep: (e) strict completion rejects omitted stages, duplicates and a hidden CPU child
    #[test]
    fn strict_completion_is_exclusive() {
        let mut proof = ProofExecution {
            session: 1,
            proof: 0,
            cut: None,
            scope: None,
            image: false,
            integer: false,
            diagnostic: false,
            events: vec![],
        };
        for stage in [
            Stage::Ingress,
            Stage::Commit,
            Stage::Expand,
            Stage::Outer,
            Stage::Slots,
            Stage::Cycles,
            Stage::Read,
            Stage::Value,
            Stage::Bytecode,
            Stage::Reduce,
            Stage::Open,
        ] {
            let (_, events) = observe(stage, Producer::Batch, || {
                if stage == Stage::Ingress {
                    copied(MEMCPY_HOST_TO_DEVICE, 16);
                } else {
                    called("bjg_round");
                }
                Ok::<_, ()>(())
            });
            assert!(!proof.valid_work());
            proof.events.extend(events);
        }
        assert!(proof.valid_work());
        assert!(!proof.complete());
        proof.events.push(proof.events[0].clone());
        assert!(!proof.valid_work());
        let _ = proof.events.pop();
        let (_, events) = observe(Stage::Outer, Producer::HostPreparation("inner"), || {
            phase(Phase::Drawn);
            decline("child", false);
            Ok::<_, ()>(())
        });
        proof.events.extend(events);
        assert!(!proof.valid_work());
    }

    // keep: (b) a failed nested upload must be attributed once, including the accepted bytes
    #[test]
    fn failed_child_does_not_complete() {
        let (_, events) = observe(Stage::Bitz, Producer::Batch, || {
            child(Stage::Bitz, Producer::WitnessPayload, || {
                copied(MEMCPY_HOST_TO_DEVICE, 64);
                Err::<(), _>("submission")
            })
        });
        assert_eq!(events[0].outcome, Outcome::FailedAfterSubmission);
        assert_eq!(events[0].traffic.h2d_bytes, 64);
        assert_eq!(events[1].traffic, DeviceTelemetry::default());
        assert_eq!(events[1].outcome, Outcome::FailedAfterSubmission);
    }

    // keep: (a) launcher and graph calls count as launches, other runtime calls do not, and copies count by direction
    #[test]
    fn counts_launches_and_copies_by_direction() {
        let before = DeviceTelemetry::now();
        for symbol in [
            "bjg_outer_decode",
            "binary_jolt_launch_whir_transform",
            "cudaGraphLaunch",
        ] {
            called(symbol);
        }
        called("cudaStreamSynchronize");
        called("cudaEventSynchronize");
        called("cudaGraphInstantiateWithFlags");
        copied(MEMCPY_HOST_TO_DEVICE, 48);
        copied(MEMCPY_DEVICE_TO_HOST, 16);
        copied(0, 1 << 20);
        let delta = DeviceTelemetry::now().since(before);
        // Other tests may count concurrently, so each delta is a lower bound.
        assert!(delta.launches >= 3);
        assert!(delta.graph_instantiates >= 1 && delta.blocking_syncs >= 2);
        assert!(delta.h2d_bytes >= 48 && delta.d2h_bytes >= 16);
        assert_eq!(
            before.since(DeviceTelemetry::now()),
            DeviceTelemetry::default()
        );
    }

    // keep: (b) untracked work between stages (e.g. bind_placed_outer) counts once in chunk totals while isolated work is excluded, and direct vs graph-captured launches emit per chunk
    #[test]
    fn between_stage_work_counts_once_and_excludes_isolated() {
        #[derive(Default)]
        struct U64Fields(BTreeMap<&'static str, u64>);
        impl Visit for U64Fields {
            fn record_u64(&mut self, field: &Field, value: u64) {
                let _ = self.0.insert(field.name(), value);
            }
            fn record_debug(&mut self, _: &Field, _: &dyn Debug) {}
        }
        struct Capture(Arc<Mutex<Vec<BTreeMap<&'static str, u64>>>>);
        impl<S: Subscriber> Layer<S> for Capture {
            fn on_new_span(&self, attrs: &Attributes<'_>, _: &Id, _: Context<'_, S>) {
                if attrs.metadata().name() == "cuda.proof.telemetry" {
                    let mut fields = U64Fields::default();
                    attrs.record(&mut fields);
                    self.0
                        .lock()
                        .unwrap_or_else(PoisonError::into_inner)
                        .push(fields.0);
                }
            }
        }
        let emitted = Arc::new(Mutex::new(Vec::new()));
        let subscriber = tracing_subscriber::registry().with(Capture(Arc::clone(&emitted)));
        let events = tracing::subscriber::with_default(subscriber, || {
            called("cudaStreamSynchronize");
            let (_, mut events) = observe(Stage::Ingress, Producer::Batch, || {
                called("bjg_ingress_expand_tile_packed");
                Ok::<_, ()>(())
            });
            called("cudaGraphInstantiateWithFlags");
            called("cudaGraphLaunch");
            graph_executed(5);
            called("cudaStreamSynchronize");
            {
                let _isolated = Observation::isolate();
                called("bjg_round");
                called("cudaGraphInstantiateWithFlags");
                called("cudaGraphLaunch");
                graph_executed(7);
                called("cudaStreamSynchronize");
            }
            called("cudaStreamSynchronize");
            events.extend(
                observe(Stage::Outer, Producer::Batch, || {
                    called("bjg_outer_round");
                    Ok::<_, ()>(())
                })
                .1,
            );
            events.extend(
                observe(Stage::Open, Producer::Batch, || {
                    called("bjg_round");
                    let _isolated = Observation::isolate();
                    called("bjg_round");
                    Ok::<_, ()>(())
                })
                .1,
            );
            events
        });
        let proof = ProofExecution {
            session: 1,
            proof: 0,
            cut: None,
            scope: None,
            integer: false,
            image: false,
            diagnostic: false,
            events,
        };
        assert_eq!(proof.graph_instantiates(), 1);
        assert_eq!(proof.blocking_syncs(), 2);
        assert_eq!(proof.direct_launches(), 3);
        assert_eq!(proof.graph_captured_launches(), 5);
        assert_eq!(proof.graph_launches(), 1);
        assert_eq!(proof.events[1].traffic.launches, 1);
        assert_eq!(proof.events[1].traffic.graph_instantiates, 0);
        let spans = emitted.lock().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(spans.len(), 1);
        assert_eq!(spans[0].get("graph_instantiates"), Some(&1));
        assert_eq!(spans[0].get("blocking_syncs"), Some(&2));
        assert_eq!(spans[0].get("direct_launches"), Some(&3));
        assert_eq!(spans[0].get("graph_captured_launches"), Some(&5));
        assert_eq!(spans[0].get("graph_launches"), Some(&1));
        called("cudaGraphInstantiateWithFlags");
        let (_, standalone) = observe(Stage::Outer, Producer::Batch, || Ok::<_, ()>(()));
        assert_eq!(standalone[0].prior, DeviceTelemetry::default());
    }

    // keep: (a) launcher calls inside a capture count in `graph_nodes`, not launches, while the graph launch counts once, and the capture state is restored afterwards
    #[test]
    fn captured_launchers_count_as_graph_nodes() {
        let before = DeviceTelemetry::now();
        capturing(|| {
            called("bjg_outer_rows");
            called("binary_jolt_launch_outer_round");
        });
        assert!(!CAPTURING.get());
        called("cudaGraphLaunch");
        let delta = DeviceTelemetry::now().since(before);
        // Other tests may count concurrently, so each delta is a lower bound;
        // they never capture, so only this test adds captured calls.
        assert!(delta.launches >= 1);
        assert_eq!(delta.graph_nodes, 2);
    }

    // keep: (a) disabled instrumentation records no timestamps, while diagnostic mode captures intervals and preserves structure
    #[test]
    fn diagnostic_instrumentation_is_opt_in_and_restored() {
        use super::{diagnostic_enabled, next_session_id, with_diagnostic};

        assert!(!diagnostic_enabled());
        let (_, normal) = observe(Stage::Outer, Producer::Batch, || Ok::<_, ()>(()));
        assert!(normal[0].ns.is_none());

        let (_, measured) = with_diagnostic(true, || {
            assert!(diagnostic_enabled());
            assert!(Observation::isolate().start_ns.is_none());
            observe(Stage::Outer, Producer::Batch, || Ok::<_, ()>(()))
        });
        assert!(!diagnostic_enabled());
        assert!(measured[0].ns.as_ref().is_some_and(|r| r.start <= r.end));

        let a = ProofExecution {
            session: next_session_id(),
            proof: 0,
            cut: None,
            scope: None,
            integer: false,
            image: true,
            diagnostic: false,
            events: normal,
        };
        let b = ProofExecution {
            session: next_session_id(),
            proof: 1,
            diagnostic: true,
            events: measured,
            ..a.clone()
        };
        assert_ne!(a.session, b.session);
        assert!(a.matches_session(a.session, 0) && !a.matches_session(b.session, 0));
        assert!(a.same_proof_structure(&b));
    }

    // keep: (b) off-thread staged H2D attribution satisfies strict completion without double-count
    #[test]
    fn staged_ingress_local_h2d_attribution_satisfies_strict_completion() {
        const STAGED_BYTES: u64 = 1 << 30;
        let global_before = DeviceTelemetry::now().h2d_bytes;
        let (_, events) = observe(Stage::Ingress, Producer::Batch, || {
            called("bjg_ingress_expand_tile_packed");
            super::attribute_local_h2d(STAGED_BYTES);
            Ok::<_, ()>(())
        });
        assert_eq!(events.len(), 1);
        assert_eq!(events[0].traffic.h2d_bytes, STAGED_BYTES);
        assert_eq!(events[0].traffic.launches, 1);
        assert!(
            DeviceTelemetry::now()
                .h2d_bytes
                .saturating_sub(global_before)
                < STAGED_BYTES
        );
    }
}
