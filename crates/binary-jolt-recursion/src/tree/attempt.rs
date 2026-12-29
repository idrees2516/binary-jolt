use std::{
    panic::resume_unwind,
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc::{self, Receiver, SyncSender},
        Arc, Mutex,
    },
    thread::{self, Builder as ThreadBuilder, Scope, ScopedJoinHandle},
};

use binary_jolt_arith::family::capacity::RecordEntries;
use binary_jolt_verifier::{
    admission::{descriptor::MAX_DESCRIPTOR_BYTES, Admission, ContinuationPolicy},
    certified_advice::record_verifier_advice,
    join::union::{ChildKind, NodeChildren},
    proof::Header,
    snapshot::SnapshotCertificateBytes,
    verifier::check_packed_child_with_header,
};
use sha2::{Digest, Sha256};
use tracing::{dispatcher, Span};

use super::{
    node_input_send, over_budget,
    retry::{DagJob, NodeId, TreeDag},
    ChunkRequest, Error, Instant, NodeInput, NodeProof, NodeProver, NodeRowsError, Nodes, Output,
    PackError, PipelineResult, PlanError, ProofEvent, Range, RegistrationDescriptor,
};
use crate::{
    aggregator::MAX_GROUP_SIZE,
    continuation::{KeyRoute, Request},
    memory::NODE_ADVICE_BYTES,
    node::{LeafPreparation, NodeResult},
    node_rows::{estimate_node_rows, host_row_cap, ChildRowShape},
    recursion_union::{blob, Child, ADMISSION, FRAME},
};

/// Cap queued off-thread advice jobs (at most 16 raw chunk/frame copies in flight).
const MAX_ADVICE_AHEAD: usize = 16;
const BASE_TAG: u64 = 1;
const RECURSIVE_TAG: u64 = 2;
const ITEM_HEADER_BYTES: usize = 3 * size_of::<u64>();
const BLOB_ALIGNMENT: usize = 8;

/// Verified child metadata and prime certificates cached off the critical path.
pub(super) struct CachedChildAdvice {
    descriptor: Option<Vec<u8>>,
    verifier_advice: Vec<u8>,
    native_key: [u8; 32],
    plan_key: [u8; 32],
    pub(super) row_shape: ChildRowShape,
}

pub(super) type AdviceResult = Result<Arc<CachedChildAdvice>, u64>;

pub(super) enum AdviceLookup {
    NotQueued,
    Ready(AdviceResult),
    Disconnected,
}

pub(super) enum ChildAdvice {
    Pending(Receiver<AdviceResult>),
    Resolved(Option<AdviceResult>),
}

impl ChildAdvice {
    pub(super) fn resolve(&mut self) -> AdviceLookup {
        if let Self::Pending(rx) = self {
            *self = Self::Resolved(rx.recv().ok());
        }
        match self {
            Self::Resolved(Some(result)) => AdviceLookup::Ready(result.clone()),
            Self::Resolved(None) | Self::Pending(_) => AdviceLookup::Disconnected,
        }
    }
}

fn observe_child(
    h: &Header<'_>,
    r: &RegistrationDescriptor,
    proof: usize,
    cert: usize,
) -> CachedChildAdvice {
    let log_T = h.log_T().get();
    let native_key = native_key(r, log_T, h.log_K_ram(), h.records());
    CachedChildAdvice {
        descriptor: None,
        verifier_advice: Vec::new(),
        native_key,
        plan_key: plan_key(native_key, h.records()),
        row_shape: ChildRowShape::from_records(log_T, h.records(), proof, cert),
    }
}

pub(super) fn compute_base_child_advice(
    request_bytes: &[u8],
    base_admission: &Admission,
) -> Result<CachedChildAdvice, u64> {
    if base_admission.policy().continuation == ContinuationPolicy::RequireCertified {
        return Err(ADMISSION);
    }
    let req = Request::parse_embedded(request_bytes, |_| Ok(()))?;
    let desc = base_admission
        .continuation_advice_row(req.configuration)
        .ok_or(ADMISSION)?
        .encode();
    let cert = req.incoming.as_ref().map_or(0, |p| p.certificate.len());
    let mut obs = None;
    let ((), advice) = record_verifier_advice(ChildKind::Base, FRAME, || {
        req.with_admission(KeyRoute::Framed(base_admission), |prep, common| {
            check_packed_child_with_header(
                req.proof,
                &prep,
                &req.statement,
                Some(common),
                true,
                |h, r| {
                    obs = Some(observe_child(h, r, req.proof.len(), cert));
                },
            )
            .map_err(|_| FRAME)
        })?
    })?;
    if let Some(port) = req.incoming.as_ref() {
        let _ = SnapshotCertificateBytes::from_bytes(port.request.snapshot.n(), port.certificate)
            .map_err(|_| FRAME)?;
    }
    let mut entry = obs.ok_or(FRAME)?;
    entry.descriptor = Some(desc);
    entry.verifier_advice = advice;
    Ok(entry)
}

fn compute_recursive_child_advice(
    frame_bytes: &[u8],
    node_admission: &Admission,
) -> Result<CachedChildAdvice, u64> {
    let child = Child::parse(frame_bytes)?;
    let mut obs = None;
    let ((), advice) = record_verifier_advice(ChildKind::Recursive, FRAME, || {
        child.with_node_using(
            node_admission,
            |p| p,
            |node| {
                check_packed_child_with_header(
                    node.proof,
                    node.preprocessing,
                    node.statement,
                    None,
                    false,
                    |h, r| {
                        obs = Some(observe_child(h, r, node.proof.len(), 0));
                    },
                )
                .map_err(|_| FRAME)
            },
        )
    })?;
    let mut entry = obs.ok_or(FRAME)?;
    entry.verifier_advice = advice;
    Ok(entry)
}

/// Per-chunk advice slots backed by one-shot channels filled by [`AdviceWorker`].
pub(super) struct BaseAdviceCache {
    slots: Mutex<Vec<Option<Arc<Mutex<ChildAdvice>>>>>,
    panicked: Arc<AtomicBool>,
    stopped: Arc<AtomicBool>,
}

impl BaseAdviceCache {
    fn insert(&self, index: usize, advice: ChildAdvice) {
        if let Ok(mut slots) = self.slots.lock() {
            if slots.len() <= index {
                slots.resize_with(index + 1, || None);
            }
            if let Some(slot) = slots.get_mut(index) {
                *slot = Some(Arc::new(Mutex::new(advice)));
            }
        }
    }

    pub(super) fn get(&self, index: usize) -> AdviceLookup {
        let Ok(slots) = self.slots.lock() else {
            return AdviceLookup::Disconnected;
        };
        let Some(cell) = slots.get(index).and_then(Option::as_ref).cloned() else {
            return AdviceLookup::NotQueued;
        };
        drop(slots);
        cell.lock()
            .map_or(AdviceLookup::Disconnected, |mut entry| entry.resolve())
    }

    pub(super) fn is_panicked(&self) -> bool {
        self.panicked.load(Ordering::Acquire)
    }

    fn is_stopped(&self) -> bool {
        self.stopped.load(Ordering::Acquire)
    }
}

struct PanicGuard<'a>(&'a AtomicBool);
impl Drop for PanicGuard<'_> {
    fn drop(&mut self) {
        if thread::panicking() {
            self.0.store(true, Ordering::Release);
        }
    }
}

fn join_or_unwind<T>(handle: Option<ScopedJoinHandle<'_, T>>) {
    if let Some(Err(payload)) = handle.map(ScopedJoinHandle::join) {
        if !thread::panicking() {
            resume_unwind(payload);
        }
    }
}

type AdviceJob = (bool, Vec<u8>, SyncSender<AdviceResult>);

/// Single background worker pre-computing base and recursive child advice off the critical path.
pub(super) struct AdviceWorker<'scope> {
    cache: Arc<BaseAdviceCache>,
    stop: Arc<AtomicBool>,
    tx: Option<SyncSender<AdviceJob>>,
    handle: Option<ScopedJoinHandle<'scope, ()>>,
}

impl<'scope> AdviceWorker<'scope> {
    pub(super) fn spawn<'env>(
        scope: &'scope Scope<'scope, 'env>,
        base_admission: &'env Admission,
        node_admission: &'env Admission,
    ) -> Self {
        Self::spawn_with(scope, move |is_base, bytes| {
            if is_base {
                compute_base_child_advice(bytes, base_admission)
            } else {
                compute_recursive_child_advice(bytes, node_admission)
            }
        })
    }

    fn spawn_with<'env>(
        scope: &'scope Scope<'scope, 'env>,
        compute: impl Fn(bool, &[u8]) -> Result<CachedChildAdvice, u64> + Send + 'env,
    ) -> Self {
        let panicked = Arc::new(AtomicBool::new(false));
        let stop = Arc::new(AtomicBool::new(false));
        let cache = Arc::new(BaseAdviceCache {
            slots: Mutex::new(Vec::new()),
            panicked: Arc::clone(&panicked),
            stopped: Arc::clone(&stop),
        });
        let (tx, handle) = rayon::current_thread_index()
            .is_none()
            .then(|| {
                let (tx, rx) = mpsc::sync_channel::<AdviceJob>(MAX_ADVICE_AHEAD);
                let worker_stop = Arc::clone(&stop);
                let disp = dispatcher::get_default(Clone::clone);
                ThreadBuilder::new()
                    .name("jolt-node-advice".to_owned())
                    .spawn_scoped(scope, move || {
                        let _outer = PanicGuard(&panicked);
                        dispatcher::with_default(&disp, || {
                            for (is_base, bytes, reply) in rx {
                                if worker_stop.load(Ordering::Acquire) {
                                    break;
                                }
                                // Drop guard before reply so waking waiters see panicked == true.
                                let _guard = PanicGuard(&panicked);
                                let _ = reply.send(compute(is_base, &bytes).map(Arc::new));
                            }
                        });
                    })
                    .ok()
                    .map(|h| (tx, h))
            })
            .flatten()
            .unzip();
        Self {
            cache,
            stop,
            tx,
            handle,
        }
    }

    fn submit(&self, is_base: bool, bytes: Vec<u8>) -> Option<ChildAdvice> {
        let (reply, rx) = mpsc::sync_channel(1);
        self.tx.as_ref()?.try_send((is_base, bytes, reply)).ok()?;
        Some(ChildAdvice::Pending(rx))
    }

    pub(super) fn submit_base(&self, index: usize, request: Vec<u8>) {
        if let Some(advice) = self.submit(true, request) {
            self.cache.insert(index, advice);
        }
    }

    pub(super) fn submit_recursive(&self, frame: Vec<u8>) -> Option<ChildAdvice> {
        self.submit(false, frame)
    }

    pub(super) fn base_cache(&self) -> Arc<BaseAdviceCache> {
        Arc::clone(&self.cache)
    }

    pub(super) fn cancel(&mut self) {
        self.stop.store(true, Ordering::Release);
        drop(self.tx.take());
    }
}

impl Drop for AdviceWorker<'_> {
    fn drop(&mut self) {
        self.cancel();
        join_or_unwind(self.handle.take());
    }
}

fn frame_cached_advice(
    kind: ChildKind,
    bodies: &[&[u8]],
    cached: &[Arc<CachedChildAdvice>],
    context: &[u8],
    attempt: &mut NodeAttempt,
) -> NodeResult<NodeInput> {
    let err = || PackError::from(FRAME);
    let _ = NodeChildren::new(kind, bodies.len()).map_err(|_| err())?;
    if bodies.len() != cached.len() {
        return Err(err().into());
    }
    let tag = if kind == ChildKind::Base {
        BASE_TAG
    } else {
        RECURSIVE_TAG
    };
    let align = |n: usize| n.checked_next_multiple_of(BLOB_ALIGNMENT);
    let mut item_lens = [0_usize; MAX_GROUP_SIZE];
    let mut shapes = Vec::with_capacity(bodies.len());
    let mut bytes = (bodies.len() + 1)
        .checked_mul(size_of::<u64>())
        .ok_or_else(err)?;
    for (i, (&body, entry)) in bodies.iter().zip(cached).enumerate() {
        let desc = if kind == ChildKind::Base && i == 0 {
            let d = entry.descriptor.as_deref().ok_or_else(err)?;
            if d.len() > MAX_DESCRIPTOR_BYTES {
                return Err(err().into());
            }
            8 + d.len().next_multiple_of(BLOB_ALIGNMENT)
        } else {
            0
        };
        let item_len = ITEM_HEADER_BYTES
            .checked_add(desc)
            .and_then(|n| n.checked_add(align(body.len())?))
            .and_then(|n| n.checked_add(align(entry.verifier_advice.len())?))
            .ok_or_else(err)?;
        item_lens[i] = item_len;
        bytes = bytes.checked_add(item_len).ok_or_else(err)?;
        attempt.child_keys[i] = Some(entry.native_key);
        attempt.plan_keys[i] = Some(entry.plan_key);
        shapes.push(entry.row_shape);
    }
    if bytes > NODE_ADVICE_BYTES {
        return Err(PackError::AboveCap { bytes }.into());
    }
    let mut frame = Vec::new();
    frame.try_reserve_exact(bytes).map_err(|_| err())?;
    frame.extend_from_slice(&(bodies.len() as u64).to_le_bytes());
    for &len in &item_lens[..bodies.len()] {
        frame.extend_from_slice(&(len as u64).to_le_bytes());
    }
    for (i, (&body, entry)) in bodies.iter().zip(cached).enumerate() {
        frame.extend_from_slice(&tag.to_le_bytes());
        if kind == ChildKind::Base && i == 0 {
            if let Some(d) = entry.descriptor.as_deref() {
                blob(&mut frame, d);
            }
        }
        blob(&mut frame, body);
        blob(&mut frame, &entry.verifier_advice);
    }
    attempt.distinct_plan_keys = Some(
        cached
            .iter()
            .enumerate()
            .filter(|(i, e)| !cached[..*i].iter().any(|p| p.plan_key == e.plan_key))
            .count(),
    );
    attempt.estimated_rows = Some(estimate_node_rows(&shapes));
    attempt.advice_bytes = Some(frame.len());
    node_input_send(context, attempt.interval.clone(), frame)
}

pub(super) fn native_key(
    row: &RegistrationDescriptor,
    log_T: u8,
    log_ram: u8,
    records: &RecordEntries,
) -> [u8; 32] {
    let caps = row.fields().caps;
    let mut hash = Sha256::new();
    hash.update(row.digest().0);
    for cap in [
        caps.tiles,
        caps.expanded_coefficients,
        caps.pointer_read_entries,
    ] {
        hash.update(cap.to_le_bytes());
    }
    hash.update([log_T, log_ram]);
    for entry in records.iter().filter(|entry| !entry.ty().is_integer()) {
        hash.update([entry.ty().id()]);
        hash.update(entry.capacity().to_le_bytes());
    }
    hash.finalize().into()
}

// Live counts affect the rebind only and are absent from both cache keys.
fn plan_key(native: [u8; 32], records: &RecordEntries) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(native);
    for entry in records.iter().rev().filter(|entry| entry.ty().is_integer()) {
        hash.update([entry.ty().id()]);
        hash.update(entry.capacity().to_le_bytes());
    }
    hash.finalize().into()
}

/// Measurements for one attempt, including framing and any failed phase.
#[derive(Default)]
pub struct NodeAttempt {
    pub route: Option<&'static str>,
    pub interval: Range<usize>,
    pub group: Option<NodeChildren>,
    pub retry: bool,
    pub child_intervals: [[usize; 2]; MAX_GROUP_SIZE],
    pub child_keys: [Option<[u8; 32]>; MAX_GROUP_SIZE],
    pub plan_keys: [Option<[u8; 32]>; MAX_GROUP_SIZE],
    pub distinct_plan_keys: Option<usize>,
    pub advice_bytes: Option<usize>,
    pub estimated_rows: Option<usize>,
    pub expanded_rows: Option<usize>,
    pub rows_lower_bound: bool,
    pub proof_bytes: Option<usize>,
    pub frame_bytes: Option<usize>,
    pub prove_seconds: Option<f64>,
    pub verify_seconds: Option<f64>,
    pub elapsed_seconds: f64,
    pub failed_phase: Option<&'static str>,
    pub error: Option<String>,
    pub overflow: bool,
}

impl NodeAttempt {
    pub fn record_failure(&mut self, phase: &'static str, error: &(dyn Error + 'static)) {
        self.failed_phase = Some(phase);
        self.error = Some(error.to_string());
        self.overflow = over_budget(error);
        if let Some(PackError::AboveCap { bytes }) = error.downcast_ref() {
            self.advice_bytes = Some(*bytes);
        }
        if let Some(NodeRowsError::AboveCap { rows, cap }) = error.downcast_ref() {
            if rows.checked_sub(1) == Some(*cap) {
                self.expanded_rows = Some(*rows);
                self.rows_lower_bound = true;
            }
        }
    }

    /// Pre-attempt heuristic estimate paired with completed expanded rows (`None` for cap-stopped traces).
    pub fn estimated_vs_actual_rows(&self) -> Option<(usize, usize)> {
        (!self.rows_lower_bound)
            .then(|| self.estimated_rows.zip(self.expanded_rows))
            .flatten()
    }
}

struct PreparedWork<R> {
    attempt: NodeAttempt,
    children: Vec<Output>,
    outcome: PreparedOutcome<R>,
}

enum PreparedOutcome<R> {
    Ready(R),
    NeedsFullPrepare(NodeInput),
    Failed(&'static str, Box<dyn Error + Send + Sync>),
}

/// A node already packing and preparing on a background CPU thread.
pub(super) struct PreparedHandle<'scope, R> {
    interval: Range<usize>,
    cancel: Arc<AtomicBool>,
    handle: Option<ScopedJoinHandle<'scope, PreparedWork<R>>>,
}

impl<R> PreparedHandle<'_, R> {
    fn cancel(&self) {
        self.cancel.store(true, Ordering::Release);
    }

    fn join(mut self) -> Result<PreparedWork<R>, PlanError> {
        let handle = self.handle.take().ok_or(PlanError::Order)?;
        Ok(handle.join().unwrap_or_else(|p| resume_unwind(p)))
    }
}

impl<R> Drop for PreparedHandle<'_, R> {
    fn drop(&mut self) {
        self.cancel();
        join_or_unwind(self.handle.take());
    }
}

type SpeculativeHandle<'scope, R> = (Range<usize>, PreparedHandle<'scope, R>);
struct Pending<'scope, R>(NodeId, bool, bool, PreparedHandle<'scope, R>);

/// Early first-leaf CPU preparation, optionally paired with a speculative left half.
pub(super) struct EarlyStart<'scope, R> {
    first: PreparedHandle<'scope, R>,
    spec: Option<SpeculativeHandle<'scope, R>>,
}

impl<R> EarlyStart<'_, R> {
    pub(super) fn cancel(&self) {
        self.first.cancel();
        if let Some((_, spec)) = self.spec.as_ref() {
            spec.cancel();
        }
    }
}

pub(super) struct EarlyContext<'env, I> {
    pub(super) image: &'env I,
    pub(super) base_admission: &'env Admission,
    pub(super) base_advice: Arc<BaseAdviceCache>,
    pub(super) parent_span: Span,
}

fn base_dag_job(interval: Range<usize>) -> DagJob {
    DagJob {
        interval,
        retry: false,
        children: Vec::new(),
        can_split: false,
    }
}

fn predicted_left_job(shapes: &[ChildRowShape], interval: &Range<usize>) -> Option<DagJob> {
    (interval.len() >= 2
        && shapes
            .get(interval.clone())
            .is_some_and(|group| estimate_node_rows(group) > host_row_cap()))
    .then(|| base_dag_job(interval.start..(interval.start + interval.len() / 2)))
}

fn spawn_worker<'scope, 'env, P: NodeProver>(
    scope: &'scope Scope<'scope, 'env>,
    name: &str,
    job: DagJob,
    image: &'env P::Image,
    parent: Span,
    prepare_fn: LeafPreparation<P::Image, P::Request>,
    pack: impl FnOnce(&mut NodeAttempt, &mut [Output]) -> NodeResult<NodeInput> + Send + 'env,
) -> Option<PreparedHandle<'scope, P::Request>>
where
    P::Request: 'scope,
{
    let interval = job.interval.clone();
    let cancel = Arc::new(AtomicBool::new(false));
    let worker_cancel = Arc::clone(&cancel);
    let disp = dispatcher::get_default(Clone::clone);
    let handle = ThreadBuilder::new()
        .name(name.to_owned())
        .spawn_scoped(scope, move || {
            dispatcher::with_default(&disp, || {
                run_prepare::<P>(job, Some(&worker_cancel), image, &parent, prepare_fn, pack)
            })
        })
        .ok()?;
    Some(PreparedHandle {
        interval,
        cancel,
        handle: Some(handle),
    })
}

/// Spawns early CPU preparation for `interval` and, when `shapes` predicts overflow,
/// speculative left-half preparation for `interval.start..mid`.
pub(super) fn spawn_early_leaves<'scope, 'env, P: NodeProver>(
    scope: &'scope Scope<'scope, 'env>,
    interval: Range<usize>,
    chunks: &[ChunkRequest],
    shapes: &[ChildRowShape],
    context: &[u8],
    ctx: EarlyContext<'env, P::Image>,
) -> Option<EarlyStart<'scope, P::Request>>
where
    P::Request: 'scope,
{
    let prepare_fn = rayon::current_thread_index()
        .is_none()
        .then(|| P::prepare_ahead(None))
        .flatten()?;
    let spawn_one = |name: &str, job: DagJob| {
        let requests: Vec<Vec<u8>> = chunks
            .get(job.interval.clone())?
            .iter()
            .map(|c| c.request.clone())
            .collect();
        let (owned_ctx, advice) = (context.to_vec(), Arc::clone(&ctx.base_advice));
        spawn_worker::<P>(
            scope,
            name,
            job,
            ctx.image,
            ctx.parent_span.clone(),
            prepare_fn,
            move |a, _| {
                let refs: Vec<&[u8]> = requests.iter().map(Vec::as_slice).collect();
                pack_base_slice(&refs, ctx.base_admission, Some(&advice), &owned_ctx, a)
            },
        )
    };
    let first = spawn_one("jolt-node-early", base_dag_job(interval.clone()))?;
    let spec = predicted_left_job(shapes, &interval)
        .and_then(|job| spawn_one("jolt-node-spec", job))
        .map(|h| (interval, h));
    Some(EarlyStart { first, spec })
}

struct SharedInputs<'a, I> {
    chunks: &'a [ChunkRequest],
    chunk_shapes: &'a [ChildRowShape],
    base_admission: &'a Admission,
    node_admission: &'a Admission,
    context: &'a [u8],
    image: &'a I,
    base_advice: Option<&'a BaseAdviceCache>,
    tree: &'a Span,
}

impl<I> Clone for SharedInputs<'_, I> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<I> Copy for SharedInputs<'_, I> {}

fn resolve_advice(
    cached: AdviceLookup,
    base_advice: Option<&BaseAdviceCache>,
    compute: impl FnOnce() -> Result<CachedChildAdvice, u64>,
) -> NodeResult<Arc<CachedChildAdvice>> {
    match cached {
        AdviceLookup::Ready(result) => Ok(result.map_err(PackError::from)?),
        AdviceLookup::NotQueued | AdviceLookup::Disconnected
            if base_advice.is_some_and(BaseAdviceCache::is_panicked) =>
        {
            Err("advice worker panicked".into())
        }
        AdviceLookup::NotQueued => Ok(Arc::new(compute().map_err(PackError::from)?)),
        AdviceLookup::Disconnected if base_advice.is_some_and(BaseAdviceCache::is_stopped) => {
            Err("advice worker cancelled".into())
        }
        AdviceLookup::Disconnected => Err("advice worker disconnected".into()),
    }
}

fn pack_base_slice(
    bodies: &[&[u8]],
    base_admission: &Admission,
    base_advice: Option<&BaseAdviceCache>,
    context: &[u8],
    attempt: &mut NodeAttempt,
) -> NodeResult<NodeInput> {
    let start = attempt.interval.start;
    let len = attempt.interval.len();
    attempt.group = Some(NodeChildren::new(ChildKind::Base, len)?);
    if bodies.len() != len {
        return Err(PlanError::Order.into());
    }
    let mut entries = Vec::with_capacity(len);
    for (offset, &body) in bodies.iter().enumerate() {
        let index = start + offset;
        attempt.child_intervals[offset] = [index, index + 1];
        entries.push(resolve_advice(
            base_advice.map_or(AdviceLookup::NotQueued, |c| c.get(index)),
            base_advice,
            || compute_base_child_advice(body, base_admission),
        )?);
    }
    frame_cached_advice(ChildKind::Base, bodies, &entries, context, attempt)
}

fn pack_input<I>(
    shared: SharedInputs<'_, I>,
    attempt: &mut NodeAttempt,
    nodes: &mut [Output],
) -> NodeResult<NodeInput> {
    let mut bodies = [&[] as &[u8]; MAX_GROUP_SIZE];
    if nodes.is_empty() {
        let reqs = shared
            .chunks
            .get(attempt.interval.clone())
            .ok_or(PlanError::Order)?;
        if reqs.len() > MAX_GROUP_SIZE {
            return Err(PlanError::Order.into());
        }
        for (slot, chunk) in bodies.iter_mut().zip(reqs) {
            *slot = chunk.request.as_slice();
        }
        return pack_base_slice(
            &bodies[..reqs.len()],
            shared.base_admission,
            shared.base_advice,
            shared.context,
            attempt,
        );
    }
    let len = nodes.len();
    attempt.group = Some(NodeChildren::new(ChildKind::Recursive, len)?);
    let mut entries = Vec::with_capacity(len);
    for (i, child) in nodes.iter_mut().enumerate() {
        entries.push(resolve_advice(
            child.resolve_advice(),
            shared.base_advice,
            || compute_recursive_child_advice(&child.proof.frame, shared.node_admission),
        )?);
        bodies[i] = child.proof.frame.as_slice();
        attempt.child_intervals[i] = [child.proof.interval.start, child.proof.interval.end];
    }
    frame_cached_advice(
        ChildKind::Recursive,
        &bodies[..len],
        &entries,
        shared.context,
        attempt,
    )
}

fn prepare_with_span<P: NodeProver>(
    image: &P::Image,
    input: &NodeInput,
    parent: &Span,
    prepare: LeafPreparation<P::Image, P::Request>,
) -> NodeResult<P::Request> {
    tracing::info_span!(parent: parent, "recursion.node.prepare", start = input.interval.start, end = input.interval.end)
        .in_scope(|| prepare(image, &input.public, &input.advice))
}

fn run_prepare<P: NodeProver>(
    mut job: DagJob,
    cancel: Option<&AtomicBool>,
    image: &P::Image,
    parent: &Span,
    prepare_fn: LeafPreparation<P::Image, P::Request>,
    pack: impl FnOnce(&mut NodeAttempt, &mut [Output]) -> NodeResult<NodeInput>,
) -> PreparedWork<P::Request> {
    let mut attempt = NodeAttempt {
        interval: job.interval.clone(),
        retry: job.retry,
        ..NodeAttempt::default()
    };
    let cancelled = || cancel.is_some_and(|f| f.load(Ordering::Acquire));
    let outcome = if cancelled() {
        PreparedOutcome::Failed("cancelled", "prepared node cancelled".into())
    } else {
        let packed = tracing::info_span!(parent: parent, "recursion.node.pack", start = job.interval.start, end = job.interval.end)
            .in_scope(|| pack(&mut attempt, &mut job.children));
        match packed {
            Err(error) => PreparedOutcome::Failed("pack", error),
            Ok(_) if cancelled() => {
                PreparedOutcome::Failed("cancelled", "prepared node cancelled".into())
            }
            Ok(input) => match prepare_with_span::<P>(image, &input, parent, prepare_fn) {
                Ok(request) => PreparedOutcome::Ready(request),
                Err(error)
                    if cancel.is_some()
                        && matches!(error.downcast_ref::<NodeRowsError>(), Some(NodeRowsError::AboveCap { cap, .. }) if *cap < host_row_cap()) =>
                {
                    PreparedOutcome::NeedsFullPrepare(input)
                }
                Err(error) => PreparedOutcome::Failed("prepare", error),
            },
        }
    };
    PreparedWork {
        attempt,
        children: job.children,
        outcome,
    }
}

fn spawn_spec_for<'scope, 'env, P: NodeProver>(
    scope: &'scope Scope<'scope, 'env>,
    parent: &Range<usize>,
    shared: SharedInputs<'env, P::Image>,
) -> Option<SpeculativeHandle<'scope, P::Request>>
where
    P::Request: 'scope,
{
    spawn_worker::<P>(
        scope,
        "jolt-node-spec",
        predicted_left_job(shared.chunk_shapes, parent)?,
        shared.image,
        shared.tree.clone(),
        P::prepare_ahead(None)?,
        move |a, c| pack_input(shared, a, c),
    )
    .map(|h| (parent.clone(), h))
}

fn spawn_next_ahead<'scope, 'env, P: NodeProver>(
    scope: &'scope Scope<'scope, 'env>,
    dag: &mut TreeDag,
    shared: SharedInputs<'env, P::Image>,
    active: Option<&P::Request>,
    speculative: &mut Option<SpeculativeHandle<'scope, P::Request>>,
) -> PipelineResult<Option<Pending<'scope, P::Request>>>
where
    P::Request: 'scope,
{
    let (Some(prepare_fn), Some(id)) = (P::prepare_ahead(active), dag.pick_next_ready()) else {
        return Ok(None);
    };
    let job = dag.take_job(id)?;
    let (retry, can_split) = (job.retry, job.can_split);
    if speculative.is_none() && job.children.is_empty() && can_split {
        *speculative = spawn_spec_for::<P>(scope, &job.interval, shared);
    }
    let handle = spawn_worker::<P>(
        scope,
        "jolt-node-prepare",
        job,
        shared.image,
        shared.tree.clone(),
        prepare_fn,
        move |a, c| pack_input(shared, a, c),
    )
    .ok_or("failed to spawn node prepare worker")?;
    Ok(Some(Pending(id, retry, can_split, handle)))
}

impl<P: NodeProver, F: FnMut(ProofEvent<'_>) -> PipelineResult<()>> Nodes<'_, '_, P, F> {
    #[cfg(test)]
    pub(super) fn join(&mut self, children: Vec<Output>, retry: bool) -> PipelineResult<Output> {
        self.run_dag(TreeDag::from_join(children, retry)?, None)
    }

    pub(super) fn run_dag(
        &mut self,
        mut dag: TreeDag,
        early: Option<EarlyStart<'_, P::Request>>,
    ) -> PipelineResult<Output> {
        let base_cache = self.advice_worker.map(AdviceWorker::base_cache);
        let tree = Span::current();
        let shared = SharedInputs {
            chunks: self.driver.chunks.as_slice(),
            chunk_shapes: self.chunk_shapes,
            base_admission: self.base_admission,
            node_admission: self.node_admission,
            context: self.context,
            image: self.image,
            base_advice: base_cache.as_deref(),
            tree: &tree,
        };
        let (advice_worker, prover, observe) = (
            self.advice_worker,
            &mut self.driver.prover,
            &mut self.driver.observe,
        );
        let allow_bg = rayon::current_thread_index().is_none();

        thread::scope(|scope| {
            let (mut ahead, mut speculative) = (None, None);
            if let Some(early) = early {
                if let Some(id) = dag
                    .pick_next_ready()
                    .filter(|&id| dag.interval(id) == &early.first.interval)
                {
                    let job = dag.take_job(id)?;
                    speculative = early.spec.filter(|(p, _)| *p == job.interval);
                    ahead = Some(Pending(id, job.retry, job.can_split, early.first));
                } else {
                    early.cancel();
                }
            }

            while !dag.is_complete() {
                let started = Instant::now();
                let pending = if let Some(adopted) = ahead.take() {
                    Ok(adopted)
                } else {
                    let id = dag.pick_next_ready().ok_or(PlanError::Order)?;
                    let job = dag.take_job(id)?;
                    if job.children.is_empty()
                        && speculative
                            .as_ref()
                            .is_some_and(|(_, h)| h.interval == job.interval)
                    {
                        let (_, handle) = speculative.take().ok_or(PlanError::Order)?;
                        Ok(Pending(id, job.retry, job.can_split, handle))
                    } else {
                        Err((id, job))
                    }
                };
                let (id, retry, can_split, iv) = match &pending {
                    Ok(Pending(id, r, cs, h)) => (*id, *r, *cs, h.interval.clone()),
                    Err((id, job)) => (*id, job.retry, job.can_split, job.interval.clone()),
                };
                if allow_bg && !can_split && ahead.is_none() {
                    ahead = spawn_next_ahead::<P>(scope, &mut dag, shared, None, &mut speculative)?;
                }
                let span =
                    tracing::info_span!("recursion.node", start = iv.start, end = iv.end, retry);
                let work = match pending {
                    Ok(Pending(_, _, _, handle)) => {
                        let mut w = handle.join()?;
                        w.attempt.retry = retry;
                        w
                    }
                    Err((_, job)) => {
                        if allow_bg && can_split && job.children.is_empty() && speculative.is_none()
                        {
                            speculative = spawn_spec_for::<P>(scope, &iv, shared);
                        }
                        span.in_scope(|| {
                            run_prepare::<P>(job, None, shared.image, &span, P::prepare, |a, c| {
                                pack_input(shared, a, c)
                            })
                        })
                    }
                };

                let _entered = span.enter();
                let PreparedWork {
                    mut attempt,
                    children,
                    outcome,
                } = work;
                let node_result: Result<NodeProof, (&'static str, Box<dyn Error>)> = (|| {
                    let request = match outcome {
                        PreparedOutcome::Ready(r) => r,
                        PreparedOutcome::NeedsFullPrepare(input) => {
                            prepare_with_span::<P>(shared.image, &input, &span, P::prepare)
                                .map_err(|e| ("prepare", e as Box<dyn Error>))?
                        }
                        PreparedOutcome::Failed(phase, error) => {
                            return Err((phase, error as Box<dyn Error>));
                        }
                    };
                    if speculative
                        .as_ref()
                        .is_some_and(|(p, _)| *p == attempt.interval)
                    {
                        drop(speculative.take());
                    }
                    attempt.expanded_rows = P::expanded_rows(&request);
                    if allow_bg && ahead.is_none() {
                        ahead = spawn_next_ahead::<P>(
                            scope,
                            &mut dag,
                            shared,
                            Some(&request),
                            &mut speculative,
                        )
                        .map_err(|e| ("prepare", e))?;
                    }
                    attempt.route = Some(prover.route());
                    let prove_start = Instant::now();
                    let proof = prover
                        .dispatch(shared.image, request)
                        .map_err(|e| ("prove", e as Box<dyn Error>))?;
                    attempt.prove_seconds = Some(prove_start.elapsed().as_secs_f64());
                    attempt.proof_bytes = P::proof_bytes(&proof);
                    let verify_start = Instant::now();
                    let node = tracing::info_span!("recursion.node.verify")
                        .in_scope(|| P::verify(shared.image, proof))
                        .map_err(|e| ("verify", e as Box<dyn Error>))?;
                    attempt.verify_seconds = Some(verify_start.elapsed().as_secs_f64());
                    attempt.frame_bytes = Some(node.frame.len());
                    attempt.expanded_rows = Some(node.expanded_rows);
                    node.check_interval(&attempt.interval)
                        .map_err(|e| ("verify", e))?;
                    Ok(node)
                })(
                );

                attempt.elapsed_seconds = started.elapsed().as_secs_f64();
                if let Err((phase, error)) = &node_result {
                    attempt.record_failure(phase, error.as_ref());
                }
                // Errors from an observer are never a reason to regroup the tree.
                observe(ProofEvent::NodeAttempt(&attempt))
                    .map_err(|e| format!("node observer: {e}"))?;
                match node_result {
                    Ok(node) => {
                        observe(ProofEvent::Node {
                            interval: (node.interval.start, node.interval.end),
                            frame: &node.frame,
                            expanded_rows: node.expanded_rows,
                        })
                        .map_err(|e| format!("node observer: {e}"))?;
                        let advice = (!dag.is_root_candidate(id))
                            .then(|| {
                                advice_worker.and_then(|w| w.submit_recursive(node.frame.clone()))
                            })
                            .flatten();
                        dag.complete(id, node, children, advice)?;
                    }
                    Err((_, error)) => {
                        if let Some(Pending(aid, _, _, handle)) = ahead.take() {
                            handle.cancel();
                            let w = handle.join()?;
                            drop(w.outcome);
                            dag.restore_job(aid, w.children);
                        }
                        if !over_budget(error.as_ref())
                            || speculative
                                .as_ref()
                                .is_some_and(|(p, _)| *p != attempt.interval)
                        {
                            drop(speculative.take());
                        }
                        dag.fail_and_retry(id, children, error)?;
                    }
                }
            }
            dag.root()
        })
    }
}

#[cfg(test)]
mod tests {
    use std::{
        panic::{catch_unwind, AssertUnwindSafe},
        sync::{atomic::AtomicUsize, Arc, Barrier, Mutex},
    };

    use binary_jolt_arith_test_support::asm;
    use binary_jolt_verifier::{
        admission::{
            descriptor::rows::{self, RV64IM_ALL_XBIGINT},
            Admission, DescriptorPolicy,
        },
        continuation::Role,
        join::group::{InteriorPort, NodeKind, Port, PredecessorPort},
        proof::stream::list::List,
    };
    use common::{constants::RAM_START_ADDRESS, jolt_device::MemoryConfig};
    use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

    use super::{
        super::{
            plan::{ChunkBudget, GroupBudget, Plan},
            retry::ValidChildFrame,
            Driver,
        },
        *,
    };
    use crate::{
        aggregator::{encode_checked, node_children, AdviceChild, NodeRoute, NodeScopes},
        block_stream::{ProgramRequest, RamPlan, StreamEvent, StreamPurpose, CHUNK_CAP},
        envelope::Reader,
        guest::GuestImage,
        memory::NODE_ADVICE_BYTES,
        node::NodeImage,
        recursion_union::{padded_blob, Child},
    };

    // keep: (b) a worker panic must reach the caller with its original payload.
    #[test]
    #[should_panic(expected = "speculative packing failed")]
    #[expect(clippy::panic, reason = "simulate a panic in the preparation worker")]
    fn prefetch_propagates_worker_panic() {
        thread::scope(|scope| {
            let worker = scope.spawn(|| panic!("speculative packing failed"));
            let handle = PreparedHandle::<()> {
                interval: 0..1,
                cancel: Arc::new(AtomicBool::new(false)),
                handle: Some(worker),
            };
            let _ = handle.join();
        });
    }

    // keep: (b) advice worker panic wakes blocked base and recursive waiters and propagates
    #[test]
    #[expect(
        clippy::panic,
        clippy::expect_used,
        reason = "simulate an advice worker panic and assert immediate wakeup plus propagation"
    )]
    fn advice_worker_panic_wakes_waiters_and_propagates() {
        let entered = Arc::new(Barrier::new(2));
        let entered_worker = Arc::clone(&entered);
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            thread::scope(|scope| {
                let worker = AdviceWorker::spawn_with(scope, move |is_base, _| {
                    if is_base {
                        let _ = entered_worker.wait();
                        panic!("advice worker boom");
                    }
                    Err(FRAME)
                });
                let cache = worker.base_cache();
                worker.submit_base(0, b"first".to_vec());
                worker.submit_base(1, b"second".to_vec());
                let mut rec = worker
                    .submit_recursive(b"frame".to_vec())
                    .expect("recursive job submitted");
                let waiter = scope.spawn(move || {
                    let first = cache.get(0);
                    let second = cache.get(1);
                    let rec_entry = rec.resolve();
                    (
                        matches!(first, AdviceLookup::Disconnected),
                        matches!(second, AdviceLookup::Disconnected),
                        matches!(rec_entry, AdviceLookup::Disconnected),
                        cache.is_panicked(),
                    )
                });
                let _ = entered.wait();
                let result = waiter.join().expect("waiter must not hang");
                assert_eq!(result, (true, true, true, true));
            });
        }));
        let payload = outcome.expect_err("advice worker panic must propagate");
        let message = payload
            .downcast_ref::<&str>()
            .copied()
            .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
            .unwrap_or("");
        assert!(
            message.contains("advice worker boom"),
            "unexpected panic: {message}"
        );
    }

    // keep: (b) a returned advice worker error reaches the caller via PackError::from without
    // repeating the work inline, while unqueued children compute inline and cancellation stays distinct
    #[test]
    #[expect(
        clippy::expect_used,
        reason = "assert worker error caching, inline-only fallback, and cancel distinction"
    )]
    fn advice_worker_error_propagates_without_repeating_work() -> PipelineResult<()> {
        const BASE_ERR: u64 = 0x1234;
        const REC_ERR: u64 = 0x5678;
        const INLINE_ERR: u64 = 0x9ABC;
        let base_row = rows::scoped_eth_block(RV64IM_ALL_XBIGINT)?;
        let base_admission = Admission::admit(
            DescriptorPolicy::with_continuations(CHUNK_CAP),
            &base_row.encode(),
        )?;
        let base_calls = Arc::new(AtomicUsize::new(0));
        let rec_calls = Arc::new(AtomicUsize::new(0));
        let inline_calls = AtomicUsize::new(0);
        let hold = Arc::new(Barrier::new(2));
        let release = Arc::new(Barrier::new(2));

        thread::scope(|scope| {
            let (bc, rc, h, r) = (
                Arc::clone(&base_calls),
                Arc::clone(&rec_calls),
                Arc::clone(&hold),
                Arc::clone(&release),
            );
            let mut worker = AdviceWorker::spawn_with(scope, move |is_base, bytes| {
                if !is_base {
                    let _ = rc.fetch_add(1, Ordering::AcqRel);
                    return Err(REC_ERR);
                }
                if bytes == b"hold" {
                    let _ = h.wait();
                    let _ = r.wait();
                    return Err(BASE_ERR);
                }
                let _ = bc.fetch_add(1, Ordering::AcqRel);
                Err(BASE_ERR)
            });
            let cache = worker.base_cache();
            worker.submit_base(0, b"bad-base".to_vec());
            let mut rec = worker
                .submit_recursive(b"bad-rec".to_vec())
                .expect("recursive job submitted");

            for _ in 0..2 {
                let mut attempt = NodeAttempt {
                    interval: 0..1,
                    ..NodeAttempt::default()
                };
                let err = pack_base_slice(
                    &[b"bad-base"],
                    &base_admission,
                    Some(&cache),
                    b"ctx",
                    &mut attempt,
                )
                .err()
                .expect("cached base worker error must surface");
                assert_eq!(
                    err.downcast_ref::<PackError>(),
                    Some(&PackError::Invalid(BASE_ERR))
                );
                let rec_err = resolve_advice(rec.resolve(), Some(&cache), || {
                    let _ = inline_calls.fetch_add(1, Ordering::AcqRel);
                    Err(INLINE_ERR)
                })
                .err()
                .expect("cached recursive worker error must surface");
                assert_eq!(
                    rec_err.downcast_ref::<PackError>(),
                    Some(&PackError::Invalid(REC_ERR))
                );
            }
            assert_eq!(base_calls.load(Ordering::Acquire), 1);
            assert_eq!(rec_calls.load(Ordering::Acquire), 1);
            assert_eq!(inline_calls.load(Ordering::Acquire), 0);

            // An unqueued child computes inline once.
            let inline_err = resolve_advice(cache.get(99), Some(&cache), || {
                let _ = inline_calls.fetch_add(1, Ordering::AcqRel);
                Err(INLINE_ERR)
            })
            .err()
            .expect("unqueued child must compute inline");
            assert_eq!(
                inline_err.downcast_ref::<PackError>(),
                Some(&PackError::Invalid(INLINE_ERR))
            );
            assert_eq!(inline_calls.load(Ordering::Acquire), 1);

            // A cancelled queued child returns a distinct non-PackError without running inline.
            worker.submit_base(1, b"hold".to_vec());
            let _ = hold.wait();
            worker.submit_base(2, b"dropped".to_vec());
            worker.cancel();
            let _ = release.wait();
            let cancel_err = resolve_advice(cache.get(2), Some(&cache), || {
                let _ = inline_calls.fetch_add(1, Ordering::AcqRel);
                Err(INLINE_ERR)
            })
            .err()
            .expect("cancelled queued child must fail without inline fallback");
            assert!(cancel_err.downcast_ref::<PackError>().is_none());
            assert!(cancel_err.to_string().contains("cancelled"));
            assert_eq!(base_calls.load(Ordering::Acquire), 1);
            assert_eq!(inline_calls.load(Ordering::Acquire), 1);
        });
        Ok(())
    }

    type DispatchRecord = (Range<usize>, ChildKind, Vec<Range<usize>>);

    struct LiveRequest {
        record: DispatchRecord,
        live: Arc<AtomicUsize>,
    }

    impl Drop for LiveRequest {
        fn drop(&mut self) {
            let _ = self.live.fetch_sub(1, Ordering::AcqRel);
        }
    }

    struct PackedImage {
        chunk_requests: Vec<Vec<u8>>,
        left_ports: Vec<Port>,
        frames: ValidChildFrame,
        live: Arc<AtomicUsize>,
        max_live: AtomicUsize,
        rendezvous: Barrier,
        dispatched: Mutex<Vec<DispatchRecord>>,
        reduced_cap_once: AtomicBool,
        overflow_base: Option<Range<usize>>,
        full_prepare_calls: AtomicUsize,
    }

    impl PackedImage {
        fn make_request(&self, record: DispatchRecord) -> LiveRequest {
            let now = self.live.fetch_add(1, Ordering::AcqRel) + 1;
            let _ = self.max_live.fetch_max(now, Ordering::AcqRel);
            LiveRequest {
                record,
                live: Arc::clone(&self.live),
            }
        }

        fn decode_advice(&self, advice: &[u8]) -> NodeResult<DispatchRecord> {
            let header = node_children(advice).map_err(|code| format!("bad advice ({code})"))?;
            let kind = header.kind();
            let mut items = List::read(advice, 0, MAX_GROUP_SIZE, NODE_ADVICE_BYTES)
                .map_err(|_| "invalid packed advice list")?;
            let mut children = Vec::with_capacity(header.get());
            for index in 0..header.get() {
                let (_, item) = items.item().map_err(|_| "truncated packed child")?;
                let mut reader = Reader::new(item);
                let tag = reader.word().map_err(|_| "missing child tag")?;
                let expected_tag = if kind == ChildKind::Base { 1 } else { 2 };
                if tag != expected_tag {
                    return Err("child tag disagrees with advice kind".into());
                }
                if kind == ChildKind::Base && index == 0 {
                    let _ = padded_blob(&mut reader).map_err(|_| "missing base descriptor")?;
                }
                let body = padded_blob(&mut reader).map_err(|_| "missing child body")?;
                let _ = padded_blob(&mut reader).map_err(|_| "missing verifier advice")?;
                if !reader.empty() {
                    return Err("trailing child bytes".into());
                }
                let range = match kind {
                    ChildKind::Base => {
                        let chunk = self
                            .chunk_requests
                            .iter()
                            .position(|request| request.as_slice() == body)
                            .ok_or("packed base body does not match any chunk request")?;
                        chunk..chunk + 1
                    }
                    ChildKind::Recursive => {
                        let receipt = Child::public_receipt(body)
                            .map_err(|_| "invalid recursive child frame")?;
                        receipt.start as usize..receipt.end as usize
                    }
                };
                children.push(range);
            }
            items.finish().map_err(|_| "trailing packed advice bytes")?;
            if children.windows(2).any(|pair| pair[0].end != pair[1].start) {
                return Err("non-contiguous packed children".into());
            }
            let start = children.first().ok_or("missing first child")?.start;
            let end = children.last().ok_or("missing last child")?.end;
            Ok((start..end, kind, children))
        }
    }

    struct PackedDagProver;

    impl NodeProver for PackedDagProver {
        type Image = PackedImage;
        type Request = LiveRequest;
        type Proof = Range<usize>;

        fn load(
            &mut self,
            _image: GuestImage,
            _kind: NodeKind,
            _descriptor: RegistrationDescriptor,
            _key: Option<&[u8]>,
        ) -> PipelineResult<NodeImage<Self::Image>> {
            Err("unused in pipeline test".into())
        }

        fn prepare(
            image: &Self::Image,
            _public: &[u8],
            advice: &[u8],
        ) -> NodeResult<Self::Request> {
            let record = image.decode_advice(advice)?;
            if image.overflow_base.as_ref() == Some(&record.0) && record.1 == ChildKind::Base {
                return Err(NodeRowsError::AboveCap {
                    rows: host_row_cap() + 1,
                    cap: host_row_cap(),
                }
                .into());
            }
            let _ = image.full_prepare_calls.fetch_add(1, Ordering::AcqRel);
            Ok(image.make_request(record))
        }

        fn prepare_ahead(
            _active: Option<&Self::Request>,
        ) -> Option<LeafPreparation<Self::Image, Self::Request>> {
            Some(|image, _public, advice| {
                let record = image.decode_advice(advice)?;
                if image.overflow_base.as_ref() == Some(&record.0) && record.1 == ChildKind::Base {
                    return Err(NodeRowsError::AboveCap {
                        rows: host_row_cap() + 1,
                        cap: host_row_cap(),
                    }
                    .into());
                }
                if record.0 == (3..4) {
                    let _ = image.rendezvous.wait();
                }
                if record.0 == (1..3) && image.reduced_cap_once.swap(false, Ordering::AcqRel) {
                    return Err(NodeRowsError::AboveCap {
                        rows: 101,
                        cap: 100,
                    }
                    .into());
                }
                Ok(image.make_request(record))
            })
        }

        fn dispatch(
            &mut self,
            image: &Self::Image,
            request: Self::Request,
        ) -> NodeResult<Self::Proof> {
            if request.record.0 == (1..3) {
                let _ = image.rendezvous.wait();
            }
            let interval = request.record.0.clone();
            image
                .dispatched
                .lock()
                .map_err(|_| "poisoned dispatch log")?
                .push(request.record.clone());
            Ok(interval)
        }

        fn verify(image: &Self::Image, interval: Self::Proof) -> NodeResult<NodeProof> {
            let left = image
                .left_ports
                .get(interval.start)
                .ok_or("missing left port")?
                .clone();
            let frame = image.frames.frame(interval.clone(), left)?;
            Ok(NodeProof {
                interval,
                frame,
                context: Vec::new(),
                expanded_rows: 1,
            })
        }
    }

    fn base_chunks(
        count: usize,
        base_row: &RegistrationDescriptor,
        admission: &Admission,
    ) -> PipelineResult<Vec<ChunkRequest>> {
        const LOG_T: u8 = 6;
        let mut words = vec![asm::addi(0, 0, 0); ((count - 1) << LOG_T) + 2];
        words.push(asm::jolt_success());
        let request = ProgramRequest {
            program: build_elf64(&words, &[], StrtabOrder::GnuLd),
            public_input: Vec::new(),
            advice: b"advised",
            chunk_cap: CHUNK_CAP,
            expected_output: Vec::new(),
            memory: MemoryConfig {
                max_input_size: 0,
                max_output_size: 32,
                max_trusted_advice_size: 0,
                max_untrusted_advice_size: 256,
                stack_size: 256,
                heap_size: 0x20000,
                program_size: Some(0),
            },
            configuration: base_row.fields().configuration,
            log_T: LOG_T,
            ram: RamPlan::Automatic,
            replay_cuts: None,
            native_scout: None,
        };
        let mut chunks = Vec::new();
        request.run_admitted(admission, StreamPurpose::Recursive, |event| {
            if let StreamEvent::Chunk(publication) = event {
                if publication.last {
                    let total = u32::try_from(publication.chunks.len())?;
                    for index in 0..publication.chunks.len() {
                        chunks.push(publication.encode_in_scope(index, total, base_row)?);
                    }
                }
            }
            Ok(())
        })?;
        assert_eq!(chunks.len(), count);
        Ok(chunks)
    }

    fn base_left_ports(chunks: &[ChunkRequest]) -> PipelineResult<Vec<Port>> {
        chunks
            .iter()
            .enumerate()
            .map(|(index, chunk)| {
                if index == 0 {
                    return Ok(Port::Genesis {
                        entry_pc: RAM_START_ADDRESS,
                    });
                }
                let parsed = chunk
                    .parse()
                    .map_err(|code| format!("chunk {index} parse failed ({code})"))?;
                let incoming = parsed.incoming.ok_or("missing incoming seam port")?;
                let prev = u32::try_from(index - 1)?;
                Ok(Port::Interior(Box::new(InteriorPort {
                    pc: incoming.exit_pc,
                    registers: incoming.registers,
                    predecessor: PredecessorPort {
                        index: prev,
                        role: if prev == 0 { Role::First } else { Role::Middle },
                        log_ram: incoming.log_ram,
                        request: incoming.request,
                        seal: incoming.seal,
                    },
                })))
            })
            .collect()
    }

    // keep: (a) pipelined DAG packs real children, overlaps prepare with dispatch, bounds live
    // prepared requests, and falls back to full prepare on reduced-cap overflow without splitting
    #[test]
    fn pipelined_dag_overlaps_bounds_memory_and_falls_back_on_reduced_cap() -> PipelineResult<()> {
        let base_row = rows::scoped_eth_block(RV64IM_ALL_XBIGINT)?;
        let base_admission = Admission::admit(
            DescriptorPolicy::with_continuations(CHUNK_CAP),
            &base_row.encode(),
        )?;
        let node_row = rows::node()?;
        let node_admission = Admission::admit(DescriptorPolicy::release(), &node_row.encode())?;
        let chunks = base_chunks(4, &base_row, &base_admission)?;
        let left_ports = base_left_ports(&chunks)?;
        let chunk_requests = chunks.iter().map(|chunk| chunk.request.clone()).collect();
        let frames = ValidChildFrame::new(&node_row, &node_admission)?;

        let plan = Plan::grouped(
            &[ChunkBudget {
                advice_bytes: 1_000,
                estimated_rows: 10,
            }; 4],
            GroupBudget {
                advice_cap: 100_000,
                row_cap: 30,
                fixed_advice: 0,
                per_child_advice: 0,
                fixed_rows: 0,
            },
        )?;
        assert_eq!(plan.leaf_count(), 2);

        let image = PackedImage {
            chunk_requests,
            left_ports,
            frames,
            live: Arc::new(AtomicUsize::new(0)),
            max_live: AtomicUsize::new(0),
            rendezvous: Barrier::new(2),
            dispatched: Mutex::new(Vec::new()),
            reduced_cap_once: AtomicBool::new(true),
            overflow_base: Some(0..3),
            full_prepare_calls: AtomicUsize::new(0),
        };
        let mut driver = Driver {
            prover: PackedDagProver,
            observe: |_: ProofEvent<'_>| Ok(()),
            chunks,
        };
        let mut nodes = Nodes {
            driver: &mut driver,
            image: &image,
            context: b"ctx",
            base_admission: &base_admission,
            node_admission: &node_admission,
            advice_worker: None,
            chunk_shapes: &[],
        };
        let root = nodes.run_dag(TreeDag::from_plan(plan), None)?;
        assert_eq!(root.proof.interval, 0..4);
        let receipt = Child::public_receipt(&root.proof.frame)
            .map_err(|code| format!("root receipt failed ({code})"))?;
        assert_eq!((receipt.start, receipt.end), (0, 4));
        assert_eq!(image.live.load(Ordering::Acquire), 0);
        assert!(image.max_live.load(Ordering::Acquire) <= 2);
        // [0, 1], [1, 3] (reduced-cap fallback), [0, 4] used full prepare; [3, 4] and [0, 3]
        // ran via prepare_ahead without splitting [1, 3].
        assert_eq!(image.full_prepare_calls.load(Ordering::Acquire), 3);
        let dispatched = image
            .dispatched
            .lock()
            .map_err(|_| "poisoned dispatch log")?;
        assert_eq!(
            *dispatched,
            [
                (0..1, ChildKind::Base, std::iter::once(0..1).collect()),
                (1..3, ChildKind::Base, vec![1..2, 2..3]),
                (3..4, ChildKind::Base, std::iter::once(3..4).collect()),
                (0..3, ChildKind::Recursive, vec![0..1, 1..3]),
                (0..4, ChildKind::Recursive, vec![0..3, 3..4]),
            ]
        );
        Ok(())
    }

    // keep: (d) cached advice framing matches encode_checked byte-for-byte for base and recursive children
    #[test]
    fn cached_advice_framing_matches_encode_checked_byte_for_byte() -> PipelineResult<()> {
        let base_row = rows::scoped_eth_block(RV64IM_ALL_XBIGINT)?;
        let base_admission = Admission::admit(
            DescriptorPolicy::with_continuations(CHUNK_CAP),
            &base_row.encode(),
        )?;
        let node_row = rows::node()?;
        let node_admission = Admission::admit(DescriptorPolicy::release(), &node_row.encode())?;
        let scopes = NodeScopes::new(&base_admission, &node_row)
            .map_err(|code| format!("NodeScopes::new failed ({code})"))?;
        let chunks = base_chunks(4, &base_row, &base_admission)?;
        let base_entries: Vec<_> = chunks
            .iter()
            .map(|chunk| {
                compute_base_child_advice(&chunk.request, &base_admission)
                    .map(Arc::new)
                    .map_err(|code| format!("base advice failed ({code})"))
            })
            .collect::<Result<_, _>>()?;
        let base_bodies: Vec<&[u8]> = chunks.iter().map(|c| c.request.as_slice()).collect();
        let mut cached_attempt = NodeAttempt {
            interval: 0..4,
            ..NodeAttempt::default()
        };
        let cached_input = frame_cached_advice(
            ChildKind::Base,
            &base_bodies,
            &base_entries,
            b"ctx",
            &mut cached_attempt,
        )
        .map_err(|error| -> Box<dyn Error> { error })?;
        let base_children: Vec<_> = base_bodies.iter().copied().map(AdviceChild::Base).collect();
        let mut direct_child_keys = [None; MAX_GROUP_SIZE];
        let mut direct_plan_keys = [None; MAX_GROUP_SIZE];
        let mut idx = 0_usize;
        let direct_bytes = encode_checked(
            &base_children,
            true,
            NodeRoute::Admitted(&scopes),
            |header, row| {
                let observed = observe_child(header, row, base_bodies[idx].len(), 0);
                direct_child_keys[idx] = Some(observed.native_key);
                direct_plan_keys[idx] = Some(observed.plan_key);
                idx += 1;
            },
        )?;
        assert_eq!(cached_input.advice, direct_bytes);
        assert_eq!(cached_attempt.child_keys, direct_child_keys);
        assert_eq!(cached_attempt.plan_keys, direct_plan_keys);
        assert!(cached_attempt.distinct_plan_keys.is_some());
        assert!(cached_attempt.estimated_rows.is_some());

        let frames = ValidChildFrame::new(&node_row, &node_admission)?;
        let frame_0 = frames
            .frame(
                0..2,
                Port::Genesis {
                    entry_pc: RAM_START_ADDRESS,
                },
            )
            .map_err(|error| -> Box<dyn Error> { error })?;
        let rec_entry = Arc::new(
            compute_recursive_child_advice(&frame_0, &node_admission)
                .map_err(|code| format!("rec advice failed ({code})"))?,
        );
        let mut rec_cached_attempt = NodeAttempt {
            interval: 0..4,
            ..NodeAttempt::default()
        };
        let rec_cached = frame_cached_advice(
            ChildKind::Recursive,
            &[frame_0.as_slice(), frame_0.as_slice()],
            &[Arc::clone(&rec_entry), Arc::clone(&rec_entry)],
            b"ctx",
            &mut rec_cached_attempt,
        )
        .map_err(|error| -> Box<dyn Error> { error })?;
        let rec_direct = encode_checked(
            &[
                AdviceChild::Recursive(frame_0.as_slice()),
                AdviceChild::Recursive(frame_0.as_slice()),
            ],
            false,
            NodeRoute::Admitted(&scopes),
            |_, _| {},
        )?;
        assert_eq!(rec_cached.advice, rec_direct);

        // Verify early base-leaf adoption reuses prepared work and cancellation releases cleanly.
        let left_ports = base_left_ports(&chunks)?;
        let chunk_requests: Vec<Vec<u8>> = chunks.iter().map(|c| c.request.clone()).collect();
        let image = PackedImage {
            chunk_requests: chunk_requests.clone(),
            left_ports,
            frames,
            live: Arc::new(AtomicUsize::new(0)),
            max_live: AtomicUsize::new(0),
            rendezvous: Barrier::new(1),
            dispatched: Mutex::new(Vec::new()),
            reduced_cap_once: AtomicBool::new(false),
            overflow_base: None,
            full_prepare_calls: AtomicUsize::new(0),
        };
        let plan = Plan::grouped(
            &[ChunkBudget {
                advice_bytes: 1_000,
                estimated_rows: 10,
            }; 4],
            GroupBudget {
                advice_cap: 100_000,
                row_cap: 20,
                fixed_advice: 0,
                per_child_advice: 0,
                fixed_rows: 0,
            },
        )?;
        let mut observed_events = 0_usize;
        let mut saw_attempt_counters = false;
        thread::scope(|scope| -> PipelineResult<()> {
            let worker = AdviceWorker::spawn(scope, &base_admission, &node_admission);
            for (index, bytes) in chunk_requests.iter().enumerate() {
                worker.submit_base(index, bytes.clone());
            }
            let early_ctx = || EarlyContext {
                image: &image,
                base_admission: &base_admission,
                base_advice: worker.base_cache(),
                parent_span: Span::none(),
            };
            let cancelled = spawn_early_leaves::<PackedDagProver>(
                scope,
                0..2,
                &chunks,
                &[],
                b"ctx",
                early_ctx(),
            )
            .ok_or("expected cancelled early leaf")?;
            cancelled.cancel();
            drop(cancelled);
            assert_eq!(image.live.load(Ordering::Acquire), 0);

            let early = spawn_early_leaves::<PackedDagProver>(
                scope,
                0..2,
                &chunks,
                &[],
                b"ctx",
                early_ctx(),
            );
            let mut driver = Driver {
                prover: PackedDagProver,
                observe: |event: ProofEvent<'_>| {
                    observed_events += 1;
                    if let ProofEvent::NodeAttempt(attempt) = event {
                        assert!(attempt.distinct_plan_keys.is_some());
                        assert!(attempt.estimated_vs_actual_rows().is_some());
                        saw_attempt_counters = true;
                    }
                    Ok(())
                },
                chunks,
            };
            let mut nodes = Nodes {
                driver: &mut driver,
                image: &image,
                context: b"ctx",
                base_admission: &base_admission,
                node_admission: &node_admission,
                advice_worker: Some(&worker),
                chunk_shapes: &[],
            };
            let root = nodes.run_dag(TreeDag::from_plan(plan), early)?;
            assert_eq!(root.proof.interval, 0..4);
            Ok(())
        })?;
        // [0, 2] adopted from early and [2, 4] prepared ahead; only root [0, 4] used full prepare.
        assert!(saw_attempt_counters);
        assert_eq!(image.full_prepare_calls.load(Ordering::Acquire), 1);
        assert_eq!(image.live.load(Ordering::Acquire), 0);
        assert_eq!(observed_events, 6);
        Ok(())
    }

    // keep: (a) five-chunk plan preserves main's node callback order with and without a budget split,
    // adopting speculative left-half work on overflow and dropping it on misprediction
    #[test]
    fn five_chunk_plan_preserves_callback_order_with_and_without_split() -> PipelineResult<()> {
        let base_row = rows::scoped_eth_block(RV64IM_ALL_XBIGINT)?;
        let base_admission = Admission::admit(
            DescriptorPolicy::with_continuations(CHUNK_CAP),
            &base_row.encode(),
        )?;
        let node_row = rows::node()?;
        let node_admission = Admission::admit(DescriptorPolicy::release(), &node_row.encode())?;
        let mut chunks = base_chunks(5, &base_row, &base_admission)?;
        let left_ports = base_left_ports(&chunks)?;
        let chunk_requests: Vec<Vec<u8>> = chunks.iter().map(|c| c.request.clone()).collect();
        let heavy = ChildRowShape {
            log_T: 26,
            proof_bytes: 580_000,
            certificate_bytes: 275_000,
            keccak_capacity_sum: 24_576,
            m_capacity_sum: 500_000,
            bigint_flavours: 6,
            bigint_capacity_sum: 200_000,
            straddle_classes: 20,
        };
        let shapes = [heavy; 5];
        assert!(estimate_node_rows(&shapes[0..2]) <= host_row_cap());
        assert!(estimate_node_rows(&shapes[2..5]) > host_row_cap());

        let plan_five = || {
            let budgets = [688_017, 862_617, 872_329, 873_393, 814_593]
                .into_iter()
                .map(super::super::estimate_chunk)
                .collect();
            super::super::plan_leaves(budgets, super::super::base_group_budget())
        };

        for (overflow, expected_nodes, expected_full) in [
            (Some(2..5), vec![(0, 2), (2, 3), (3, 5), (2, 5), (0, 5)], 2),
            (None, vec![(0, 2), (2, 5), (0, 5)], 1),
        ] {
            let image = PackedImage {
                chunk_requests: chunk_requests.clone(),
                left_ports: left_ports.clone(),
                frames: ValidChildFrame::new(&node_row, &node_admission)?,
                live: Arc::new(AtomicUsize::new(0)),
                max_live: AtomicUsize::new(0),
                rendezvous: Barrier::new(1),
                dispatched: Mutex::new(Vec::new()),
                reduced_cap_once: AtomicBool::new(false),
                overflow_base: overflow,
                full_prepare_calls: AtomicUsize::new(0),
            };
            let mut node_callbacks = Vec::new();
            let mut failed_overflows = Vec::new();
            chunks = thread::scope(|scope| -> PipelineResult<Vec<ChunkRequest>> {
                let worker = AdviceWorker::spawn(scope, &base_admission, &node_admission);
                for (index, bytes) in chunk_requests.iter().enumerate() {
                    worker.submit_base(index, bytes.clone());
                }
                let early = spawn_early_leaves::<PackedDagProver>(
                    scope,
                    0..2,
                    &chunks,
                    &shapes,
                    b"ctx",
                    EarlyContext {
                        image: &image,
                        base_admission: &base_admission,
                        base_advice: worker.base_cache(),
                        parent_span: Span::none(),
                    },
                );
                assert!(early.as_ref().is_some_and(|e| e.spec.is_none()));
                let mut driver = Driver {
                    prover: PackedDagProver,
                    observe: |event: ProofEvent<'_>| {
                        match event {
                            ProofEvent::Node { interval, .. } => node_callbacks.push(interval),
                            ProofEvent::NodeAttempt(attempt) if attempt.overflow => {
                                assert!(attempt.estimated_vs_actual_rows().is_none());
                                failed_overflows
                                    .push((attempt.interval.start, attempt.interval.end));
                            }
                            _ => {}
                        }
                        Ok(())
                    },
                    chunks,
                };
                let mut nodes = Nodes {
                    driver: &mut driver,
                    image: &image,
                    context: b"ctx",
                    base_admission: &base_admission,
                    node_admission: &node_admission,
                    advice_worker: Some(&worker),
                    chunk_shapes: &shapes,
                };
                let root = nodes.run_dag(TreeDag::from_plan(plan_five()?), early)?;
                assert_eq!(root.proof.interval, 0..5);
                Ok(driver.chunks)
            })?;
            assert_eq!(node_callbacks, expected_nodes);
            assert_eq!(
                image.full_prepare_calls.load(Ordering::Acquire),
                expected_full
            );
            assert_eq!(image.live.load(Ordering::Acquire), 0);
            if expected_nodes.len() == 5 {
                assert_eq!(failed_overflows, [(2, 5)]);
            } else {
                assert_eq!(failed_overflows, []);
            }
        }
        Ok(())
    }
}
