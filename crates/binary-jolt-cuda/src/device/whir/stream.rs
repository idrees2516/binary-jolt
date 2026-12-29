//! The copies and launches of one proof's arena, addressed by byte offset.

use std::iter;
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use binary_jolt_pcs::query::QueryReadback;
use jolt_field::F128;

use super::{backend, ArenaLaunch, Failure};
use crate::device::context::WhirReadback;
#[cfg(not(feature = "cuda"))]
use crate::device::ffi::ERROR_NO_DEVICE;
use crate::device::ffi::{
    cuda_event_create_with_flags, cuda_event_destroy, cuda_event_record, cuda_free_host,
    cuda_host_alloc, cuda_memcpy_async, cuda_set_device, cuda_stream_create_with_flags,
    cuda_stream_destroy, cuda_stream_synchronize, cuda_stream_wait_event, Handle, Status,
    EVENT_DISABLE_TIMING, HOST_ALLOC_DEFAULT, MEMCPY_DEVICE_TO_HOST, MEMCPY_HOST_TO_DEVICE,
    STREAM_NON_BLOCKING, SUCCESS,
};
use crate::device::plan::WhirReadbackOracle;
use crate::device::table::bytes_of;
use crate::device::telemetry;
use crate::device::{DeviceTable, GpuError, OpError, ProofContext};

#[derive(Default)]
pub(super) struct QueryQueue {
    pinned: Vec<WhirReadback>,
}

/// Copies and launches on one proof's arena, addressed by byte offset:
/// either the proof context's compute stream or an isolated worker stream.
#[derive(Clone)]
pub(super) enum Stream {
    Arena(ProofContext),
    Worker(Arc<WorkerStream>),
}

impl Stream {
    pub(super) fn context(&self) -> &ProofContext {
        match self {
            Self::Arena(ctx) => ctx,
            Self::Worker(worker) => &worker.ctx,
        }
    }

    pub(super) fn upload(&self, offset: u64, words: &[u64]) -> Result<(), GpuError> {
        match self {
            Self::Arena(ctx) => ctx.whir_upload(offset, words),
            Self::Worker(worker) => worker.upload(offset, words),
        }
    }

    pub(super) fn download(&self, offset: u64, words: &mut [u64]) -> Result<(), GpuError> {
        self.download_many(&mut [(offset, words)])
    }

    pub(super) fn download_many(&self, reads: &mut [(u64, &mut [u64])]) -> Result<(), GpuError> {
        match self {
            Self::Arena(ctx) => ctx.whir_download(reads),
            Self::Worker(worker) => worker.download_many(reads),
        }
    }

    pub(super) fn defer_download(
        &self,
        queue: &mut QueryQueue,
        oracle: WhirReadbackOracle,
        reads: [(u64, usize); 2],
    ) -> Result<Option<usize>, GpuError> {
        match self {
            Self::Arena(ctx) => {
                let reply = ctx.defer_whir_download(oracle, reads)?;
                telemetry::whir_query_d2h((reads[0].1 + reads[1].1) as u64 * 8);
                let index = queue.pinned.len();
                queue.pinned.push(reply);
                Ok(Some(index))
            }
            Self::Worker(_) => Ok(None),
        }
    }

    pub(super) fn collect_downloads(&self, reads: &QueryQueue) -> Result<Vec<Vec<u64>>, GpuError> {
        match self {
            Self::Arena(ctx) => ctx.collect_whir_downloads(&reads.pinned),
            Self::Worker(_) => {
                if reads.pinned.is_empty() {
                    Ok(Vec::new())
                } else {
                    Err(OpError::ForeignTable.into())
                }
            }
        }
    }

    pub(super) fn sync_compute(&self) -> Result<(), GpuError> {
        match self {
            Self::Arena(ctx) => ctx.sync_whir_compute(),
            Self::Worker(worker) => worker.sync_compute(),
        }
    }

    /// Event-orders `device.compute` after prior work on this stream before
    /// submitting a batched schedule onto `ProofContext`'s compute stream.
    pub(super) fn fence_into_compute(&self) -> Result<(), GpuError> {
        match self {
            Self::Arena(_) => Ok(()),
            Self::Worker(worker) => worker.fence_into_compute(),
        }
    }

    #[cfg(feature = "cuda")]
    pub(super) fn launch_all(&self, launches: &[ArenaLaunch]) -> Result<(), GpuError> {
        match self {
            Self::Arena(ctx) => {
                let base = ctx.device().arena.addr() as u64;
                submit_batch(base, launches, |call, enqueue| {
                    ctx.launch(call, iter::empty::<&DeviceTable<F128>>(), enqueue)
                })
            }
            Self::Worker(worker) => worker.launch_all(launches),
        }
    }

    /// The featureless build has no kernels, as the runtime reports without a GPU.
    #[cfg(not(feature = "cuda"))]
    pub(super) fn launch_all(&self, launches: &[ArenaLaunch]) -> Result<(), GpuError> {
        let Some(first) = launches.first() else {
            return Ok(());
        };
        match self {
            Self::Arena(_) => Err(GpuError::from_status(first.name(), ERROR_NO_DEVICE)),
            Self::Worker(worker) => {
                worker.check_active()?;
                worker.check(first.name(), ERROR_NO_DEVICE)
            }
        }
    }
}

pub(super) struct QueryReads(pub(super) [(u64, usize); 2]);

impl QueryReads {
    pub(super) fn download(&self, stream: &Stream) -> Result<QueryReadback, Failure> {
        let [(leaf_at, leaves), (digest_at, digests)] = self.0;
        let mut words = vec![0; leaves + digests];
        let (leaves, digests) = words.split_at_mut(leaves);
        stream
            .download_many(&mut [(leaf_at, leaves), (digest_at, digests)])
            .map_err(backend)?;
        telemetry::whir_query_d2h(size_of_val(words.as_slice()) as u64);
        Ok(QueryReadback::new(words))
    }
}

#[cfg(feature = "cuda")]
fn submit_batch(
    base: u64,
    launches: &[ArenaLaunch],
    submit: impl FnOnce(&'static str, &mut dyn FnMut(Handle) -> Status) -> Result<(), GpuError>,
) -> Result<(), GpuError> {
    use super::kernels::{coefficient_pair, enqueue, enqueue_prefix, BRIDGE_COEFFICIENTS};

    match launches {
        [] => Ok(()),
        [launch] => submit(launch.name(), &mut |stream| enqueue(base, launch, stream)),
        [weight @ ArenaLaunch::BridgeWeight { .. }, last] if coefficient_pair(weight, last) => {
            submit(BRIDGE_COEFFICIENTS, &mut |stream| {
                enqueue_prefix(base, &launches[..1], last, stream)
            })
        }
        [setup @ .., last] => submit("WHIR batch", &mut |stream| {
            enqueue_prefix(base, setup, last, stream)
        }),
    }
}

pub(super) fn run(stream: &Stream, launches: &[ArenaLaunch]) -> Result<(), Failure> {
    stream.launch_all(launches).map_err(backend)
}

const WORKER_PINNED_BYTES: usize = 256 << 10;

struct WorkerResources {
    stream: Handle,
    handoff: Handle,
    pinned: Handle,
    pinned_bytes: usize,
    unfenced: bool,
}

// SAFETY: CUDA owns the stream, event, and pinned host buffer handles; all
// operations select the owning device ordinal and serialize under `Mutex`.
unsafe impl Send for WorkerResources {}

/// Isolated certificate-worker WHIR stream with its own non-blocking CUDA
/// stream, handoff event (fencing after `device.compute`), and private pinned
/// host buffer so async certificate work never shares `ProofContext`'s compute
/// stream or WHIR transfer slab.
pub(super) struct WorkerStream {
    ctx: ProofContext,
    ordinal: i32,
    resources: Mutex<WorkerResources>,
    cancelled: Arc<AtomicBool>,
}

impl WorkerStream {
    pub(super) fn new(ctx: ProofContext, cancelled: Arc<AtomicBool>) -> Result<Self, GpuError> {
        ctx.device().check_healthy()?;
        let ordinal = ctx.device().ordinal;
        let mut resources = WorkerResources {
            stream: ptr::null_mut(),
            handoff: ptr::null_mut(),
            pinned: ptr::null_mut(),
            pinned_bytes: 0,
            unfenced: false,
        };
        let setup = |call: &'static str, status: Status| -> Result<(), GpuError> {
            if status == SUCCESS {
                Ok(())
            } else {
                Err(GpuError::from_status(call, status))
            }
        };
        let init = (|| -> Result<(), GpuError> {
            // SAFETY: out parameters are writable and bound to `ordinal`; partial
            // initialization is cleaned up on error via `release_resources`.
            unsafe {
                setup("cudaSetDevice", cuda_set_device(ordinal))?;
                setup(
                    "cudaStreamCreateWithFlags",
                    cuda_stream_create_with_flags(&raw mut resources.stream, STREAM_NON_BLOCKING),
                )?;
                setup(
                    "cudaEventCreateWithFlags",
                    cuda_event_create_with_flags(&raw mut resources.handoff, EVENT_DISABLE_TIMING),
                )?;
                setup(
                    "cudaHostAlloc",
                    cuda_host_alloc(
                        &raw mut resources.pinned,
                        WORKER_PINNED_BYTES,
                        HOST_ALLOC_DEFAULT,
                    ),
                )?;
                resources.pinned_bytes = WORKER_PINNED_BYTES;
                if !resources.pinned.is_null() {
                    ptr::write_bytes(resources.pinned.cast::<u8>(), 0, WORKER_PINNED_BYTES);
                }
            }
            Ok(())
        })();
        if let Err(error) = init {
            ctx.record_worker_fault(&error);
            Self::release_resources(&ctx, ordinal, &mut resources);
            return Err(error);
        }
        Ok(Self {
            ctx,
            ordinal,
            resources: Mutex::new(resources),
            cancelled,
        })
    }

    pub(super) fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
    }

    /// Marks the worker stream cancelled, drains any already-submitted work on
    /// the private stream, and scrubs its private pinned staging buffer so no
    /// cancelled copy bytes remain readable.
    pub(super) fn cancel(&self) {
        self.cancelled.store(true, Ordering::Release);
        let mut guard = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let mut fenced = !guard.unfenced;
        if !guard.stream.is_null() {
            if self.select_device().is_err() {
                fenced = false;
                guard.unfenced = true;
            }
            if self.sync_stream(guard.stream).is_err() {
                fenced = false;
                guard.unfenced = true;
            }
        }
        if fenced && !guard.pinned.is_null() && guard.pinned_bytes != 0 {
            // SAFETY: stream has drained and mutex excludes concurrent DMA into `guard.pinned`.
            unsafe { ptr::write_bytes(guard.pinned.cast::<u8>(), 0, guard.pinned_bytes) };
        }
    }

    /// Synchronizes all outstanding kernels and DMAs on this private worker
    /// stream regardless of cancellation state, before any arena slot leases
    /// are released.
    pub(super) fn drain(&self) {
        let mut guard = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if !guard.stream.is_null() {
            if self.select_device().is_err() {
                guard.unfenced = true;
            }
            if self.sync_stream(guard.stream).is_err() {
                guard.unfenced = true;
            }
        }
    }

    /// Event-orders this private worker stream after prior `device.compute`
    /// operations touching `tables` without synchronizing the main stream.
    pub(super) fn fence_from_compute<'a>(
        &self,
        tables: impl Iterator<Item = &'a DeviceTable<F128>> + Clone,
    ) -> Result<(), GpuError> {
        self.check_active()?;
        let guard = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let handoff = guard.handoff;
        let worker_stream = guard.stream;
        self.ctx
            .launch("continuation.worker.handoff", tables, |compute| {
                // SAFETY: `handoff` and `compute` belong to `self.ordinal`.
                unsafe { cuda_event_record(handoff, compute) }
            })?;
        self.select_device()?;
        // SAFETY: `worker_stream` and `handoff` belong to `self.ordinal`.
        let status = unsafe { cuda_stream_wait_event(worker_stream, handoff, 0) };
        self.check("cudaStreamWaitEvent", status)
    }

    fn select_device(&self) -> Result<(), GpuError> {
        // SAFETY: selects this context's validated CUDA device ordinal on the calling thread.
        let status = unsafe { cuda_set_device(self.ordinal) };
        self.check("cudaSetDevice", status)
    }

    fn sync_stream(&self, stream: Handle) -> Result<(), GpuError> {
        // SAFETY: `stream` is this worker's private non-blocking stream while locked.
        let status = unsafe { cuda_stream_synchronize(stream) };
        self.check("cudaStreamSynchronize", status)
    }

    fn check_active(&self) -> Result<(), GpuError> {
        if self.is_cancelled() {
            return Err(OpError::ForeignTable.into());
        }
        self.ctx.device().check_healthy()
    }

    fn check(&self, call: &'static str, status: Status) -> Result<(), GpuError> {
        if status == SUCCESS {
            Ok(())
        } else {
            let error = GpuError::from_status(call, status);
            self.ctx.record_worker_fault(&error);
            Err(error)
        }
    }

    fn release_resources(ctx: &ProofContext, ordinal: i32, resources: &mut WorkerResources) {
        let mut first_error: Option<GpuError> = None;
        let mut record = |error: GpuError| {
            let _ = first_error.get_or_insert(error);
        };
        let mut fenced = !resources.unfenced;
        let has_handles = !resources.stream.is_null()
            || !resources.handoff.is_null()
            || !resources.pinned.is_null();
        if has_handles {
            // SAFETY: non-null handles were created by this `WorkerStream` on `ordinal`.
            unsafe {
                let selected = cuda_set_device(ordinal);
                if selected != SUCCESS {
                    fenced = false;
                    record(GpuError::from_status("cudaSetDevice", selected));
                }
                if !resources.stream.is_null() {
                    let synced = cuda_stream_synchronize(resources.stream);
                    if synced != SUCCESS {
                        fenced = false;
                        record(GpuError::from_status("cudaStreamSynchronize", synced));
                    }
                }
                if !resources.pinned.is_null() {
                    if fenced {
                        let freed = cuda_free_host(resources.pinned);
                        resources.pinned = ptr::null_mut();
                        resources.pinned_bytes = 0;
                        if freed != SUCCESS {
                            resources.unfenced = true;
                            record(GpuError::from_status("cudaFreeHost", freed));
                        }
                    } else {
                        // Do not free pinned host storage while stream DMA is unfenced.
                        resources.unfenced = true;
                        resources.pinned = ptr::null_mut();
                        resources.pinned_bytes = 0;
                    }
                }
                if !resources.handoff.is_null() {
                    let destroyed = cuda_event_destroy(resources.handoff);
                    resources.handoff = ptr::null_mut();
                    if destroyed != SUCCESS {
                        record(GpuError::from_status("cudaEventDestroy", destroyed));
                    }
                }
                if !resources.stream.is_null() {
                    let destroyed = cuda_stream_destroy(resources.stream);
                    resources.stream = ptr::null_mut();
                    if destroyed != SUCCESS {
                        record(GpuError::from_status("cudaStreamDestroy", destroyed));
                    }
                }
            }
        }
        if let Some(error) = first_error {
            ctx.record_worker_fault(&error);
        } else if !fenced {
            let error = GpuError::Busy {
                ordinal: ordinal as usize,
            };
            ctx.record_worker_fault(&error);
        }
    }
}

impl Drop for WorkerStream {
    fn drop(&mut self) {
        let resources = self
            .resources
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner);
        Self::release_resources(&self.ctx, self.ordinal, resources);
    }
}

impl WorkerStream {
    fn upload(&self, offset: u64, words: &[u64]) -> Result<(), GpuError> {
        self.check_active()?;
        let total = size_of_val(words);
        let _ = self.ctx.arena_address(offset, total)?;
        if total == 0 {
            return Ok(());
        }
        let mut guard = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        self.select_device()?;
        let src = bytes_of(words);
        let chunk = guard.pinned_bytes.max(1);
        let mut at = 0;
        while at < total {
            self.check_active()?;
            let len = chunk.min(total - at);
            let dest = self.ctx.arena_address(offset + at as u64, len)?;
            if !guard.pinned.is_null() {
                // SAFETY: `guard.pinned` holds `pinned_bytes >= len` bytes; mutex excludes reuse.
                unsafe {
                    ptr::copy_nonoverlapping(src.as_ptr().add(at), guard.pinned.cast::<u8>(), len);
                }
            }
            // SAFETY: `dest` was checked against the arena and `guard.pinned` holds `len` bytes.
            let status = unsafe {
                cuda_memcpy_async(dest, guard.pinned, len, MEMCPY_HOST_TO_DEVICE, guard.stream)
            };
            self.check("cudaMemcpyAsync", status)?;
            if let Err(error) = self.sync_stream(guard.stream) {
                guard.unfenced = true;
                return Err(error);
            }
            at += len;
        }
        Ok(())
    }

    fn download_many(&self, reads: &mut [(u64, &mut [u64])]) -> Result<(), GpuError> {
        self.check_active()?;
        for (offset, words) in reads.iter() {
            let _ = self.ctx.arena_address(*offset, size_of_val(*words))?;
        }
        let mut guard = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        self.select_device()?;
        let chunk = guard.pinned_bytes.max(1);
        for (offset, words) in reads.iter_mut().filter(|(_, words)| !words.is_empty()) {
            let total = size_of_val(*words);
            let mut at = 0;
            while at < total {
                self.check_active()?;
                let len = chunk.min(total - at);
                let source = self.ctx.arena_address(*offset + at as u64, len)?;
                // SAFETY: `source` was checked against the arena; `guard.pinned` holds `len` bytes.
                let status = unsafe {
                    cuda_memcpy_async(
                        guard.pinned,
                        source,
                        len,
                        MEMCPY_DEVICE_TO_HOST,
                        guard.stream,
                    )
                };
                self.check("cudaMemcpyAsync", status)?;
                if let Err(error) = self.sync_stream(guard.stream) {
                    guard.unfenced = true;
                    return Err(error);
                }
                if self.is_cancelled() {
                    if !guard.pinned.is_null() && guard.pinned_bytes != 0 {
                        // SAFETY: stream has synchronized and mutex owns `guard.pinned`.
                        unsafe {
                            ptr::write_bytes(guard.pinned.cast::<u8>(), 0, guard.pinned_bytes);
                        }
                    }
                    return Err(OpError::ForeignTable.into());
                }
                if !guard.pinned.is_null() {
                    // SAFETY: stream completed D2H into `guard.pinned`, and `words` covers `at..at + len`.
                    unsafe {
                        ptr::copy_nonoverlapping(
                            guard.pinned.cast::<u8>(),
                            words.as_mut_ptr().cast::<u8>().add(at),
                            len,
                        );
                    }
                }
                at += len;
            }
        }
        Ok(())
    }

    fn sync_compute(&self) -> Result<(), GpuError> {
        self.check_active()?;
        let mut guard = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        self.select_device()?;
        if let Err(error) = self.sync_stream(guard.stream) {
            guard.unfenced = true;
            return Err(error);
        }
        Ok(())
    }

    fn fence_into_compute(&self) -> Result<(), GpuError> {
        self.check_active()?;
        let guard = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let handoff = guard.handoff;
        let worker_stream = guard.stream;
        self.select_device()?;
        // SAFETY: `handoff` and `worker_stream` belong to `self.ordinal`.
        self.check("cudaEventRecord", unsafe {
            cuda_event_record(handoff, worker_stream)
        })?;
        self.ctx.launch(
            "continuation.worker.to_compute",
            iter::empty::<&DeviceTable<F128>>(),
            |compute| {
                // SAFETY: `compute` and `handoff` belong to `self.ordinal`.
                unsafe { cuda_stream_wait_event(compute, handoff, 0) }
            },
        )
    }

    #[cfg(feature = "cuda")]
    fn launch_all(&self, launches: &[ArenaLaunch]) -> Result<(), GpuError> {
        self.check_active()?;
        let base = self.ctx.device().arena.addr() as u64;
        let guard = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        self.select_device()?;
        submit_batch(base, launches, |call, enqueue| {
            self.check(call, enqueue(guard.stream))
        })
    }
}
