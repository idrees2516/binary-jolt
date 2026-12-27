//! Device-wide arena, streams and transfer resources.

pub(crate) mod advice;
mod budget;
mod context;
pub(crate) mod encoding;
mod error;
mod expand;
mod ffi;
pub(crate) mod image;
pub(crate) mod keccak;
pub(crate) mod launch;
pub mod ops;
mod plan;
pub mod replay;
pub mod schedule;
mod table;
pub mod telemetry;
#[cfg(all(test, not(feature = "cuda")))]
pub(crate) use ffi::emulation;
#[cfg(not(feature = "cuda"))]
pub(crate) use ffi::unlinked as resident_unlinked;
#[cfg(feature = "cuda")]
pub(crate) use telemetry::called as count_launch;
#[cfg(feature = "cuda")]
pub(crate) use telemetry::called as resident_launch_called;
mod upload;
pub mod whir;

#[cfg(test)]
pub(crate) use budget::mixed;
#[cfg(test)]
pub(crate) use budget::placed_reduce_program;
pub use budget::{
    advice_identity_bytes, advice_slot_bytes, check_rule49_fit, fits, fits_rule49,
    role_external_ingress_bound, scheduled_identity_bytes, snapshot_identity_bytes,
    snapshot_slot_bytes, ContinuationPlanError, ExpandRefusal, Refusal, Rule49Bounds, Rule49Fit,
    Rv64iPlanError, Shape, StreamFitReceipt, StrictReleaseCapacities, ADVICE_SLOT_BYTES,
    ARENA_RESERVE_BYTES, DEVICE_BYTES, FORECAST_PROXY_BYTES, MAX_CHECKPOINTS_PER_CUT,
    MAX_SOURCE_COPY_NODES, RAM25_SNAPSHOT_SLOT_BYTES, SOURCE_EXTENSION_BYTES,
    WARM_CONTROL_CAP_BYTES, WORKER_AUTH_BYTES, X_WARM_CONTROL_SHARE_BYTES,
};
pub(crate) use budget::{family_prefix_shares, fits_regenerating, BITZ_FRONT};
pub(crate) use budget::{
    MEMORY_BYTECODE, MEMORY_READ, MEMORY_VALUE, OUTER, ROUTER_CYCLES, ROUTER_SLOTS,
};
#[cfg(all(test, feature = "cuda"))]
pub(crate) use budget::{OPEN, REDUCE_CYCLES};
pub use context::ProofContext;
pub(crate) use context::RegionLease;
pub use error::{CudaFault, GpuError, OpError};
#[cfg(all(test, feature = "cuda"))]
pub(crate) use expand::CpuWords;
pub(crate) use expand::{
    expand, ConstantSuffix, EarlyPrebuildSlot, ExpandSource, HostScratch, ProgramStatics,
    RamDigest, ReadPortScratch, StreamInputs,
};
pub use expand::{ExpandCapacity, ExpandedTrace};
pub use ffi::prefer_eager_module_loading;
pub(crate) use ffi::{Handle, Status};
pub use ops::{add, bind, bind_round, eq, mul, round, split_eq, sum, Scalar};
pub use plan::{ArenaPlan, PlanError, Region, TableId};
pub(crate) use plan::{StaticInput, SCRATCH_PARTIALS};
#[cfg(any(test, feature = "test-utils"))]
use schedule::receipts::VramSummary;
#[cfg(test)]
pub(crate) use table::bytes_of;
pub use table::{DeviceCopy, DeviceTable};
pub use telemetry::DeviceTelemetry;
pub use upload::{PinnedUpload, StagedUpload};

/// Running device memory peaks captured when the isolated VRAM audit is active.
#[cfg(any(test, feature = "test-utils"))]
pub fn vram_summary() -> Option<VramSummary> {
    #[cfg(all(feature = "cuda", feature = "test-utils"))]
    {
        ffi::vram::summary()
    }
    #[cfg(not(all(feature = "cuda", feature = "test-utils")))]
    {
        None
    }
}

#[cfg(all(test, feature = "test-utils", not(feature = "cuda")))]
use std::cell::{Cell, UnsafeCell};
use std::ffi::c_int;
use std::mem;
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

#[cfg(feature = "cuda")]
use ffi::cuda_stream_synchronize;
use ffi::{
    cuda_device_get_attribute, cuda_device_get_stream_priority_range, cuda_event_create_with_flags,
    cuda_event_destroy, cuda_free, cuda_free_host, cuda_get_last_error, cuda_host_alloc,
    cuda_malloc, cuda_set_device, cuda_stream_create_with_priority, cuda_stream_destroy,
    DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR,
    DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, ERROR_MEMORY_ALLOCATION, EVENT_DISABLE_TIMING,
    HOST_ALLOC_DEFAULT, STREAM_NON_BLOCKING, SUCCESS,
};
use upload::UploadLock;
use whir::{AUX_CODEWORD, CODEWORD};

#[cfg(all(test, feature = "test-utils", not(feature = "cuda")))]
thread_local! {
    pub(crate) static HOST_ARENA_ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

/// Single-use pre-initialized CUDA context, streams, events, and pinned upload
/// slabs for one block's working [`Device`]. Built on a background thread while
/// CPU admission runs, then moved once into [`Device::from_handles`].
#[derive(Debug)]
pub struct DeviceHandles {
    ordinal: c_int,
    multiprocessors: u32,
    compute: Handle,
    copy: Handle,
    before_copy: Handle,
    uploads: [UploadSlot; 2],
    upload_bytes: [usize; 2],
    #[cfg(feature = "cuda")]
    staging: IngressStaging,
}

// SAFETY: CUDA owns the objects behind these handles and allows transferring
// them across host threads once bound to `ordinal`.
unsafe impl Send for DeviceHandles {}

impl DeviceHandles {
    fn has_handles(&self) -> bool {
        #[cfg(feature = "cuda")]
        if self.staging.has_handles() {
            return true;
        }
        !self.compute.is_null()
            || !self.copy.is_null()
            || !self.before_copy.is_null()
            || self
                .uploads
                .iter()
                .any(|slot| !slot.done.is_null() || !slot.host.is_null())
    }

    /// Initializes device `ordinal`, checks its compute capability, and
    /// pre-allocates streams, events, and zeroed pinned upload slabs sized for
    /// a `2^log_t`-cycle trace.
    pub fn for_log_t(ordinal: usize, _log_t: u8) -> Result<Self, GpuError> {
        let ordinal = if cfg!(feature = "cuda") {
            c_int::try_from(ordinal).map_err(|_| OpError::Ordinal { ordinal })?
        } else {
            0
        };
        let module_loading = ffi::module_loading_mode();
        let context = tracing::info_span!(
            "continuation.block.pre.context",
            module_loading = module_loading.as_deref().unwrap_or("unset")
        )
        .entered();
        // SAFETY: select the device on the calling thread before creating resources.
        setup("cudaSetDevice", unsafe { cuda_set_device(ordinal) })?;
        let (major, minor) = compute_capability(ordinal)?;
        check_capability(major, minor)?;
        let multiprocessors = device_attribute(ordinal, DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT)?;
        drop(context);

        let mut handles = Self {
            ordinal,
            multiprocessors,
            compute: ptr::null_mut(),
            copy: ptr::null_mut(),
            before_copy: ptr::null_mut(),
            uploads: [UploadSlot::default(), UploadSlot::default()],
            upload_bytes: [0, 0],
            #[cfg(feature = "cuda")]
            staging: IngressStaging::default(),
        };
        // SAFETY: all out parameters are writable; `DeviceHandles::drop` frees
        // any partial allocations if a subsequent setup call fails.
        unsafe {
            let _span = tracing::info_span!("continuation.block.pre.streams").entered();
            let (least_priority, greatest_priority) = stream_priorities()?;
            #[cfg(not(feature = "cuda"))]
            let _ = least_priority;
            setup(
                "cudaStreamCreateWithPriority",
                cuda_stream_create_with_priority(
                    &raw mut handles.compute,
                    STREAM_NON_BLOCKING,
                    greatest_priority,
                ),
            )?;
            setup(
                "cudaStreamCreateWithPriority",
                cuda_stream_create_with_priority(
                    &raw mut handles.copy,
                    STREAM_NON_BLOCKING,
                    greatest_priority,
                ),
            )?;
            setup(
                "cudaEventCreateWithFlags",
                cuda_event_create_with_flags(&raw mut handles.before_copy, EVENT_DISABLE_TIMING),
            )?;
            for (index, slot) in handles.uploads.iter_mut().enumerate() {
                let _slot =
                    tracing::info_span!("continuation.block.pre.upload_slot", index).entered();
                setup(
                    "cudaEventCreateWithFlags",
                    cuda_event_create_with_flags(&raw mut slot.done, EVENT_DISABLE_TIMING),
                )?;
                let mut host = ptr::null_mut();
                setup(
                    "cudaHostAlloc",
                    cuda_host_alloc(
                        &raw mut host,
                        PREALLOC_UPLOAD_SLAB_BYTES,
                        HOST_ALLOC_DEFAULT,
                    ),
                )?;
                if !host.is_null() {
                    // SAFETY: the allocation above succeeded and nothing else can reach it yet.
                    ptr::write_bytes(host.cast::<u8>(), 0, PREALLOC_UPLOAD_SLAB_BYTES);
                }
                slot.host = host;
                handles.upload_bytes[index] = PREALLOC_UPLOAD_SLAB_BYTES;
            }
            #[cfg(feature = "cuda")]
            {
                setup(
                    "cudaStreamCreateWithPriority",
                    cuda_stream_create_with_priority(
                        &raw mut handles.staging.stream,
                        STREAM_NON_BLOCKING,
                        least_priority,
                    ),
                )?;
                setup(
                    "cudaEventCreateWithFlags",
                    cuda_event_create_with_flags(
                        &raw mut handles.staging.done,
                        EVENT_DISABLE_TIMING,
                    ),
                )?;
                setup(
                    "cudaEventCreateWithFlags",
                    cuda_event_create_with_flags(
                        &raw mut handles.staging.after_reduce,
                        EVENT_DISABLE_TIMING,
                    ),
                )?;
                setup(
                    "cudaEventCreateWithFlags",
                    cuda_event_create_with_flags(
                        &raw mut handles.staging.after_expand,
                        EVENT_DISABLE_TIMING,
                    ),
                )?;
                for slot in &mut handles.staging.slots {
                    setup(
                        "cudaEventCreateWithFlags",
                        cuda_event_create_with_flags(&raw mut slot.done, EVENT_DISABLE_TIMING),
                    )?;
                    let mut host = ptr::null_mut();
                    setup(
                        "cudaHostAlloc",
                        cuda_host_alloc(
                            &raw mut host,
                            INGRESS_STAGING_SLOT_BYTES,
                            HOST_ALLOC_DEFAULT,
                        ),
                    )?;
                    if host.is_null() {
                        return Err(GpuError::from_status(
                            "cudaHostAlloc",
                            ERROR_MEMORY_ALLOCATION,
                        ));
                    }
                    ptr::write_bytes(host.cast::<u8>(), 0, INGRESS_STAGING_SLOT_BYTES);
                    slot.host = host;
                }
                handles.staging.slot_bytes = INGRESS_STAGING_SLOT_BYTES;
            }
        }
        Ok(handles)
    }
}

impl Drop for DeviceHandles {
    fn drop(&mut self) {
        if !self.has_handles() {
            return;
        }
        // SAFETY: every non-null handle was created on `self.ordinal` and was
        // never moved into a `DeviceInner`.
        unsafe {
            let _ = cuda_set_device(self.ordinal);
            #[cfg(feature = "cuda")]
            {
                let _ = self.staging.destroy_checked();
            }
            for slot in &mut self.uploads {
                if !slot.done.is_null() {
                    let _ = cuda_event_destroy(slot.done);
                    slot.done = ptr::null_mut();
                }
                if !slot.host.is_null() {
                    let _ = cuda_free_host(slot.host);
                    slot.host = ptr::null_mut();
                }
            }
            if !self.before_copy.is_null() {
                let _ = cuda_event_destroy(self.before_copy);
                self.before_copy = ptr::null_mut();
            }
            if !self.copy.is_null() {
                let _ = cuda_stream_destroy(self.copy);
                self.copy = ptr::null_mut();
            }
            if !self.compute.is_null() {
                let _ = cuda_stream_destroy(self.compute);
                self.compute = ptr::null_mut();
            }
        }
    }
}

/// Maximum bytes per pinned copy-stream upload slot (two slots of 16 MiB each).
pub(crate) const UPLOAD_SLOT_CAP_BYTES: usize = 16 << 20;
/// Maximum bytes for the compute-stream WHIR staging sub-slab in slot 0.
const WHIR_TRANSFER_CAP_BYTES: usize = 16 << 20;
/// Pinned slab size pre-allocated per slot in [`DeviceHandles`] (64 MiB total).
const PREALLOC_UPLOAD_SLAB_BYTES: usize = 32 << 20;

/// Per-device typed fault latch. First device error wins and poisons this device.
#[derive(Debug, Default)]
struct DeviceFaultLatch {
    faulted: AtomicBool,
    error: Mutex<Option<GpuError>>,
}

impl DeviceFaultLatch {
    fn record(&self, error: GpuError) {
        let mut slot = self.error.lock().unwrap_or_else(PoisonError::into_inner);
        let _ = slot.get_or_insert(error);
        self.faulted.store(true, Ordering::Release);
    }

    fn fault(&self) -> Option<GpuError> {
        if !self.faulted.load(Ordering::Acquire) {
            return None;
        }
        self.error
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    fn check(&self) -> Result<(), GpuError> {
        self.fault().map_or(Ok(()), Err)
    }
}

/// One runtime for a GPU, with resources shared by its host submission threads.
#[derive(Debug)]
pub struct Device {
    inner: Arc<DeviceInner>,
}

#[derive(Debug)]
pub(crate) struct DeviceInner {
    pub ordinal: c_int,
    pub multiprocessors: u32,
    pub plan: ArenaPlan,
    pub arena: Handle,
    arena_capacity: usize,
    #[cfg(feature = "cuda")]
    arena_generation: u64,
    #[cfg(all(test, not(feature = "cuda")))]
    host_arena: Vec<UnsafeCell<u64>>,
    pub compute: Handle,
    pub copy: Handle,
    pub before_copy: Handle,
    pub active: AtomicBool,
    fault: DeviceFaultLatch,
    released: bool,
    upload_next: UploadLock,
    pub uploads: [UploadSlot; 2],
    upload_capacities: [usize; 2],
    #[cfg(feature = "cuda")]
    pub staging: IngressStaging,
    pub whir_transfer_bytes: usize,
}

#[derive(Debug, Default)]
pub(crate) struct UploadSlot {
    pub host: Handle,
    pub done: Handle,
}

#[cfg(feature = "cuda")]
pub(crate) const INGRESS_STAGING_SLOT_BYTES: usize = 16 << 20;

/// Dedicated stream, events, and pinned double buffer for pipelined
/// cross-chunk compact ingress into the dead arena tail.
#[cfg(feature = "cuda")]
#[derive(Debug, Default)]
pub(crate) struct IngressStaging {
    pub stream: Handle,
    pub done: Handle,
    pub after_reduce: Handle,
    pub after_expand: Handle,
    pub slots: [UploadSlot; 2],
    pub slot_bytes: usize,
}

#[cfg(feature = "cuda")]
impl IngressStaging {
    pub(crate) fn is_ready(&self) -> bool {
        !self.stream.is_null()
            && !self.done.is_null()
            && !self.after_reduce.is_null()
            && !self.after_expand.is_null()
            && self.slot_bytes != 0
            && self
                .slots
                .iter()
                .all(|slot| !slot.host.is_null() && !slot.done.is_null())
    }

    fn has_handles(&self) -> bool {
        !self.stream.is_null()
            || !self.done.is_null()
            || !self.after_reduce.is_null()
            || !self.after_expand.is_null()
            || self
                .slots
                .iter()
                .any(|slot| !slot.done.is_null() || !slot.host.is_null())
    }

    fn take(&mut self) -> Self {
        Self {
            stream: mem::replace(&mut self.stream, ptr::null_mut()),
            done: mem::replace(&mut self.done, ptr::null_mut()),
            after_reduce: mem::replace(&mut self.after_reduce, ptr::null_mut()),
            after_expand: mem::replace(&mut self.after_expand, ptr::null_mut()),
            slots: [
                UploadSlot {
                    host: mem::replace(&mut self.slots[0].host, ptr::null_mut()),
                    done: mem::replace(&mut self.slots[0].done, ptr::null_mut()),
                },
                UploadSlot {
                    host: mem::replace(&mut self.slots[1].host, ptr::null_mut()),
                    done: mem::replace(&mut self.slots[1].done, ptr::null_mut()),
                },
            ],
            slot_bytes: mem::replace(&mut self.slot_bytes, 0),
        }
    }

    /// Destroys every allocated staging handle, returning `(drained, first_error)`.
    /// Always checks any non-null staging stream independently of `active`, and
    /// withholds pinned staging slabs whenever staging synchronization fails.
    /// Caller must have selected the owning device on the current thread.
    unsafe fn destroy_checked(&mut self) -> (bool, Option<GpuError>) {
        let mut first_error = None;
        let mut drained = true;
        if !self.stream.is_null() {
            // SAFETY: caller selected the owning device; synchronize the staging stream
            // independently of `active` before freeing staging slabs or the arena.
            let status = unsafe { cuda_stream_synchronize(self.stream) };
            if status != SUCCESS {
                drained = false;
                let _ = first_error
                    .get_or_insert_with(|| GpuError::from_status("cudaStreamSynchronize", status));
            }
        }
        for slot in &mut self.slots {
            if !slot.done.is_null() {
                // SAFETY: handle was allocated on the selected device.
                let status = unsafe { cuda_event_destroy(slot.done) };
                slot.done = ptr::null_mut();
                if status != SUCCESS {
                    let _ = first_error
                        .get_or_insert_with(|| GpuError::from_status("cudaEventDestroy", status));
                }
            }
            if !slot.host.is_null() {
                if drained {
                    // SAFETY: staging stream is drained when `drained` is true.
                    let status = unsafe { cuda_free_host(slot.host) };
                    slot.host = ptr::null_mut();
                    if status != SUCCESS {
                        let _ = first_error
                            .get_or_insert_with(|| GpuError::from_status("cudaFreeHost", status));
                    }
                } else {
                    slot.host = ptr::null_mut();
                }
            }
        }
        for event in [
            &mut self.after_expand,
            &mut self.after_reduce,
            &mut self.done,
        ] {
            if !event.is_null() {
                // SAFETY: handle was allocated on the selected device.
                let status = unsafe { cuda_event_destroy(*event) };
                *event = ptr::null_mut();
                if status != SUCCESS {
                    let _ = first_error
                        .get_or_insert_with(|| GpuError::from_status("cudaEventDestroy", status));
                }
            }
        }
        if !self.stream.is_null() {
            // SAFETY: handle was allocated on the selected device.
            let status = unsafe { cuda_stream_destroy(self.stream) };
            self.stream = ptr::null_mut();
            if status != SUCCESS {
                let _ = first_error
                    .get_or_insert_with(|| GpuError::from_status("cudaStreamDestroy", status));
            }
        }
        self.slot_bytes = 0;
        (drained, first_error)
    }
}

// SAFETY: CUDA owns the objects behind these handles and allows their use on
// any thread that selects this device. The last context drains its streams
// before the device can drop.
unsafe impl Send for DeviceInner {}
// SAFETY: the active context serializes submissions and upload_next grants
// exclusive CPU access to pinned memory after its preceding DMA completes.
unsafe impl Sync for DeviceInner {}

impl Device {
    /// Plans the shape and allocates the arena and transfer resources once.
    /// Refuses a device whose compute capability has no kernel image in this
    /// build before allocating anything.
    ///
    /// `cudaHostAlloc` does not initialize memory, so this zeroes every pinned
    /// upload slot over its whole length before the device exists. Later writes
    /// store only [`DeviceCopy`] values, which have no padding, so staging may
    /// borrow any part of a slot as an initialized slice.
    pub fn new(ordinal: usize, shape: &Shape) -> Result<Self, GpuError> {
        let plan = || {
            tracing::info_span!("continuation.block.pre.arena_fit")
                .in_scope(|| fits(shape).map_err(GpuError::from))
        };
        match Self::allocate(ordinal, plan) {
            Err(GpuError::Device(fault))
                if fault.call == "cudaMalloc" && fault.code == ERROR_MEMORY_ALLOCATION =>
            {
                let retry = tracing::info_span!("continuation.block.pre.arena_refit")
                    .in_scope(|| (fits(shape), fits_regenerating(shape)));
                let plan = match retry {
                    (Ok(preferred), Ok(plan)) if plan.bytes() < preferred.bytes() => plan,
                    _ => return Err(GpuError::Device(fault)),
                };
                // SAFETY: clear this thread's failed allocation status before another
                // attempt so the successful device's first launcher cannot report it.
                let _ = unsafe { cuda_get_last_error() };
                Self::with_plan(ordinal, plan)
            }
            result => result,
        }
    }

    /// Plans `shape` and allocates its arena while taking ownership of the
    /// single-use pre-initialized streams, events, and pinned upload slabs.
    pub fn from_handles(mut handles: DeviceHandles, shape: &Shape) -> Result<Self, GpuError> {
        let plan = || {
            tracing::info_span!("continuation.block.pre.arena_fit")
                .in_scope(|| fits(shape).map_err(GpuError::from))
        };
        match Self::allocate_from_handles(&mut handles, plan) {
            Err(GpuError::Device(fault))
                if fault.call == "cudaMalloc" && fault.code == ERROR_MEMORY_ALLOCATION =>
            {
                let retry = tracing::info_span!("continuation.block.pre.arena_refit")
                    .in_scope(|| (fits(shape), fits_regenerating(shape)));
                let plan = match retry {
                    (Ok(preferred), Ok(plan)) if plan.bytes() < preferred.bytes() => plan,
                    _ => return Err(GpuError::Device(fault)),
                };
                // SAFETY: clear this thread's failed allocation status before another
                // attempt so the successful device's first launcher cannot report it.
                let _ = unsafe { cuda_get_last_error() };
                Self::allocate_from_handles(&mut handles, || Ok(plan))
            }
            result => result,
        }
    }

    /// Consumes this device and verifies that no `ProofContext` or table still
    /// holds a live reference, that the last context drained cleanly, and that
    /// every CUDA release call succeeded.
    pub(crate) fn finish_idle(self) -> Result<(), GpuError> {
        let ordinal = self.inner.ordinal as usize;
        let mut inner = match Arc::try_unwrap(self.inner) {
            Ok(inner) => inner,
            Err(arc) => {
                arc.check_healthy()?;
                return Err(GpuError::Busy { ordinal });
            }
        };
        inner.release_resources()
    }

    fn with_plan(ordinal: usize, plan: ArenaPlan) -> Result<Self, GpuError> {
        Self::allocate(ordinal, || Ok(plan))
    }

    fn allocate_from_handles(
        handles: &mut DeviceHandles,
        plan: impl FnOnce() -> Result<ArenaPlan, GpuError>,
    ) -> Result<Self, GpuError> {
        let ordinal = handles.ordinal;
        // SAFETY: bind the initialized device on the calling thread before allocation.
        setup("cudaSetDevice", unsafe { cuda_set_device(ordinal) })?;
        let plan = plan()?;
        let bytes = usize::try_from(plan.bytes()).map_err(|_| OpError::Address)?;
        let mut device = DeviceInner::empty(ordinal, handles.multiprocessors, plan);
        let needed_uploads = upload_slab_bytes(&device.plan, device.whir_transfer_bytes)?;
        let allocation = tracing::info_span!("continuation.block.pre.arena_alloc", bytes).entered();
        // SAFETY: `device.arena` is writable on `ordinal`.
        setup("cudaMalloc", unsafe {
            cuda_malloc(&raw mut device.arena, bytes)
        })?;
        device.arena_capacity = bytes;
        #[cfg(feature = "cuda")]
        {
            device.arena_generation = 1;
        }
        drop(allocation);

        device.compute = mem::replace(&mut handles.compute, ptr::null_mut());
        device.copy = mem::replace(&mut handles.copy, ptr::null_mut());
        device.before_copy = mem::replace(&mut handles.before_copy, ptr::null_mut());
        #[cfg(feature = "cuda")]
        {
            device.staging = handles.staging.take();
        }
        for (index, slot) in device.uploads.iter_mut().enumerate() {
            slot.done = mem::replace(&mut handles.uploads[index].done, ptr::null_mut());
            let needed = needed_uploads[index];
            if !handles.uploads[index].host.is_null() && handles.upload_bytes[index] >= needed {
                slot.host = mem::replace(&mut handles.uploads[index].host, ptr::null_mut());
                device.upload_capacities[index] = handles.upload_bytes[index];
            } else {
                if !handles.uploads[index].host.is_null() {
                    // SAFETY: `handles` owns this slab exclusively before transfer.
                    let status = unsafe { cuda_free_host(handles.uploads[index].host) };
                    handles.uploads[index].host = ptr::null_mut();
                    handles.upload_bytes[index] = 0;
                    setup("cudaFreeHost", status)?;
                }
                let _slot =
                    tracing::info_span!("continuation.block.pre.upload_slot", index).entered();
                let mut host = ptr::null_mut();
                // SAFETY: `host` is writable and owned by `device` on success.
                unsafe {
                    setup(
                        "cudaHostAlloc",
                        cuda_host_alloc(&raw mut host, needed, HOST_ALLOC_DEFAULT),
                    )?;
                    if !host.is_null() {
                        ptr::write_bytes(host.cast::<u8>(), 0, needed);
                    }
                }
                slot.host = host;
                device.upload_capacities[index] = needed;
            }
        }
        Ok(Self {
            inner: Arc::new(device),
        })
    }

    fn allocate(
        ordinal: usize,
        plan: impl FnOnce() -> Result<ArenaPlan, GpuError>,
    ) -> Result<Self, GpuError> {
        let ordinal = if cfg!(feature = "cuda") {
            c_int::try_from(ordinal).map_err(|_| OpError::Ordinal { ordinal })?
        } else {
            0
        };
        let module_loading = ffi::module_loading_mode();
        let context = tracing::info_span!(
            "continuation.block.pre.context",
            module_loading = module_loading.as_deref().unwrap_or("unset")
        )
        .entered();
        // SAFETY: select the device on the calling thread before creating resources.
        setup("cudaSetDevice", unsafe { cuda_set_device(ordinal) })?;
        let (major, minor) = compute_capability(ordinal)?;
        check_capability(major, minor)?;
        let multiprocessors = device_attribute(ordinal, DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT)?;
        drop(context);
        let plan = plan()?;
        let bytes = usize::try_from(plan.bytes()).map_err(|_| OpError::Address)?;
        let mut device = DeviceInner::empty(ordinal, multiprocessors, plan);
        let needed_uploads = upload_slab_bytes(&device.plan, device.whir_transfer_bytes)?;
        let allocation = tracing::info_span!("continuation.block.pre.arena_alloc", bytes).entered();
        // SAFETY: all out parameters are writable. The selected device owns
        // every successful allocation, including on partial setup failure.
        unsafe {
            setup("cudaMalloc", cuda_malloc(&raw mut device.arena, bytes))?;
            device.arena_capacity = bytes;
            #[cfg(feature = "cuda")]
            {
                device.arena_generation = 1;
            }
            drop(allocation);
            let _span = tracing::info_span!("continuation.block.pre.streams").entered();
            let (_, greatest_priority) = stream_priorities()?;
            setup(
                "cudaStreamCreateWithPriority",
                cuda_stream_create_with_priority(
                    &raw mut device.compute,
                    STREAM_NON_BLOCKING,
                    greatest_priority,
                ),
            )?;
            setup(
                "cudaStreamCreateWithPriority",
                cuda_stream_create_with_priority(
                    &raw mut device.copy,
                    STREAM_NON_BLOCKING,
                    greatest_priority,
                ),
            )?;
            setup(
                "cudaEventCreateWithFlags",
                cuda_event_create_with_flags(&raw mut device.before_copy, EVENT_DISABLE_TIMING),
            )?;
            for (index, slot) in device.uploads.iter_mut().enumerate() {
                let _slot =
                    tracing::info_span!("continuation.block.pre.upload_slot", index).entered();
                setup(
                    "cudaEventCreateWithFlags",
                    cuda_event_create_with_flags(&raw mut slot.done, EVENT_DISABLE_TIMING),
                )?;
                let mut host = ptr::null_mut();
                let bytes = needed_uploads[index];
                setup(
                    "cudaHostAlloc",
                    cuda_host_alloc(&raw mut host, bytes, HOST_ALLOC_DEFAULT),
                )?;
                // SAFETY: the allocation above succeeded and nothing else can reach it yet.
                ptr::write_bytes(host.cast::<u8>(), 0, bytes);
                slot.host = host;
                device.upload_capacities[index] = bytes;
            }
        }
        Ok(Self {
            inner: Arc::new(device),
        })
    }

    /// Rebinds this idle device to `shape`, keeping the existing CUDA streams,
    /// events, VRAM arena, and pinned upload buffers whenever `shape` fits in
    /// the already-allocated capacities. Grows a buffer by freeing the smaller
    /// allocation first so peak memory never holds both.
    pub fn replan(mut self, shape: &Shape) -> Result<Self, GpuError> {
        self.inner.check_healthy()?;
        let ordinal = self.inner.ordinal;
        if self.inner.active.load(Ordering::Acquire) {
            return Err(GpuError::Busy {
                ordinal: ordinal as usize,
            });
        }
        let Some(inner) = Arc::get_mut(&mut self.inner) else {
            return Err(GpuError::Busy {
                ordinal: ordinal as usize,
            });
        };
        let plan = tracing::info_span!("continuation.block.pre.arena_fit")
            .in_scope(|| fits(shape).map_err(GpuError::from))?;
        match Self::replan_with(inner, plan) {
            Err(GpuError::Device(fault))
                if fault.call == "cudaMalloc" && fault.code == ERROR_MEMORY_ALLOCATION =>
            {
                let retry = tracing::info_span!("continuation.block.pre.arena_refit")
                    .in_scope(|| (fits(shape), fits_regenerating(shape)));
                let plan = match retry {
                    (Ok(preferred), Ok(plan)) if plan.bytes() < preferred.bytes() => plan,
                    _ => return Err(GpuError::Device(fault)),
                };
                // SAFETY: clear this thread's failed allocation status before retrying.
                let _ = unsafe { cuda_get_last_error() };
                Self::replan_with(inner, plan)?;
            }
            Err(error) => return Err(error),
            Ok(()) => {}
        }
        Ok(self)
    }

    fn replan_with(inner: &mut DeviceInner, plan: ArenaPlan) -> Result<(), GpuError> {
        let needed_arena = usize::try_from(plan.bytes()).map_err(|_| OpError::Address)?;
        let whir_transfer = whir_transfer_bytes(&plan);
        let needed_uploads = upload_slab_bytes(&plan, whir_transfer)?;
        // SAFETY: select this device on the calling thread before touching allocations.
        setup("cudaSetDevice", unsafe { cuda_set_device(inner.ordinal) })?;
        if needed_arena > inner.arena_capacity {
            let _span =
                tracing::info_span!("continuation.block.pre.arena_alloc", bytes = needed_arena)
                    .entered();
            if !inner.arena.is_null() {
                #[cfg(feature = "cuda")]
                if !inner.staging.stream.is_null() {
                    // SAFETY: drain any staging copy before freeing the arena.
                    let status = unsafe { cuda_stream_synchronize(inner.staging.stream) };
                    if status != SUCCESS {
                        let error = GpuError::from_status("cudaStreamSynchronize", status);
                        inner.record_fault(error.clone());
                        return Err(error);
                    }
                }
                // SAFETY: `inner` is uniquely owned and idle; free before growing.
                let status = unsafe { cuda_free(inner.arena) };
                inner.arena = ptr::null_mut();
                inner.arena_capacity = 0;
                if status != SUCCESS {
                    let error = GpuError::from_status("cudaFree", status);
                    inner.record_fault(error.clone());
                    return Err(error);
                }
            }
            // SAFETY: out pointer is writable on the selected device.
            setup("cudaMalloc", unsafe {
                cuda_malloc(&raw mut inner.arena, needed_arena)
            })?;
            inner.arena_capacity = needed_arena;
            #[cfg(feature = "cuda")]
            {
                inner.arena_generation = inner.arena_generation.wrapping_add(1);
            }
        }
        for (index, (slot, needed)) in inner.uploads.iter_mut().zip(needed_uploads).enumerate() {
            if needed > inner.upload_capacities[index] {
                let _slot =
                    tracing::info_span!("continuation.block.pre.upload_slot", index).entered();
                if !slot.host.is_null() {
                    // SAFETY: `inner` is uniquely owned and idle; no DMA touches this buffer.
                    let status = unsafe { cuda_free_host(slot.host) };
                    slot.host = ptr::null_mut();
                    inner.upload_capacities[index] = 0;
                    if status != SUCCESS {
                        let error = GpuError::from_status("cudaFreeHost", status);
                        inner.record_fault(error.clone());
                        return Err(error);
                    }
                }
                let mut host = ptr::null_mut();
                // SAFETY: `host` is writable and zeroed before any caller borrows the slot.
                unsafe {
                    setup(
                        "cudaHostAlloc",
                        cuda_host_alloc(&raw mut host, needed, HOST_ALLOC_DEFAULT),
                    )?;
                    if host.is_null() {
                        return Err(GpuError::from_status(
                            "cudaHostAlloc",
                            ERROR_MEMORY_ALLOCATION,
                        ));
                    }
                    ptr::write_bytes(host.cast::<u8>(), 0, needed);
                }
                slot.host = host;
                inner.upload_capacities[index] = needed;
            }
        }
        inner.plan = plan;
        inner.whir_transfer_bytes = whir_transfer;
        inner.upload_next = UploadLock::default();
        Ok(())
    }

    pub fn plan(&self) -> &ArenaPlan {
        &self.inner.plan
    }

    /// Uses the same plan that sized the allocated arena.
    pub fn begin(&self) -> Result<ProofContext, GpuError> {
        ProofContext::new(Arc::clone(&self.inner))
    }
}

fn upload_slot_bytes(plan: &ArenaPlan) -> usize {
    plan.upload_bytes().min(UPLOAD_SLOT_CAP_BYTES)
}

fn upload_slab_bytes(plan: &ArenaPlan, whir_transfer: usize) -> Result<[usize; 2], OpError> {
    let slot = upload_slot_bytes(plan);
    let readback = plan.whir_readback_bytes();
    Ok([
        slot.checked_add(whir_transfer).ok_or(OpError::Address)?,
        slot.checked_add(readback).ok_or(OpError::Address)?,
    ])
}

fn whir_transfer_bytes(plan: &ArenaPlan) -> usize {
    // Standalone advice and snapshots store codewords in typed slot tables.
    if plan.whir_schedule.is_some()
        || plan
            .regions()
            .iter()
            .any(|(region, _)| matches!(region.name, CODEWORD | AUX_CODEWORD) && region.bytes != 0)
    {
        upload_slot_bytes(plan).clamp(256 << 10, WHIR_TRANSFER_CAP_BYTES)
    } else {
        0
    }
}

impl DeviceInner {
    /// The device record before setup allocates anything. Every handle is
    /// null, so dropping it releases nothing.
    fn empty(ordinal: c_int, multiprocessors: u32, plan: ArenaPlan) -> Self {
        let whir_transfer_bytes = whir_transfer_bytes(&plan);
        Self {
            ordinal,
            multiprocessors,
            plan,
            arena: ptr::null_mut(),
            arena_capacity: 0,
            #[cfg(feature = "cuda")]
            arena_generation: 0,
            #[cfg(all(test, not(feature = "cuda")))]
            host_arena: Vec::new(),
            compute: ptr::null_mut(),
            copy: ptr::null_mut(),
            before_copy: ptr::null_mut(),
            active: AtomicBool::new(false),
            fault: DeviceFaultLatch::default(),
            released: false,
            upload_next: UploadLock::default(),
            uploads: [UploadSlot::default(), UploadSlot::default()],
            upload_capacities: [0, 0],
            #[cfg(feature = "cuda")]
            staging: IngressStaging::default(),
            whir_transfer_bytes,
        }
    }

    pub(crate) fn record_fault(&self, error: GpuError) {
        self.fault.record(error);
    }

    pub(crate) fn fault(&self) -> Option<GpuError> {
        self.fault.fault()
    }

    pub(crate) fn check_healthy(&self) -> Result<(), GpuError> {
        self.fault.check()
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn arena_capacity(&self) -> usize {
        self.arena_capacity
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn arena_generation(&self) -> u64 {
        self.arena_generation
    }

    pub(crate) fn upload_slot_bytes(&self) -> usize {
        upload_slot_bytes(&self.plan)
    }

    fn whir_transfer(&self) -> Handle {
        self.uploads[0]
            .host
            .wrapping_byte_add(self.upload_slot_bytes())
    }

    fn whir_readback(&self) -> Handle {
        self.uploads[1]
            .host
            .wrapping_byte_add(self.upload_slot_bytes())
    }
}

#[cfg(all(test, not(feature = "cuda")))]
impl Device {
    /// A device that holds `shape`'s plan but no CUDA resources, for tests of
    /// code that names a device and never submits work to it.
    pub(crate) fn unallocated(shape: &Shape) -> Result<Self, Refusal> {
        let inner = Arc::new(DeviceInner::empty(0, 0, fits(shape)?));
        Ok(Self { inner })
    }

    /// A device for host tests of sessions: this thread's runtime calls succeed
    /// ([`ffi::emulation`]), and the upload slots are leaked host memory. The
    /// arena starts at address zero and holds nothing.
    pub(crate) fn emulated(shape: &Shape) -> Result<Self, Refusal> {
        ffi::emulation::enable();
        let mut inner = DeviceInner::empty(0, 0, fits(shape)?);
        let needed_uploads = upload_slab_bytes(&inner.plan, inner.whir_transfer_bytes);
        let needed_uploads = needed_uploads.map_err(|_| Refusal::Overflow)?;
        inner.arena_capacity =
            usize::try_from(inner.plan.bytes()).map_err(|_| Refusal::Overflow)?;
        for (index, slot) in inner.uploads.iter_mut().enumerate() {
            let bytes = needed_uploads[index];
            let words = bytes.div_ceil(8);
            slot.host = vec![0_u64; words].leak().as_mut_ptr().cast();
            inner.upload_capacities[index] = bytes;
        }
        Ok(Self {
            inner: Arc::new(inner),
        })
    }

    pub(crate) fn backed(shape: &Shape) -> Result<Self, Refusal> {
        ffi::emulation::enable();
        let mut device = Self::unallocated(shape)?;
        let inner = Arc::get_mut(&mut device.inner).ok_or(Refusal::Overflow)?;
        let bytes = usize::try_from(inner.plan.bytes()).map_err(|_| Refusal::Overflow)?;
        let words = bytes.div_ceil(8) + 32;
        inner
            .host_arena
            .try_reserve_exact(words)
            .map_err(|_| Refusal::Overflow)?;
        inner
            .host_arena
            .resize_with(words, || UnsafeCell::new(u64::MAX));
        HOST_ARENA_ALLOCATIONS.update(|n| n + 1);
        let base = inner.host_arena.as_mut_ptr();
        inner.arena = base.wrapping_add(base.align_offset(256)).cast();
        inner.arena_capacity = bytes;
        Ok(device)
    }
}

/// Decides whether device teardown may free pinned upload slabs and the device
/// arena after checking device selection, compute/copy `active`, and staging
/// stream synchronization.
const fn release_free_policy(
    active: bool,
    selected_ok: bool,
    staging_drained: bool,
) -> (bool, bool) {
    let free_uploads = !active && selected_ok;
    let free_arena = !active && selected_ok && staging_drained;
    (free_uploads, free_arena)
}

impl DeviceInner {
    pub(crate) fn release_resources(&mut self) -> Result<(), GpuError> {
        #[cfg(all(test, not(feature = "cuda")))]
        if !self.host_arena.is_empty() {
            self.released = true;
            return self.check_healthy();
        }
        if self.released {
            return self.check_healthy();
        }
        self.released = true;
        let mut first_error = self.fault();
        let active = self.active.load(Ordering::Acquire);
        #[cfg(feature = "cuda")]
        let has_staging = self.staging.has_handles();
        #[cfg(not(feature = "cuda"))]
        let has_staging = false;
        let has_handles = has_staging
            || !self.arena.is_null()
            || !self.compute.is_null()
            || !self.copy.is_null()
            || !self.before_copy.is_null()
            || self
                .uploads
                .iter()
                .any(|slot| !slot.done.is_null() || !slot.host.is_null());
        if has_handles {
            // SAFETY: non-null handles came from CUDA on this device. No context
            // or staging token can still access the resources.
            unsafe {
                let selected = cuda_set_device(self.ordinal);
                if selected != SUCCESS {
                    let _ = first_error
                        .get_or_insert_with(|| GpuError::from_status("cudaSetDevice", selected));
                }
                #[cfg(feature = "cuda")]
                let staging_drained = {
                    let (drained, error) = self.staging.destroy_checked();
                    if let Some(error) = error {
                        let _ = first_error.get_or_insert(error);
                    }
                    drained
                };
                #[cfg(not(feature = "cuda"))]
                let staging_drained = true;
                let (free_uploads, free_arena) =
                    release_free_policy(active, selected == SUCCESS, staging_drained);
                for slot in &mut self.uploads {
                    if !slot.done.is_null() {
                        let status = cuda_event_destroy(slot.done);
                        slot.done = ptr::null_mut();
                        if status != SUCCESS {
                            let _ = first_error.get_or_insert_with(|| {
                                GpuError::from_status("cudaEventDestroy", status)
                            });
                        }
                    }
                    // Unfenced compute/copy DMA or failed selection leaves pinned slabs in use.
                    if !slot.host.is_null() {
                        if free_uploads {
                            let status = cuda_free_host(slot.host);
                            slot.host = ptr::null_mut();
                            if status != SUCCESS {
                                let _ = first_error.get_or_insert_with(|| {
                                    GpuError::from_status("cudaFreeHost", status)
                                });
                            }
                        } else {
                            slot.host = ptr::null_mut();
                        }
                    }
                }
                if !self.before_copy.is_null() {
                    let status = cuda_event_destroy(self.before_copy);
                    self.before_copy = ptr::null_mut();
                    if status != SUCCESS {
                        let _ = first_error.get_or_insert_with(|| {
                            GpuError::from_status("cudaEventDestroy", status)
                        });
                    }
                }
                if !self.copy.is_null() {
                    let status = cuda_stream_destroy(self.copy);
                    self.copy = ptr::null_mut();
                    if status != SUCCESS {
                        let _ = first_error.get_or_insert_with(|| {
                            GpuError::from_status("cudaStreamDestroy", status)
                        });
                    }
                }
                if !self.compute.is_null() {
                    let status = cuda_stream_destroy(self.compute);
                    self.compute = ptr::null_mut();
                    if status != SUCCESS {
                        let _ = first_error.get_or_insert_with(|| {
                            GpuError::from_status("cudaStreamDestroy", status)
                        });
                    }
                }
                if !self.arena.is_null() {
                    if free_arena {
                        let status = cuda_free(self.arena);
                        self.arena = ptr::null_mut();
                        if status != SUCCESS {
                            let _ = first_error
                                .get_or_insert_with(|| GpuError::from_status("cudaFree", status));
                        }
                    } else {
                        self.arena = ptr::null_mut();
                    }
                }
            }
        }
        if let Some(error) = first_error {
            self.record_fault(error.clone());
            return Err(error);
        }
        if active {
            let error = GpuError::Busy {
                ordinal: self.ordinal as usize,
            };
            self.record_fault(error.clone());
            return Err(error);
        }
        Ok(())
    }
}

impl Drop for DeviceInner {
    fn drop(&mut self) {
        let _ = self.release_resources();
    }
}

/// `build.rs` emits sm_89, sm_100, and sm_120 cubins plus compute_100 and
/// compute_120 PTX, so a device runs this build's kernels at 8.9, 10.x, or 12.x.
fn check_capability(major: u32, minor: u32) -> Result<(), GpuError> {
    if crate::capability::supports_compiled_target(major, minor) {
        Ok(())
    } else {
        Err(GpuError::Capability { major, minor })
    }
}

fn device_attribute(ordinal: c_int, attribute: c_int) -> Result<u32, GpuError> {
    let mut value = 0;
    // SAFETY: the attribute writes one int for this selected device.
    setup("cudaDeviceGetAttribute", unsafe {
        cuda_device_get_attribute(&raw mut value, attribute, ordinal)
    })
    .map(|()| value as u32)
}

pub(crate) fn compute_capability(ordinal: c_int) -> Result<(u32, u32), GpuError> {
    Ok((
        device_attribute(ordinal, DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR)?,
        device_attribute(ordinal, DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR)?,
    ))
}

fn stream_priorities() -> Result<(c_int, c_int), GpuError> {
    let mut least = 0;
    let mut greatest = 0;
    // SAFETY: both out pointers are writable on the selected device.
    setup("cudaDeviceGetStreamPriorityRange", unsafe {
        cuda_device_get_stream_priority_range(&raw mut least, &raw mut greatest)
    })?;
    Ok((least, greatest))
}

fn setup(call: &'static str, status: Status) -> Result<(), GpuError> {
    if status == SUCCESS {
        Ok(())
    } else {
        Err(GpuError::from_status(call, status))
    }
}

#[cfg(test)]
mod capability_tests {
    use super::{check_capability, GpuError};

    // keep: (a) only compute capabilities with a compiled kernel image pass setup
    #[test]
    fn capability_matches_compiled_targets() {
        for (major, minor) in [(8, 9), (10, 0), (10, 1), (12, 0), (12, 1)] {
            assert_eq!(check_capability(major, minor), Ok(()));
        }
        for (major, minor) in [(8, 6), (8, 7), (9, 0), (11, 0), (13, 0)] {
            let refusal = Err(GpuError::Capability { major, minor });
            assert_eq!(check_capability(major, minor), refusal);
        }
    }
}

#[cfg(all(test, not(feature = "cuda")))]
mod tests {
    use super::{
        fits, upload_slab_bytes, upload_slot_bytes, whir_transfer_bytes, Device, DeviceHandles,
        GpuError, Shape, PREALLOC_UPLOAD_SLAB_BYTES,
    };

    // keep: (a) featureless builds expose the constructor and report no CUDA device
    #[test]
    fn stub_reports_no_device() {
        let shape = Shape::new(26, 1, Vec::new());
        for ordinal in [0, usize::MAX] {
            assert!(matches!(
                Device::new(ordinal, &shape),
                Err(GpuError::NoDevice(_))
            ));
            assert!(matches!(
                DeviceHandles::for_log_t(ordinal, 26),
                Err(GpuError::NoDevice(_))
            ));
        }
        assert_eq!(PREALLOC_UPLOAD_SLAB_BYTES, 32 << 20);
    }

    // keep: (c) T26 committed WHIR pinned slabs fit within the 64 MiB pre-allocated slabs
    #[test]
    #[expect(clippy::unwrap_used, reason = "T26 committed shape must fit")]
    fn t26_pinned_slabs_fit_within_64_mib_prealloc_slabs() {
        use binary_jolt_pcs::backend::CheckedCommitShape;
        use binary_jolt_verifier::commitment::BitsGeometry;
        use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};

        let mut shape = Shape::new(26, 1, Vec::new());
        shape
            .commit(
                &CheckedCommitShape::trace(
                    BitsGeometry { log_rows: 26 },
                    ParameterSet::trace(5).unwrap(),
                    TraceOpening::Public,
                )
                .unwrap(),
            )
            .unwrap();
        let plan = fits(&shape).unwrap();
        let whir_transfer = whir_transfer_bytes(&plan);
        let [slot0, slot1] = upload_slab_bytes(&plan, whir_transfer).unwrap();
        assert_eq!(PREALLOC_UPLOAD_SLAB_BYTES * 2, 64 << 20);
        assert!(slot0 <= PREALLOC_UPLOAD_SLAB_BYTES);
        assert!(slot1 <= PREALLOC_UPLOAD_SLAB_BYTES);
        assert_eq!(upload_slot_bytes(&plan), 16 << 20);
    }

    // keep: (a) replanning an idle device to a fitting shape keeps allocations and swaps the plan
    #[test]
    #[expect(clippy::unwrap_used, reason = "emulated setup and replan must succeed")]
    fn replan_reuses_fitting_buffers_and_rejects_busy() {
        let large = Shape::new(10, 4, Vec::new());
        let small = Shape::new(8, 2, Vec::new());
        let device = Device::emulated(&large).unwrap();
        let ctx = device.begin().unwrap();
        let busy = device.replan(&small).unwrap_err();
        assert!(matches!(busy, GpuError::Busy { ordinal: 0 }));
        drop(ctx);

        let device = Device::emulated(&large).unwrap();
        let initial_cap = device.inner.arena_capacity;
        let initial_hosts = device.inner.uploads.each_ref().map(|slot| slot.host);
        let old_id = device.plan().id;
        let replanned = device.replan(&small).unwrap();
        assert_ne!(replanned.plan().id, old_id);
        assert_eq!(replanned.inner.arena_capacity, initial_cap);
        assert_eq!(
            replanned.inner.uploads.each_ref().map(|slot| slot.host),
            initial_hosts
        );
        assert!(replanned.plan().bytes() <= initial_cap as u64);
        let _ctx = replanned.begin().unwrap();
    }

    // keep: (b) teardown withholds arena and slabs when unfenced and latches a typed fault
    #[test]
    #[expect(clippy::unwrap_used, reason = "test shape plan must succeed")]
    fn release_withholds_arena_and_slabs_when_unfenced() {
        use super::{ffi, fits, release_free_policy, DeviceInner, UploadSlot};
        use std::ffi::c_void;
        use std::ptr::NonNull;
        use std::sync::atomic::Ordering;

        assert_eq!(release_free_policy(false, true, true), (true, true));
        assert_eq!(release_free_policy(false, true, false), (true, false));
        assert_eq!(release_free_policy(true, true, true), (false, false));
        assert_eq!(release_free_policy(false, false, true), (false, false));

        struct EmulationGuard;
        impl Drop for EmulationGuard {
            fn drop(&mut self) {
                ffi::emulation::disable();
            }
        }

        let _guard = EmulationGuard;
        let shape = Shape::new(8, 2, Vec::new());
        let fake = || NonNull::<c_void>::dangling().as_ptr();
        let mut device = DeviceInner::empty(0, 0, fits(&shape).unwrap());
        device.active.store(true, Ordering::Release);
        device.arena = fake();
        device.compute = fake();
        device.copy = fake();
        device.before_copy = fake();
        device.uploads = [
            UploadSlot {
                host: fake(),
                done: fake(),
            },
            UploadSlot {
                host: fake(),
                done: fake(),
            },
        ];

        ffi::emulation::enable();
        let outcome = device.release_resources();
        // Only cudaSetDevice, 3x cudaEventDestroy, and 2x cudaStreamDestroy run;
        // both pinned upload slabs and the device arena are withheld.
        assert_eq!(ffi::emulation::calls(), Some(6));
        assert!(matches!(outcome, Err(GpuError::Busy { ordinal: 0 })));
        assert!(matches!(
            device.fault(),
            Some(GpuError::Busy { ordinal: 0 })
        ));
    }
}
