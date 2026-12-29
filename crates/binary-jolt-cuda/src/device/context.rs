//! Proof-scoped region leases and CUDA submission ordering.

#[cfg(feature = "cuda")]
mod ingress;
mod transfer;
mod upload;

use std::any::TypeId;
use std::ffi::c_void;
use std::mem::{size_of, MaybeUninit};
use std::ops::Range;
use std::ptr;
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError, Weak};

use jolt_field::F128;

use crate::device::error::{CudaFault, GpuError, OpError};
#[cfg(feature = "cuda")]
use crate::device::ffi::MEMCPY_DEVICE_TO_DEVICE;
use crate::device::ffi::{
    cuda_event_record, cuda_event_synchronize, cuda_graph_exec_destroy, cuda_graph_launch,
    cuda_memcpy, cuda_memcpy_async, cuda_memset_async, cuda_set_device, cuda_stream_synchronize,
    cuda_stream_wait_event, Handle, Status, ERROR_NO_DEVICE, MEMCPY_DEVICE_TO_HOST,
    MEMCPY_HOST_TO_DEVICE, SUCCESS,
};
use crate::device::plan::{Placement, TableId, WhirReadbackOracle, SCRATCH_PARTIALS};
use crate::device::table::{byte_len, bytes_of, DeviceCopy, DeviceTable};
use crate::device::telemetry;
use crate::device::whir::WhirWorkspace;
use crate::device::DeviceInner;

pub(in crate::device) use upload::STAGE_CHUNK_BYTES;

#[derive(Clone, Debug)]
pub struct ProofContext {
    inner: Arc<ContextInner>,
}

#[derive(Debug)]
struct ContextInner {
    device: Arc<DeviceInner>,
    state: Arc<Mutex<Submission>>,
    whir: Arc<WhirWorkspace>,
}

/// Upper bound on deferred graph executables held before forcing a compute
/// sync and flush, bounding out-of-arena driver memory across long sessions.
const MAX_DEFERRED_GRAPHS: usize = 64;

/// Upper bound on cached graph executables kept per live device arena.
const MAX_CACHED_GRAPHS: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CachedStep {
    Interpret(Option<u32>),
    Grind(u32),
    DenseRound,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct GraphCacheKey {
    pub(crate) commands_addr: usize,
    pub(crate) data_addr: usize,
    pub(crate) round_at: u32,
    pub(crate) multiprocessors: u32,
    pub(crate) spans: Vec<(u32, u32, CachedStep)>,
    pub(crate) dense: Option<(u64, [usize; 7])>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DeviceOwner {
    ordinal: i32,
    device_addr: usize,
    arena_addr: usize,
    compute_addr: usize,
    copy_addr: usize,
    before_copy_addr: usize,
    #[cfg(feature = "cuda")]
    arena_generation: u64,
}

impl DeviceOwner {
    fn of(device: &DeviceInner) -> Self {
        Self {
            ordinal: device.ordinal,
            device_addr: ptr::from_ref(device).addr(),
            arena_addr: device.arena.addr(),
            compute_addr: device.compute.addr(),
            copy_addr: device.copy.addr(),
            before_copy_addr: device.before_copy.addr(),
            #[cfg(feature = "cuda")]
            arena_generation: device.arena_generation(),
        }
    }

    // Two simultaneously live devices on the same ordinal cannot share a live
    // `DeviceInner` allocation or any non-null CUDA handle; a mismatch with any
    // shared address proves the older bucket is either an idle replaced arena
    // or a previously released device.
    fn conflicts_live_resource(&self, other: &Self) -> bool {
        self.ordinal == other.ordinal
            && (self.device_addr == other.device_addr
                || (self.arena_addr != 0 && self.arena_addr == other.arena_addr)
                || (self.compute_addr != 0 && self.compute_addr == other.compute_addr)
                || (self.copy_addr != 0 && self.copy_addr == other.copy_addr)
                || (self.before_copy_addr != 0 && self.before_copy_addr == other.before_copy_addr))
    }
}

struct CachedGraph {
    key: GraphCacheKey,
    exec: usize,
    captured_launches: u64,
}

struct DeviceGraphBucket {
    owner: DeviceOwner,
    entries: Vec<CachedGraph>,
}

static GRAPH_CACHE: OnceLock<Mutex<Vec<DeviceGraphBucket>>> = OnceLock::new();

fn graph_cache() -> MutexGuard<'static, Vec<DeviceGraphBucket>> {
    lock(GRAPH_CACHE.get_or_init(|| Mutex::new(Vec::new())))
}

fn purge_graphs(ordinal: i32, mut should_drop: impl FnMut(&DeviceOwner) -> bool) {
    let mut retired = Vec::new();
    graph_cache().retain_mut(|bucket| {
        if should_drop(&bucket.owner) {
            retired.extend(bucket.entries.drain(..).map(|entry| entry.exec));
            false
        } else {
            true
        }
    });
    if retired.is_empty() {
        return;
    }
    // SAFETY: caller proved every handle in `retired` belongs to `ordinal` and
    // is idle (either arena replaced while idle or device streams drained).
    unsafe {
        if cuda_set_device(ordinal) == SUCCESS {
            for exec in retired {
                let _ = cuda_graph_exec_destroy(ptr::with_exposed_provenance_mut(exec));
            }
        }
    }
}

#[derive(Debug)]
struct Submission {
    uses: Vec<RegionUse>,
    fault: Option<CudaFault>,
    compute_tail: u64,
    compute_complete: u64,
    copy_tail: u64,
    copy_complete: u64,
    copy_unfenced: bool,
    compute_waited_copy: u64,
    copy_waited_compute: u64,
    slots: [u64; 2],
    whir_staged: usize,
    whir_readbacks: [WhirReadbackSlot; 3],
    whir_readbacks_pending: bool,
    pending_graphs: Vec<usize>,
}

#[derive(Clone, Copy, Debug, Default)]
struct WhirReadbackSlot {
    used: usize,
    live: usize,
}

pub(super) struct WhirReadback {
    ctx: ProofContext,
    oracle: WhirReadbackOracle,
    range: Range<usize>,
}

impl Drop for WhirReadback {
    fn drop(&mut self) {
        let mut state = lock(&self.ctx.inner.state);
        let slot = &mut state.whir_readbacks[self.oracle as usize];
        slot.live -= 1;
        if slot.live == 0 {
            // The next oracle queues its writes on the same compute stream.
            slot.used = 0;
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct RegionUse {
    leased: bool,
    compute: u64,
    copy: Option<Transfer>,
}

#[derive(Clone, Copy, Debug)]
struct Transfer {
    serial: u64,
    slot: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct RegionLease(Arc<Claim>);

#[derive(Debug)]
struct Claim {
    state: Arc<Mutex<Submission>>,
    index: usize,
    address: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct LeaseToken(Weak<Claim>);

impl LeaseToken {
    pub(crate) fn matches(&self, other: &RegionLease) -> bool {
        self.0
            .upgrade()
            .is_some_and(|claim| Arc::ptr_eq(&claim, &other.0))
    }
}

impl RegionLease {
    pub(crate) fn same_claim(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    pub(crate) fn token(&self) -> LeaseToken {
        LeaseToken(Arc::downgrade(&self.0))
    }

    fn claim(
        state: &Arc<Mutex<Submission>>,
        locked: &mut Submission,
        index: usize,
        placement: &Placement,
        address: usize,
    ) -> Result<Self, OpError> {
        locked.available(index, placement)?;
        locked.uses[index].leased = true;
        Ok(Self(Arc::new(Claim {
            state: Arc::clone(state),
            index,
            address,
        })))
    }

    pub(crate) fn address(&self) -> usize {
        self.0.address
    }

    fn index(&self) -> usize {
        self.0.index
    }
}

impl Drop for Claim {
    fn drop(&mut self) {
        lock(&self.state).uses[self.index].leased = false;
    }
}

/// The region of `table`, which a host copy is about to write. A read-only
/// table is refused as taken: the handle that sealed it relies on its contents.
fn writable_index<T>(table: &DeviceTable<T>) -> Result<usize, OpError> {
    let index = table.lease.index();
    if table.is_read_only() {
        return Err(OpError::Taken { index });
    }
    Ok(index)
}

pub(crate) fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    // All mutations under these locks are runtime-owned. Preserve the stream
    // history if a host thread panics while unwinding a lease or staging guard.
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Submission {
    fn new(regions: usize) -> Self {
        Self {
            uses: vec![RegionUse::default(); regions],
            fault: None,
            compute_tail: 0,
            compute_complete: 0,
            copy_tail: 0,
            copy_complete: 0,
            copy_unfenced: false,
            compute_waited_copy: 0,
            copy_waited_compute: 0,
            slots: [0; 2],
            whir_staged: 0,
            whir_readbacks: [WhirReadbackSlot::default(); 3],
            whir_readbacks_pending: false,
            pending_graphs: Vec::new(),
        }
    }

    fn available(&self, index: usize, placement: &Placement) -> Result<(), OpError> {
        if self.uses[index].leased {
            return Err(OpError::Taken { index });
        }
        if let Some(&live) = placement
            .shares
            .iter()
            .find(|&&other| self.uses[other].leased)
        {
            return Err(OpError::Overlap { index, live });
        }
        Ok(())
    }

    fn prior_uses<'a>(
        &'a self,
        index: usize,
        placement: &'a Placement,
    ) -> impl Iterator<Item = RegionUse> + 'a {
        std::iter::once(index)
            .chain(placement.shares.iter().copied())
            .map(|slot| self.uses[slot])
    }

    fn copy_dependency(
        &self,
        indices: impl Iterator<Item = usize>,
        tables: &[Placement],
    ) -> Option<Transfer> {
        let ordered = self.copy_complete.max(self.compute_waited_copy);
        indices
            .flat_map(|index| self.prior_uses(index, &tables[index]))
            .filter_map(|access| access.copy)
            .filter(|copy| copy.serial > ordered)
            .max_by_key(|copy| copy.serial)
    }

    fn healthy(&self) -> Result<(), GpuError> {
        match &self.fault {
            Some(fault) => Err(GpuError::Device(fault.clone())),
            None => Ok(()),
        }
    }

    fn check(&mut self, call: &'static str, status: Status) -> Result<(), GpuError> {
        if status == SUCCESS {
            return Ok(());
        }
        super::telemetry::submitted_error();
        let fault = self
            .fault
            .get_or_insert_with(|| CudaFault::new(call, status));
        Err(GpuError::Device(fault.clone()))
    }

    /// Enqueues an async H2D copy from pinned upload `slot` to `dest` on
    /// `device.copy` and records `uploads[slot].done`. Advances `copy_tail` and
    /// `slots[slot]` immediately after `cudaMemcpyAsync` succeeds so a failing
    /// `cudaEventRecord` or copy-stream drain quarantines the upload slots.
    ///
    /// # Safety
    /// `dest` must span `bytes` writable device bytes and the caller must hold
    /// `device.upload_next` after waiting for `slot`'s prior DMA.
    unsafe fn enqueue_copy_slot(
        &mut self,
        device: &DeviceInner,
        slot: usize,
        dest: Handle,
        bytes: usize,
    ) -> Result<Transfer, GpuError> {
        let serial = self.copy_tail.checked_add(1).ok_or(OpError::Sequence)?;
        let buffer = &device.uploads[slot];
        // SAFETY: forwarded from the caller.
        let status = unsafe {
            cuda_memcpy_async(dest, buffer.host, bytes, MEMCPY_HOST_TO_DEVICE, device.copy)
        };
        self.check("cudaMemcpyAsync", status)?;
        self.copy_tail = serial;
        self.slots[slot] = serial;
        // SAFETY: the slot's event belongs to this device's copy stream.
        let status = unsafe { cuda_event_record(buffer.done, device.copy) };
        if let Err(error) = self.check("cudaEventRecord", status) {
            self.copy_unfenced = true;
            return Err(error);
        }
        Ok(Transfer { serial, slot })
    }

    /// Zeroes `bytes` at `dest` on `device.copy` and records `uploads[slot].done`.
    ///
    /// # Safety
    /// `dest` must span `bytes` writable device bytes and the caller must hold
    /// `device.upload_next`.
    unsafe fn enqueue_copy_zero(
        &mut self,
        device: &DeviceInner,
        dest: Handle,
        bytes: usize,
        slot: usize,
    ) -> Result<Transfer, GpuError> {
        let serial = self.copy_tail.checked_add(1).ok_or(OpError::Sequence)?;
        // SAFETY: forwarded from the caller.
        let status = unsafe { cuda_memset_async(dest, 0, bytes, device.copy) };
        self.check("cudaMemsetAsync", status)?;
        self.copy_tail = serial;
        self.slots[slot] = serial;
        // SAFETY: the slot's event belongs to this device's copy stream.
        let status = unsafe { cuda_event_record(device.uploads[slot].done, device.copy) };
        if let Err(error) = self.check("cudaEventRecord", status) {
            self.copy_unfenced = true;
            return Err(error);
        }
        Ok(Transfer { serial, slot })
    }

    /// Replicates a `seed_bytes` prefix at `base` across `total_bytes` on
    /// `device.copy` by non-overlapping power-of-two D2D doubling, then records
    /// `uploads[slot].done`.
    ///
    /// # Safety
    /// `base..base + total_bytes` must lie inside the device arena, its first
    /// `seed_bytes` must already be queued on `device.copy`, and the caller must
    /// hold `device.upload_next`.
    #[cfg(feature = "cuda")]
    unsafe fn enqueue_copy_d2d_repeat(
        &mut self,
        device: &DeviceInner,
        base: Handle,
        seed_bytes: usize,
        total_bytes: usize,
        slot: usize,
    ) -> Result<Transfer, GpuError> {
        let mut filled = seed_bytes;
        let mut last_serial = None;
        while filled < total_bytes {
            let Some(serial) = self.copy_tail.checked_add(1) else {
                if last_serial.is_some() {
                    self.copy_unfenced = true;
                }
                return Err(OpError::Sequence.into());
            };
            let step = filled.min(total_bytes - filled);
            // SAFETY: `[base..base + step)` and `[base + filled..base + filled + step)`
            // are disjoint inside the validated arena span and ordered on `device.copy`.
            let status = unsafe {
                cuda_memcpy_async(
                    base.wrapping_byte_add(filled),
                    base,
                    step,
                    MEMCPY_DEVICE_TO_DEVICE,
                    device.copy,
                )
            };
            if let Err(error) = self.check("cudaMemcpyAsync", status) {
                if last_serial.is_some() {
                    self.copy_unfenced = true;
                }
                return Err(error);
            }
            self.copy_tail = serial;
            last_serial = Some(serial);
            filled += step;
        }
        let serial = if let Some(serial) = last_serial {
            serial
        } else {
            let serial = self.copy_tail.checked_add(1).ok_or(OpError::Sequence)?;
            self.copy_tail = serial;
            serial
        };
        self.slots[slot] = serial;
        // SAFETY: the slot's event belongs to this device's copy stream.
        let status = unsafe { cuda_event_record(device.uploads[slot].done, device.copy) };
        if let Err(error) = self.check("cudaEventRecord", status) {
            self.copy_unfenced = true;
            return Err(error);
        }
        Ok(Transfer { serial, slot })
    }

    fn copy_drained(&self) -> bool {
        !self.copy_unfenced && self.copy_complete == self.copy_tail
    }

    fn order_copy_after_compute(
        &mut self,
        device: &DeviceInner,
        prior_compute: u64,
    ) -> Result<(), GpuError> {
        if prior_compute > self.copy_waited_compute {
            // SAFETY: both streams and the handoff event belong to this device.
            let status = unsafe { cuda_event_record(device.before_copy, device.compute) };
            self.check("cudaEventRecord", status)?;
            // SAFETY: this wait captures the event recording above.
            let status = unsafe { cuda_stream_wait_event(device.copy, device.before_copy, 0) };
            self.check("cudaStreamWaitEvent", status)?;
            self.copy_waited_compute = self.compute_tail;
        }
        Ok(())
    }

    fn compute_drained(&self) -> bool {
        self.compute_complete == self.compute_tail
            && !self.copy_unfenced
            && self.compute_waited_copy <= self.copy_complete
            && self.whir_staged == 0
            && !self.whir_readbacks_pending
    }

    fn sync_compute(&mut self, device: &DeviceInner) -> Result<(), GpuError> {
        // SAFETY: a context owns this stream until it has drained.
        self.check("cudaStreamSynchronize", unsafe {
            cuda_stream_synchronize(device.compute)
        })?;
        self.whir_staged = 0;
        self.whir_readbacks_pending = false;
        self.compute_complete = self.compute_tail;
        self.copy_complete = self.copy_complete.max(self.compute_waited_copy);
        Ok(())
    }

    fn sync_compute_if_needed(&mut self, device: &DeviceInner) -> Result<(), GpuError> {
        if self.compute_drained() {
            Ok(())
        } else {
            self.sync_compute(device)
        }
    }

    fn whir_staging(&mut self, device: &DeviceInner, bytes: usize) -> Result<Handle, GpuError> {
        if bytes > device.whir_transfer_bytes - self.whir_staged {
            self.sync_compute(device)?;
        }
        let staging = device.whir_transfer().wrapping_byte_add(self.whir_staged);
        self.whir_staged += bytes;
        Ok(staging)
    }
}

impl<T: DeviceCopy> DeviceTable<T> {
    pub(crate) fn read_prefix(&self, len: usize) -> Result<Vec<T>, GpuError> {
        if len > self.len() {
            return Err(OpError::Capacity {
                needed: len,
                capacity: self.len(),
            }
            .into());
        }
        Self::new(self.ctx.clone(), self.lease.clone(), len)
            .into_read_only()
            .to_host()
    }
}

impl ProofContext {
    pub(crate) fn arena_capacity(&self) -> u64 {
        self.device().arena_capacity as u64
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn device_inner(&self) -> Arc<DeviceInner> {
        Arc::clone(&self.inner.device)
    }

    /// Records the post-reduce event on `device.compute` so an asynchronous
    /// cross-chunk ingress copy may enter the arena tail once `REDUCE_CYCLES` finishes.
    #[cfg(feature = "cuda")]
    pub(crate) fn record_after_reduce(&self) -> Result<(), GpuError> {
        self.selected(|device, state| {
            if device.staging.after_reduce.is_null() {
                return Ok(());
            }
            // SAFETY: `after_reduce` and `compute` belong to the selected device.
            let status = unsafe { cuda_event_record(device.staging.after_reduce, device.compute) };
            state.check("cudaEventRecord", status)
        })
    }

    pub(crate) fn new(device: Arc<DeviceInner>) -> Result<Self, GpuError> {
        device.check_healthy()?;
        if device
            .active
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return Err(GpuError::Busy {
                ordinal: device.ordinal as usize,
            });
        }
        let owner = DeviceOwner::of(&device);
        purge_graphs(owner.ordinal, |candidate| {
            *candidate != owner && candidate.conflicts_live_resource(&owner)
        });
        let ctx = Self {
            inner: Arc::new(ContextInner {
                state: Arc::new(Mutex::new(Submission::new(device.plan.tables.len()))),
                whir: Arc::default(),
                device,
            }),
        };
        ctx.selected(|device, state| {
            // SAFETY: the plan reserves the counter immediately after the
            // F128 partials, and this context has exclusive use of the arena.
            let status = unsafe {
                let counter = device.arena.wrapping_add(SCRATCH_PARTIALS as usize * 16);
                cuda_memset_async(counter, 0, size_of::<u32>(), device.compute)
            };
            state.check("cudaMemsetAsync", status)?;
            state.compute_tail = 1;
            Ok(())
        })?;
        Ok(ctx)
    }

    fn claim<T>(
        &self,
        state: &mut Submission,
        index: usize,
        placement: &Placement,
        len: usize,
    ) -> Result<DeviceTable<T>, GpuError> {
        if len > placement.len {
            return Err(OpError::Capacity {
                needed: len,
                capacity: placement.len,
            }
            .into());
        }
        let address = usize::try_from(placement.offset)
            .ok()
            .and_then(|offset| self.device().arena.addr().checked_add(offset))
            .ok_or(OpError::Address)?;
        let lease = RegionLease::claim(&self.inner.state, state, index, placement, address)?;
        Ok(DeviceTable::new(self.clone(), lease, len))
    }

    pub(crate) fn reserve<T: DeviceCopy>(
        &self,
        id: TableId<T>,
        len: usize,
    ) -> Result<DeviceTable<T>, GpuError> {
        let plan = &self.device().plan;
        if id.plan != plan.id {
            return Err(OpError::ForeignTable.into());
        }
        let placement = plan.tables.get(id.index).ok_or(OpError::ForeignTable)?;
        let mut state = lock(&self.inner.state);
        state.healthy()?;
        self.claim(&mut state, id.index, placement, len)
    }

    pub(crate) fn zero_table<T: DeviceCopy>(&self, table: &DeviceTable<T>) -> Result<(), GpuError> {
        if !self.same_context(&table.ctx) {
            return Err(OpError::ForeignTable.into());
        }
        let index = writable_index(table)?;
        let bytes = byte_len::<T>(table.len())?;
        if bytes == 0 {
            return Ok(());
        }
        self.selected(|device, state| {
            let serial = state.compute_tail.checked_add(1).ok_or(OpError::Sequence)?;
            self.wait_for_copy(state, std::iter::once(index))?;
            // SAFETY: `table` is a live writable lease in `device.arena` covering `bytes`.
            let status = unsafe { cuda_memset_async(table.device_mut(), 0, bytes, device.compute) };
            state.check("cudaMemsetAsync", status)?;
            state.compute_tail = serial;
            state.uses[index].compute = serial;
            Ok(())
        })
    }

    pub(crate) fn reserve_adoption<T: 'static>(
        &self,
        len: usize,
    ) -> Result<DeviceTable<T>, GpuError> {
        let mut state = lock(&self.inner.state);
        state.healthy()?;
        let (index, placement) = self
            .device()
            .plan
            .tables
            .iter()
            .enumerate()
            .filter(|(index, placement)| {
                placement.adoption == Some(TypeId::of::<T>())
                    && len <= placement.len
                    && state.available(*index, placement).is_ok()
            })
            .min_by_key(|(_, placement)| placement.len)
            .ok_or(OpError::AdoptionUnavailable {
                len,
                element: size_of::<T>(),
            })?;
        self.claim(&mut state, index, placement, len)
    }

    pub(crate) fn device(&self) -> &DeviceInner {
        &self.inner.device
    }

    pub(crate) fn whir_workspace(&self) -> &Arc<WhirWorkspace> {
        &self.inner.whir
    }

    pub(crate) fn same_context(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.inner, &other.inner)
    }

    pub(crate) fn same_ordinal(&self, other: &Self) -> bool {
        self.device().ordinal == other.device().ordinal
    }

    pub(crate) fn compute_tail(&self) -> u64 {
        lock(&self.inner.state).compute_tail
    }

    /// Synchronizes `compute` before releasing a borrowed device table, even
    /// when a fault is already latched. `Some(serial)` skips the wait only
    /// once `compute_complete >= serial`; `None` synchronizes unconditionally
    /// after a partial launch failure that did not advance `compute_tail`.
    pub(crate) fn wait_compute(&self, serial: Option<u64>) -> bool {
        let mut state = lock(&self.inner.state);
        if serial.is_some_and(|target| state.compute_complete >= target) {
            return false;
        }
        let device = self.device();
        // SAFETY: the non-default compute stream belongs to this device even
        // when a prior fault is latched or device selection reports one.
        let _ = state.check("cudaSetDevice", unsafe { cuda_set_device(device.ordinal) });
        let _ = state.sync_compute(device);
        true
    }

    pub(crate) fn scratch(&self) -> Handle {
        self.device().arena
    }

    pub(super) fn arena_address(&self, offset: u64, bytes: usize) -> Result<Handle, GpuError> {
        let end = offset.checked_add(bytes as u64).ok_or(OpError::Address)?;
        if end > self.device().plan.bytes() {
            return Err(OpError::Address.into());
        }
        let offset = usize::try_from(offset).map_err(|_| OpError::Address)?;
        Ok(self.device().arena.wrapping_byte_add(offset))
    }

    pub(crate) fn try_launch_cached_graph(
        &self,
        key: &GraphCacheKey,
        stream: Handle,
    ) -> Option<Status> {
        let owner = DeviceOwner::of(self.device());
        let mut cache = graph_cache();
        let bucket = cache.iter_mut().find(|bucket| bucket.owner == owner)?;
        let pos = bucket.entries.iter().position(|entry| entry.key == *key)?;
        let entry = bucket.entries.remove(pos);
        let exec: Handle = ptr::with_exposed_provenance_mut(entry.exec);
        let captured_launches = entry.captured_launches;
        bucket.entries.push(entry);
        #[cfg(all(feature = "test-utils", feature = "cuda"))]
        super::ffi::vram::mark("reuse", stream.addr(), exec.addr(), 0);
        // SAFETY: holding `cache` keeps `exec` alive in this device's bucket
        // through `cudaGraphLaunch`; caller holds exclusive stream submission.
        let status = unsafe { cuda_graph_launch(exec, stream) };
        if status == SUCCESS {
            telemetry::graph_executed(captured_launches);
        }
        Some(status)
    }

    pub(crate) fn store_cached_graph(
        &self,
        key: GraphCacheKey,
        exec: Handle,
        captured_launches: u64,
    ) -> Option<Handle> {
        let owner = DeviceOwner::of(self.device());
        let mut cache = graph_cache();
        let pos = if let Some(pos) = cache.iter().position(|bucket| bucket.owner == owner) {
            pos
        } else {
            cache.push(DeviceGraphBucket {
                owner,
                entries: Vec::new(),
            });
            cache.len() - 1
        };
        let entries = &mut cache[pos].entries;
        let evicted_pos = entries
            .iter()
            .position(|entry| entry.key == key)
            .or_else(|| (entries.len() >= MAX_CACHED_GRAPHS).then_some(0));
        let evicted =
            evicted_pos.map(|pos| ptr::with_exposed_provenance_mut(entries.remove(pos).exec));
        entries.push(CachedGraph {
            key,
            exec: exec.expose_provenance(),
            captured_launches,
        });
        evicted
    }

    pub(crate) fn destroy_graph(&self, graph: Handle) {
        let mut state = lock(&self.inner.state);
        state.pending_graphs.push(graph.addr());
        if state.pending_graphs.len() >= MAX_DEFERRED_GRAPHS {
            self.inner.flush_graphs_locked(&mut state, true);
        }
    }

    fn selected<T>(
        &self,
        f: impl FnOnce(&DeviceInner, &mut Submission) -> Result<T, GpuError>,
    ) -> Result<T, GpuError> {
        let mut state = lock(&self.inner.state);
        state.healthy()?;
        let device = self.device();
        device.check_healthy()?;
        // SAFETY: the runtime uses the ordinal associated with the arena and streams.
        let result = state
            .check("cudaSetDevice", unsafe { cuda_set_device(device.ordinal) })
            .and_then(|()| f(device, &mut state));
        if let Some(fault) = &state.fault {
            device.record_fault(GpuError::Device(fault.clone()));
        }
        result
    }

    fn wait_for_copy(
        &self,
        state: &mut Submission,
        indices: impl Iterator<Item = usize>,
    ) -> Result<(), GpuError> {
        if let Some(copy) = state.copy_dependency(indices, &self.device().plan.tables) {
            // SAFETY: the event denotes this transfer generation. Slot reuse
            // first synchronizes the preceding generation and advances copy_complete.
            let status = unsafe {
                cuda_stream_wait_event(
                    self.device().compute,
                    self.device().uploads[copy.slot].done,
                    0,
                )
            };
            state.check("cudaStreamWaitEvent", status)?;
            state.compute_waited_copy = state.compute_waited_copy.max(copy.serial);
        }

        Ok(())
    }

    pub(crate) fn launch<'a>(
        &self,
        call: &'static str,
        tables: impl Iterator<Item = &'a DeviceTable<F128>> + Clone,
        kernel: impl FnOnce(Handle) -> Status,
    ) -> Result<(), GpuError> {
        for table in tables.clone() {
            if !self.same_context(&table.ctx) {
                return Err(OpError::ForeignTable.into());
            }
        }
        self.launch_indices(call, tables.map(|table| table.lease.index()), kernel)
    }

    pub(crate) fn launch_leases<'a>(
        &self,
        call: &'static str,
        leases: impl Iterator<Item = &'a RegionLease> + Clone,
        kernel: impl FnOnce(Handle) -> Status,
    ) -> Result<(), GpuError> {
        for lease in leases.clone() {
            if !Arc::ptr_eq(&lease.0.state, &self.inner.state) {
                return Err(OpError::ForeignTable.into());
            }
        }
        self.launch_indices(call, leases.map(RegionLease::index), kernel)
    }

    fn launch_indices(
        &self,
        call: &'static str,
        indices: impl Iterator<Item = usize> + Clone,
        kernel: impl FnOnce(Handle) -> Status,
    ) -> Result<(), GpuError> {
        self.selected(|device, state| {
            let serial = state.compute_tail.checked_add(1).ok_or(OpError::Sequence)?;
            self.wait_for_copy(state, indices.clone())?;
            state.check(call, kernel(device.compute))?;
            state.compute_tail = serial;
            for index in indices {
                state.uses[index].compute = serial;
            }
            Ok(())
        })
    }

    pub(crate) fn wait_for_slot(&self, slot: usize) -> Result<(), GpuError> {
        let serial = {
            let state = lock(&self.inner.state);
            state.healthy()?;
            let serial = state.slots[slot];
            if serial <= state.copy_complete {
                return Ok(());
            }
            serial
        };
        let device = self.device();
        // SAFETY: select the device associated with the slot event on this thread.
        let status = unsafe { cuda_set_device(device.ordinal) };
        if status != SUCCESS {
            return lock(&self.inner.state).check("cudaSetDevice", status);
        }
        // SAFETY: the staging guard keeps the event at this generation while
        // the host waits. Compute submissions can proceed during the wait.
        let status = unsafe { cuda_event_synchronize(device.uploads[slot].done) };
        let mut state = lock(&self.inner.state);
        state.check("cudaEventSynchronize", status)?;
        state.copy_complete = state.copy_complete.max(serial);
        state.healthy()
    }

    pub(crate) fn send_slot<T: DeviceCopy>(
        &self,
        slot: usize,
        table: &DeviceTable<T>,
    ) -> Result<(), GpuError> {
        let index = writable_index(table)?;
        let bytes = byte_len::<T>(table.len())?;
        if bytes == 0 {
            return Ok(());
        }
        self.selected(|device, state| {
            let prior_compute = state
                .prior_uses(index, &device.plan.tables[index])
                .map(|access| access.compute)
                .max()
                .unwrap_or(0);
            state.order_copy_after_compute(device, prior_compute)?;
            // SAFETY: the staging token initialized the pinned source and holds
            // the staging mutex. The lease spans the full destination.
            let transfer =
                unsafe { state.enqueue_copy_slot(device, slot, table.device_mut(), bytes)? };
            state.uses[index].copy = Some(transfer);
            Ok(())
        })
    }

    pub(crate) fn write_host<T>(
        &self,
        table: &DeviceTable<T>,
        values: &[T],
    ) -> Result<(), GpuError> {
        self.write_host_at(table, 0, values)
    }

    pub(crate) fn write_host_at<T>(
        &self,
        table: &DeviceTable<T>,
        offset: usize,
        values: &[T],
    ) -> Result<(), GpuError> {
        if !self.same_context(&table.ctx) {
            return Err(OpError::ForeignTable.into());
        }
        let needed = offset.checked_add(values.len()).ok_or(OpError::Address)?;
        if needed > table.len() {
            return Err(OpError::Capacity {
                needed,
                capacity: table.len(),
            }
            .into());
        }
        let index = writable_index(table)?;
        let bytes = byte_len::<T>(values.len())?;
        if bytes == 0 {
            return lock(&self.inner.state).healthy();
        }
        let dest = table.device_mut().wrapping_byte_add(byte_len::<T>(offset)?);
        let device = self.device();
        if bytes <= device.whir_transfer_bytes && !device.uploads[0].host.is_null() {
            return self.selected(|device, state| {
                let serial = state.compute_tail.checked_add(1).ok_or(OpError::Sequence)?;
                self.wait_for_copy(state, std::iter::once(index))?;
                // SAFETY: `values` spans `bytes` readable bytes and `table` owns
                // `dest..dest + bytes` exclusively while the lease is live.
                unsafe { state.upload_raw(device, dest, values.as_ptr().cast(), bytes)? };
                state.compute_tail = serial;
                state.uses[index].compute = serial;
                Ok(())
            });
        }
        if !device.uploads[0].host.is_null()
            && !device.uploads[1].host.is_null()
            && device.upload_slot_bytes() >= STAGE_CHUNK_BYTES
        {
            let arena_offset = dest
                .addr()
                .checked_sub(device.arena.addr())
                .ok_or(OpError::Address)?;
            let src = values.as_ptr().cast();
            // SAFETY: `values` spans `bytes` readable bytes and `table` owns
            // `dest..dest + bytes` exclusively inside `device.arena`.
            return unsafe { self.stage_raw_table_at(index, arena_offset as u64, src, bytes) };
        }
        self.host_copy(
            index,
            dest,
            values.as_ptr().cast(),
            bytes,
            MEMCPY_HOST_TO_DEVICE,
        )
    }

    pub(crate) fn read_host<T>(
        &self,
        table: &DeviceTable<T>,
        values: &mut [MaybeUninit<T>],
    ) -> Result<(), GpuError> {
        self.host_copy(
            table.lease.index(),
            values.as_mut_ptr().cast(),
            table.device(),
            byte_len::<T>(values.len())?,
            MEMCPY_DEVICE_TO_HOST,
        )
    }

    /// Queues query replies before later writes reuse their device banks. The
    /// separate pinned range stays reserved through other compute fences.
    pub(super) fn defer_whir_download(
        &self,
        oracle: WhirReadbackOracle,
        reads: [(u64, usize); 2],
    ) -> Result<WhirReadback, GpuError> {
        let [a, b] = reads.map(|(offset, words)| {
            let bytes = words
                .checked_mul(size_of::<u64>())
                .ok_or(OpError::Address)?;
            Ok::<_, GpuError>((self.arena_address(offset, bytes)?, bytes))
        });
        let sources = [a?, b?];
        let total = sources[0]
            .1
            .checked_add(sources[1].1)
            .ok_or(OpError::Address)?;
        self.selected(|device, state| {
            let index = oracle as usize;
            let slot = state.whir_readbacks[index];
            let bounds = device.plan.whir_readback_range(oracle);
            let capacity = bounds.len();
            let needed = slot.used.checked_add(total).ok_or(OpError::Address)?;
            if needed > capacity {
                return Err(OpError::WhirReadbackCapacity { needed, capacity }.into());
            }
            let start = bounds.start + slot.used;
            if total != 0 {
                let serial = state.compute_tail.checked_add(1).ok_or(OpError::Sequence)?;
                state.compute_tail = serial;
                state.whir_readbacks_pending = true;
            }
            let mut at = start;
            for (source, bytes) in sources.into_iter().filter(|(_, bytes)| *bytes != 0) {
                // SAFETY: both ranges hold the copy. The compute stream orders
                // prior writes and pending keeps the slab alive on a fault.
                let status = unsafe {
                    cuda_memcpy_async(
                        device.whir_readback().wrapping_byte_add(at),
                        source,
                        bytes,
                        MEMCPY_DEVICE_TO_HOST,
                        device.compute,
                    )
                };
                state.check("cudaMemcpyAsync", status)?;
                at += bytes;
            }
            state.whir_readbacks[index] = WhirReadbackSlot {
                used: needed,
                live: slot.live + 1,
            };
            Ok(WhirReadback {
                ctx: self.clone(),
                oracle,
                range: start..at,
            })
        })
    }

    pub(super) fn collect_whir_downloads(
        &self,
        reads: &[WhirReadback],
    ) -> Result<Vec<Vec<u64>>, GpuError> {
        if reads.is_empty() {
            return Ok(Vec::new());
        }
        self.selected(|device, state| {
            state.sync_compute_if_needed(device)?;
            super::telemetry::whir_query_waits(1);
            reads
                .iter()
                .map(|read| {
                    if !Arc::ptr_eq(&self.inner, &read.ctx.inner) {
                        return Err(OpError::ForeignTable.into());
                    }
                    let bytes = read.range.len();
                    let mut words = vec![0; bytes / size_of::<u64>()];
                    // SAFETY: the fence completed the download and the
                    // submission lock excludes capture or reuse of its bytes.
                    unsafe {
                        ptr::copy_nonoverlapping(
                            device
                                .whir_readback()
                                .wrapping_byte_add(read.range.start)
                                .cast::<u8>(),
                            words.as_mut_ptr().cast::<u8>(),
                            bytes,
                        );
                    }
                    Ok(words)
                })
                .collect()
        })
    }

    pub(super) fn sync_whir_compute(&self) -> Result<(), GpuError> {
        self.selected(|device, state| state.sync_compute_if_needed(device))
    }

    fn host_copy(
        &self,
        index: usize,
        dest: Handle,
        source: *const c_void,
        bytes: usize,
        direction: i32,
    ) -> Result<(), GpuError> {
        if bytes == 0 {
            return lock(&self.inner.state).healthy();
        }
        self.selected(|device, state| {
            self.wait_for_copy(state, std::iter::once(index))?;
            state.sync_compute_if_needed(device)?;
            // SAFETY: the caller's slice and table both span bytes. The stream
            // sync above orders this blocking copy after prior region access.
            let status = unsafe { cuda_memcpy(dest, source, bytes, direction) };
            let result = state.check("cudaMemcpy", status);
            if direction == MEMCPY_HOST_TO_DEVICE {
                // SAFETY: CUDA may return once pageable input is staged. Wait
                // for that DMA before either nonblocking stream can use it.
                let status = unsafe { cuda_stream_synchronize(ptr::null_mut()) };
                result.and(state.check("cudaStreamSynchronize", status))
            } else {
                result
            }
        })
    }

    /// Drains both streams and returns the proof's first CUDA fault.
    pub fn sync(&self) -> Result<(), GpuError> {
        let mut state = lock(&self.inner.state);
        let _ = self.inner.drain_locked(&mut state);
        if let Err(error) = state.healthy() {
            self.inner.device.record_fault(error.clone());
            return Err(error);
        }
        self.inner.device.check_healthy()
    }

    pub(crate) fn finish_cut(self) -> Result<(), GpuError> {
        // Observe the last owner's actual teardown, including deferred graph destruction.
        let device = Arc::clone(&self.inner.device);
        let state = Arc::clone(&self.inner.state);
        drop(self);
        let active = device.active.load(Ordering::Acquire);
        lock(&state).healthy()?;
        device.check_healthy()?;
        if active {
            return Err(GpuError::Busy {
                ordinal: device.ordinal as usize,
            });
        }
        Ok(())
    }

    pub(crate) fn record_worker_fault(&self, error: &GpuError) {
        self.inner.device.record_fault(error.clone());
        let mut state = lock(&self.inner.state);
        if state.fault.is_none() {
            let fault = match error {
                GpuError::Device(fault) | GpuError::NoDevice(fault) => fault.clone(),
                _ => CudaFault::new("workerStreamTeardown", ERROR_NO_DEVICE),
            };
            state.fault = Some(fault);
        }
    }

    pub(crate) fn finish_owned_device(self) -> Result<(), GpuError> {
        let device = Arc::clone(&self.inner.device);
        let owner = DeviceOwner::of(&device);
        let state = Arc::clone(&self.inner.state);
        drop(self);
        let healthy = lock(&state).healthy();
        let ordinal = device.ordinal as usize;
        let mut inner = match Arc::try_unwrap(device) {
            Ok(inner) => inner,
            Err(arc) => {
                healthy?;
                arc.check_healthy()?;
                return Err(GpuError::Busy { ordinal });
            }
        };
        purge_graphs(owner.ordinal, |candidate| *candidate == owner);
        let released = inner.release_resources();
        healthy?;
        released
    }
}

impl ContextInner {
    fn flush_graphs_locked(&self, state: &mut Submission, sync_first: bool) {
        if state.pending_graphs.is_empty() {
            return;
        }
        // SAFETY: pending graph handles belong to this device and are
        // destroyed only after the compute stream that launched them drains.
        unsafe {
            let chosen = cuda_set_device(self.device.ordinal);
            if state.check("cudaSetDevice", chosen).is_err() {
                return;
            }
            if sync_first && state.sync_compute(&self.device).is_err() {
                return;
            }
            let graphs = std::mem::take(&mut state.pending_graphs);
            for addr in graphs {
                let graph = ptr::with_exposed_provenance_mut(addr);
                let _ = state.check("cudaGraphExecDestroy", cuda_graph_exec_destroy(graph));
            }
        }
    }

    // A prior submission fault stays sticky even if both final fences succeed.
    fn drain_locked(&self, state: &mut Submission) -> bool {
        // SAFETY: both non-default stream handles designate this device even
        // if selection itself reports an earlier asynchronous fault.
        unsafe {
            let selected = state.check("cudaSetDevice", cuda_set_device(self.device.ordinal));
            let compute = state.sync_compute(&self.device);
            let copy = if selected.is_ok() && state.fault.is_none() && state.copy_drained() {
                Ok(())
            } else {
                state.check(
                    "cudaStreamSynchronize",
                    cuda_stream_synchronize(self.device.copy),
                )
            };
            if selected.is_ok() && copy.is_ok() {
                state.copy_complete = state.copy_tail;
            } else if state.copy_complete < state.copy_tail {
                state.copy_unfenced = true;
            }
            selected.is_ok() && compute.is_ok() && copy.is_ok()
        }
    }
}

impl Drop for ContextInner {
    fn drop(&mut self) {
        let mut state = lock(&self.state);
        let fenced = self.drain_locked(&mut state);
        self.flush_graphs_locked(&mut state, !fenced);
        if fenced && state.fault.is_some() {
            let owner = DeviceOwner::of(&self.device);
            purge_graphs(owner.ordinal, |candidate| *candidate == owner);
        }
        let whir_idle = state.whir_staged == 0 && !state.whir_readbacks_pending;
        if let Err(error) = state.healthy() {
            self.device.record_fault(error);
        }
        if fenced && whir_idle && state.copy_drained() {
            self.device.active.store(false, Ordering::Release);
        } else {
            self.device.record_fault(GpuError::Busy {
                ordinal: self.device.ordinal as usize,
            });
        }
    }
}

#[cfg(all(test, feature = "test-utils", not(feature = "cuda")))]
mod unsubmitted {
    use super::{Arc, ContextInner, DeviceInner, Mutex, ProofContext, Submission};
    use crate::device::budget::{fits, Refusal};
    use crate::device::Shape;

    impl ProofContext {
        /// A context over an unallocated device plan that leases `shape`'s
        /// regions and submits nothing, for host tests of checks before
        /// submission.
        pub(crate) fn unsubmitted(shape: &Shape) -> Result<Self, Refusal> {
            let device = Arc::new(DeviceInner::empty(0, 0, fits(shape)?));
            Ok(Self {
                inner: Arc::new(ContextInner {
                    state: Arc::new(Mutex::new(Submission::new(device.plan.tables.len()))),
                    whir: Arc::default(),
                    device,
                }),
            })
        }
    }
}

#[cfg(test)]
mod tests;
