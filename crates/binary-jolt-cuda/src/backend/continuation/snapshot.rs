use std::{
    error::Error,
    fmt::{Debug, Formatter, Result as FmtResult},
    sync::{
        atomic::{AtomicBool, AtomicU8, Ordering},
        Arc, Condvar, Mutex, MutexGuard, PoisonError, Weak,
    },
};

use binary_jolt_arith::{LOG_ROW_WORDS, ROW_WORDS, SHEET_COLUMNS};
use binary_jolt_pcs::{backend::CheckedCommitShape, snapshot::Snapshot};
use binary_jolt_prover::{
    continuation::{ChunkingError, ContinuationSnapshots, ResidentSnapshot, SnapshotSlotSide},
    error::BinaryJoltProverError,
    plane::BinaryJoltWitness,
};
use binary_jolt_verifier::{
    commitment::BitsGeometry,
    continuation::Role,
    snapshot::{SnapshotCertificate, SnapshotContext, SnapshotIdentity, SnapshotRequest},
};
use jolt_field::F128;

use crate::backend::CudaSession;
use crate::continuation_plan::SNAPSHOT_SLOTS;
use crate::device::whir::{
    snapshot::{
        resident::{worker_authorization_digest, C2Error},
        ContinuationRows, FoldedSnapshot,
    },
    FoldedWhirError,
};
use crate::device::{
    fits, Device, DeviceTable, EarlyPrebuildSlot, GpuError, ProofContext, Refusal, Shape,
};

/// Role of a live snapshot slot lease inside the three-slot continuation pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum SnapshotSide {
    Incoming = 0,
    Outgoing = 1,
}

impl SnapshotSide {
    fn from_raw(raw: u8) -> Self {
        if raw == Self::Incoming as u8 {
            Self::Incoming
        } else {
            Self::Outgoing
        }
    }
}

/// Exclusive generation-bound identity of one resident continuation snapshot slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SnapshotSlotKey {
    pub execution_id: [u8; 32],
    pub cut: u32,
    pub generation: u64,
    pub physical_slot: usize,
    pub identity: SnapshotIdentity,
}

pub(crate) struct SnapshotRegistry {
    state: Mutex<RegistryState>,
    released: Condvar,
}

impl Default for SnapshotRegistry {
    fn default() -> Self {
        Self {
            state: Mutex::new(RegistryState {
                next_generation: 1,
                live: Vec::new(),
                stream: None,
                retiring: 0,
                cancelled_through: 0,
                next_advice_generation: 1,
                active_advice_generation: 0,
                cancelled_advice_through: 0,
            }),
            released: Condvar::new(),
        }
    }
}

struct LiveLease {
    key: SnapshotSlotKey,
    side: SnapshotSide,
    lease: Weak<SnapshotLease>,
}

enum StreamSlots {
    Single,
    Rotating {
        shape: Box<Shape>,
        slot_bytes: u64,
        contexts: Vec<ProofContext>,
    },
}

impl StreamSlots {
    fn new(
        role: Role,
        words: u8,
        mut allocate: impl FnMut(&Shape) -> Result<Device, GpuError>,
    ) -> Result<Self, GpuError> {
        if role == Role::Single {
            return Ok(Self::Single);
        }
        let shape = Box::new(Shape::release_snapshot_slot(words)?);
        let slot_bytes = fits(&shape)?.bytes();
        let mut contexts = Vec::with_capacity(SNAPSHOT_SLOTS);
        for slot in 0..SNAPSHOT_SLOTS {
            let _span = tracing::info_span!("continuation.snapshot.allocate", slot).entered();
            contexts.push(allocate(&shape)?.begin()?);
        }
        Ok(Self::Rotating {
            shape,
            slot_bytes,
            contexts,
        })
    }

    fn budget(&self, role: Role) -> Result<u64, Refusal> {
        match (self, role) {
            (Self::Single, Role::Single) => Ok(0),
            (Self::Rotating { slot_bytes, .. }, Role::First | Role::Middle | Role::Last) => {
                slot_bytes
                    .checked_mul(SNAPSHOT_SLOTS as u64)
                    .ok_or(Refusal::Overflow)
            }
            _ => Err(Refusal::ContinuationSnapshotShape),
        }
    }

    fn reserve(&self, commit: CheckedCommitShape) -> Result<ContinuationRows, FoldedWhirError> {
        let Self::Rotating {
            shape, contexts, ..
        } = self
        else {
            return Err(FoldedWhirError::Geometry);
        };
        let slots = shape
            .continuation_snapshot_slots()
            .ok_or(FoldedWhirError::Geometry)?;
        for (index, context) in contexts.iter().enumerate() {
            match slots.reserve(context, commit.clone()) {
                Ok(rows) => return Ok(rows.in_physical_slot(index)),
                Err(FoldedWhirError::Claimed) => {}
                Err(error) => return Err(error),
            }
        }
        Err(FoldedWhirError::Claimed)
    }
}

struct RegistryState {
    stream: Option<StreamSlots>,
    next_generation: u64,
    live: Vec<LiveLease>,
    retiring: usize,
    cancelled_through: u64,
    next_advice_generation: u64,
    active_advice_generation: u64,
    cancelled_advice_through: u64,
}

impl Debug for SnapshotRegistry {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        f.debug_struct("SnapshotRegistry").finish_non_exhaustive()
    }
}

impl SnapshotRegistry {
    pub(crate) fn finish_checked(&self) -> Result<(), GpuError> {
        let stream = lock(&self.state).stream.take();
        let Some(StreamSlots::Rotating { contexts, .. }) = stream else {
            return Ok(());
        };
        let mut first_error = None;
        for context in contexts {
            if let Err(error) = context.finish_owned_device() {
                let _ = first_error.get_or_insert(error);
            }
        }
        match first_error {
            None => Ok(()),
            Some(error) => Err(error),
        }
    }

    pub(super) fn allocate_advice_generation(&self) -> u64 {
        let mut state = lock(&self.state);
        let generation = state.next_advice_generation;
        state.next_advice_generation = generation.saturating_add(1);
        state.active_advice_generation = generation;
        generation
    }

    pub(super) fn is_advice_generation_active(&self, generation: u64) -> bool {
        let state = lock(&self.state);
        generation != 0
            && generation > state.cancelled_advice_through
            && generation == state.active_advice_generation
    }

    /// Cancels all currently live or pending snapshot and advice generations
    /// without invalidating the next unused generation.
    pub(crate) fn cancel_all(&self) {
        let live_leases = {
            let mut state = lock(&self.state);
            let last_allocated = state.next_generation.saturating_sub(1);
            state.cancelled_through = state.cancelled_through.max(last_allocated);
            let last_advice = state
                .active_advice_generation
                .max(state.next_advice_generation.saturating_sub(1));
            state.cancelled_advice_through = state.cancelled_advice_through.max(last_advice);
            state.active_advice_generation = 0;
            state
                .live
                .drain(..)
                .filter_map(|entry| entry.lease.upgrade())
                .collect::<Vec<_>>()
        };
        for lease in &live_leases {
            lease.cancel_inner();
        }
        drop(live_leases);
        self.released.notify_all();
    }

    fn is_cancelled(&self, generation: u64) -> bool {
        generation == 0 || generation <= lock(&self.state).cancelled_through
    }

    fn resolve_unique(
        &self,
        filter: Option<(u32, SnapshotSide)>,
        snapshot: SnapshotIdentity,
    ) -> Result<Arc<SnapshotLease>, MissingSnapshotLease> {
        // Collect upgraded leases under the registry lock and filter/drop
        // outside it so destructor re-entry cannot deadlock, resolving by
        // `(cut, side)` when supplied so equal-root chunks succeed.
        let candidates = {
            let mut state = lock(&self.state);
            state.live.retain(|entry| entry.lease.strong_count() != 0);
            let cancelled_through = state.cancelled_through;
            state
                .live
                .iter()
                .filter(|entry| {
                    entry.key.identity == snapshot
                        && entry.key.generation > cancelled_through
                        && filter.is_none_or(|(_, side)| entry.side == side)
                })
                .filter_map(|entry| entry.lease.upgrade())
                .collect::<Vec<_>>()
        };
        let mut active = candidates.into_iter().filter(|lease| {
            let cut_matches = match (filter, lease.binding.cut()) {
                (None, _) => true,
                (Some((cut, SnapshotSide::Outgoing)), Some(bound_cut)) => bound_cut == cut,
                (Some((cut, SnapshotSide::Incoming)), Some(bound_cut)) => {
                    bound_cut.checked_add(1) == Some(cut)
                }
                (Some(_), None) => false,
            };
            cut_matches
                && !lease.cancelled.load(Ordering::Acquire)
                && !lease.retiring.load(Ordering::Acquire)
        });
        let Some(lease) = active.next() else {
            return Err(MissingSnapshotLease);
        };
        if active.next().is_some() {
            drop(active);
            drop(lease);
            return Err(MissingSnapshotLease);
        }
        Ok(lease)
    }

    fn resolve_key(
        &self,
        key: SnapshotSlotKey,
        expected_side: SnapshotSide,
    ) -> Result<Arc<SnapshotLease>, MissingSnapshotLease> {
        let upgraded = {
            let mut state = lock(&self.state);
            state.live.retain(|entry| entry.lease.strong_count() != 0);
            if key.generation == 0 || key.generation <= state.cancelled_through {
                None
            } else {
                state
                    .live
                    .iter()
                    .find(|entry| entry.key == key && entry.side == expected_side)
                    .and_then(|entry| entry.lease.upgrade())
            }
        };
        match upgraded {
            Some(lease) if !lease.cancelled.load(Ordering::Acquire) => Ok(lease),
            other => {
                drop(other);
                Err(MissingSnapshotLease)
            }
        }
    }

    /// Transitions an outgoing slot lease to incoming after commit for cut `key.cut + 1`.
    fn promote_to_incoming(&self, key: SnapshotSlotKey) -> Result<(), MissingSnapshotLease> {
        let upgraded: Option<Arc<SnapshotLease>>;
        let promoted = {
            let mut state = lock(&self.state);
            state.live.retain(|entry| entry.lease.strong_count() != 0);
            if key.generation == 0 || key.generation <= state.cancelled_through {
                upgraded = None;
                false
            } else if let Some(entry) = state
                .live
                .iter_mut()
                .find(|entry| entry.key == key && entry.side == SnapshotSide::Outgoing)
            {
                upgraded = entry.lease.upgrade();
                if let Some(lease) = &upgraded {
                    if !lease.cancelled.load(Ordering::Acquire) {
                        entry.side = SnapshotSide::Incoming;
                        lease.set_side(SnapshotSide::Incoming);
                        true
                    } else {
                        false
                    }
                } else {
                    false
                }
            } else {
                upgraded = None;
                false
            }
        };
        drop(upgraded);
        if promoted {
            Ok(())
        } else {
            Err(MissingSnapshotLease)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SnapshotBinding {
    Unbound,
    Cut(u32),
}

impl SnapshotBinding {
    fn cut(self) -> Option<u32> {
        match self {
            Self::Unbound => None,
            Self::Cut(cut) => Some(cut),
        }
    }
}

struct SnapshotLease {
    key: SnapshotSlotKey,
    binding: SnapshotBinding,
    side: AtomicU8,
    oracle: Mutex<Option<FoldedSnapshot>>,
    worker_cancel: Option<Arc<dyn Fn() + Send + Sync>>,
    registry: Arc<SnapshotRegistry>,
    retiring: AtomicBool,
    cancelled: AtomicBool,
}

impl SnapshotLease {
    fn side(&self) -> SnapshotSide {
        SnapshotSide::from_raw(self.side.load(Ordering::Acquire))
    }

    fn set_side(&self, side: SnapshotSide) {
        self.side.store(side as u8, Ordering::Release);
    }

    fn cancel_inner(&self) {
        self.cancelled.store(true, Ordering::Release);
        if let Some(cancel) = &self.worker_cancel {
            cancel();
        }
        if let Some(oracle) = lock(&self.oracle).take() {
            oracle.cancel();
            drop(oracle);
        }
    }
}

#[derive(Debug, thiserror::Error)]
#[error("CUDA snapshot column evaluation requires a live, uncancelled snapshot lease")]
struct MissingSnapshotLease;

impl Drop for SnapshotLease {
    fn drop(&mut self) {
        // Drop the oracle before taking the registry lock so waiters never
        // contend on the registry mutex during device cleanup, then update
        // `retiring` and notify under the lock so no waiter misses retirement.
        drop(
            self.oracle
                .get_mut()
                .unwrap_or_else(PoisonError::into_inner)
                .take(),
        );
        let mut registry = lock(&self.registry.state);
        registry.live.retain(|entry| entry.key != self.key);
        if *self.retiring.get_mut() {
            registry.retiring = registry.retiring.saturating_sub(1);
        }
        self.registry.released.notify_all();
    }
}

struct CudaSnapshot {
    key: SnapshotSlotKey,
    lease: Arc<SnapshotLease>,
}

impl ResidentSnapshot for CudaSnapshot {
    fn identity(&self) -> SnapshotIdentity {
        self.key.identity
    }

    fn generation(&self) -> u64 {
        self.key.generation
    }

    fn promote_to_incoming(&self) {
        let _ = self.lease.registry.promote_to_incoming(self.key);
    }

    fn begin_retirement(&self) {
        let mut registry = lock(&self.lease.registry.state);
        if !self.lease.retiring.swap(true, Ordering::AcqRel) {
            registry.retiring += 1;
        }
    }

    fn cancel(&self) {
        self.lease.cancel_inner();
        self.lease.registry.released.notify_all();
    }

    fn cancel_handle(&self) -> Option<Arc<dyn Fn() + Send + Sync>> {
        let lease = Arc::clone(&self.lease);
        Some(Arc::new(move || {
            lease.cancel_inner();
            lease.registry.released.notify_all();
        }))
    }

    fn prove_certificate(
        self: Box<Self>,
        context: &SnapshotContext,
        out: &SnapshotRequest,
        input: &SnapshotRequest,
        seals: &[[u8; 32]; 2],
    ) -> Result<SnapshotCertificate, ChunkingError> {
        let generation = self.key.generation;
        let auth =
            worker_authorization_digest(context, generation, out, input, seals).map_err(device)?;
        self.prove_certificate_authorized(context, generation, auth, out, input, seals)
    }

    fn prove_certificate_authorized(
        self: Box<Self>,
        context: &SnapshotContext,
        generation: u64,
        authorization: [u8; 32],
        out: &SnapshotRequest,
        input: &SnapshotRequest,
        seals: &[[u8; 32]; 2],
    ) -> Result<SnapshotCertificate, ChunkingError> {
        if generation != self.key.generation
            || self.lease.cancelled.load(Ordering::Acquire)
            || self.lease.registry.is_cancelled(generation)
            || out.snapshot != self.key.identity
            || input.snapshot != self.key.identity
        {
            return Err(device(C2Error::Authorization).into());
        }
        if let Some(bound_cut) = self.lease.binding.cut() {
            if Some(context.cut) != bound_cut.checked_add(1)
                || out.chunk != bound_cut
                || input.chunk != context.cut
                || self.lease.side() != SnapshotSide::Incoming
            {
                return Err(device(C2Error::Authorization).into());
            }
        }
        // Take the oracle outside the registry lock so worker execution and
        // completion never block registry operations.
        let oracle = lock(&self.lease.oracle)
            .take()
            .ok_or_else(|| device(MissingSnapshotLease))?;
        let (_wire, certificate) = oracle
            .prove_certificate_authorized(context, generation, authorization, out, input, seals)
            .map_err(device)?;
        if self.lease.cancelled.load(Ordering::Acquire)
            || self.lease.registry.is_cancelled(generation)
        {
            return Err(device(C2Error::Authorization).into());
        }
        Ok(certificate)
    }
}

impl CudaSession<'_> {
    // Allocate the full rotation when the stream installs so no later cut allocates mid-block.
    pub(crate) fn stream_snapshot_budget(&self, role: Role, words: u8) -> Result<u64, GpuError> {
        let mut registry = lock(&self.snapshots.state);
        if let Some(stream) = &registry.stream {
            return stream.budget(role).map_err(Into::into);
        }
        let stream = StreamSlots::new(role, words, |slot| Device::new(0, slot))?;
        let bytes = stream.budget(role)?;
        registry.stream = Some(stream);
        Ok(bytes)
    }

    /// Reserves one physical snapshot slot, waiting outside any device work
    /// while a retiring certificate worker frees its slot.
    fn reserve_snapshot_slot(
        &self,
        shape: CheckedCommitShape,
    ) -> Result<ContinuationRows, ChunkingError> {
        let mut registry = lock(&self.snapshots.state);
        loop {
            let reserved = match registry.stream.as_ref() {
                Some(stream) => stream.reserve(shape.clone()),
                None => self
                    .shape
                    .continuation_snapshot_slots()
                    .ok_or(ChunkingError::Dimension)?
                    .reserve(&self.context, shape.clone()),
            };
            match reserved {
                Ok(rows) => return Ok(rows),
                Err(FoldedWhirError::Claimed) if registry.retiring != 0 => {
                    registry = tracing::info_span!("continuation.snapshot.wait").in_scope(|| {
                        self.snapshots
                            .released
                            .wait(registry)
                            .unwrap_or_else(PoisonError::into_inner)
                    });
                }
                Err(error) => return Err(device(error).into()),
            }
        }
    }

    fn register_snapshot(
        &self,
        binding: SnapshotBinding,
        side: SnapshotSide,
        oracle: FoldedSnapshot,
    ) -> (Box<dyn ResidentSnapshot>, SnapshotSlotKey) {
        let worker_cancel = oracle.cancel_hook();
        let slot_index = oracle.slot_index();
        let identity = oracle.identity();
        let mut registry = lock(&self.snapshots.state);
        let generation = registry.next_generation;
        registry.next_generation = generation.saturating_add(1);
        let key = SnapshotSlotKey {
            execution_id: [0; 32],
            cut: binding.cut().unwrap_or(0),
            generation,
            physical_slot: slot_index,
            identity,
        };
        let lease = Arc::new(SnapshotLease {
            key,
            binding,
            side: AtomicU8::new(side as u8),
            oracle: Mutex::new(Some(oracle)),
            worker_cancel,
            registry: Arc::clone(&self.snapshots),
            retiring: AtomicBool::default(),
            cancelled: AtomicBool::default(),
        });
        registry
            .live
            .retain(|entry| entry.lease.strong_count() != 0);
        registry.live.push(LiveLease {
            key,
            side,
            lease: Arc::downgrade(&lease),
        });
        drop(registry);
        (Box::new(CudaSnapshot { key, lease }), key)
    }

    /// Evaluates columns for a specific exclusive generation-bound slot lease
    /// (never guessing by equal root).
    #[cfg_attr(
        any(not(test), feature = "cuda"),
        expect(
            dead_code,
            reason = "consumed by C2/I3 strict resident continuation path"
        )
    )]
    pub(crate) fn snapshot_columns_for_lease(
        &self,
        key: SnapshotSlotKey,
        side: SnapshotSide,
        row: &[F128],
    ) -> Result<Box<[F128; SHEET_COLUMNS]>, BinaryJoltProverError> {
        let lease = self.snapshots.resolve_key(key, side).map_err(device)?;
        let oracle = lock(&lease.oracle);
        oracle
            .as_ref()
            .ok_or_else(|| device(MissingSnapshotLease))?
            .evaluate_columns(row)
            .map_err(device)
    }

    /// Promotes a committed outgoing snapshot lease to incoming for the successor cut.
    #[cfg_attr(
        any(not(test), feature = "cuda"),
        expect(
            dead_code,
            reason = "consumed by C2/I3 strict resident continuation path"
        )
    )]
    pub(crate) fn promote_snapshot_to_incoming(
        &self,
        key: SnapshotSlotKey,
    ) -> Result<(), BinaryJoltProverError> {
        self.snapshots.promote_to_incoming(key).map_err(device)
    }

    /// Cancels all live and pending snapshot generations in this session.
    #[cfg_attr(
        any(not(test), feature = "cuda"),
        expect(
            dead_code,
            reason = "consumed by C2/I3 cancellation and error recovery"
        )
    )]
    pub(crate) fn cancel_snapshots(&self) {
        self.snapshots.cancel_all();
    }
}

impl ContinuationSnapshots for CudaSession<'_> {
    fn on_trace_expanded(&self, index: usize, witness: &BinaryJoltWitness) {
        let fallback = self.stream.as_ref().zip(self.shape.expand_layout());
        EarlyPrebuildSlot::start_from_trace(&self.early_prebuild, index, witness, fallback);
    }

    fn prebuild_expansion(&self, index: usize, witness: &BinaryJoltWitness) {
        if let (Some(stream), Some(layout)) = (&self.stream, self.shape.expand_layout()) {
            if EarlyPrebuildSlot::adopt(&self.early_prebuild, index, stream, witness) {
                return;
            }
            let _span =
                tracing::info_span!("continuation.expand.prebuild", chunk = index).entered();
            stream.prebuild(layout, self.context.device().plan.upload_bytes(), witness);
        }
    }

    fn commit(
        &self,
        image: &[u64],
        used_words: usize,
    ) -> Result<Box<dyn ResidentSnapshot>, ChunkingError> {
        self.commit_image(SnapshotBinding::Unbound, image, used_words)
    }

    fn commit_for_cut(
        &self,
        cut: u32,
        image: &[u64],
        used_words: usize,
    ) -> Result<Box<dyn ResidentSnapshot>, ChunkingError> {
        self.commit_image(SnapshotBinding::Cut(cut), image, used_words)
    }

    fn columns(
        &self,
        snapshot: SnapshotIdentity,
        row: &[F128],
    ) -> Result<Option<Box<[F128; SHEET_COLUMNS]>>, BinaryJoltProverError> {
        self.evaluate_unique_columns(None, snapshot, row)
    }

    fn columns_for_cut(
        &self,
        cut: u32,
        side: SnapshotSlotSide,
        snapshot: SnapshotIdentity,
        row: &[F128],
    ) -> Result<Option<Box<[F128; SHEET_COLUMNS]>>, BinaryJoltProverError> {
        let expected_side = match side {
            SnapshotSlotSide::Incoming => SnapshotSide::Incoming,
            SnapshotSlotSide::Outgoing => SnapshotSide::Outgoing,
        };
        self.evaluate_unique_columns(Some((cut, expected_side)), snapshot, row)
    }
}

impl CudaSession<'_> {
    fn commit_image(
        &self,
        binding: SnapshotBinding,
        image: &[u64],
        used_words: usize,
    ) -> Result<Box<dyn ResidentSnapshot>, ChunkingError> {
        let exponent = Snapshot::word_exponent_for_extent(used_words)?;
        let word_count = 1_usize
            .checked_shl(exponent.into())
            .ok_or(ChunkingError::Dimension)?;
        if used_words > image.len() {
            return Err(ChunkingError::Dimension);
        }
        let padded;
        let words = if let Some(words) = image.get(..word_count) {
            words
        } else {
            padded = image
                .iter()
                .copied()
                .chain(std::iter::repeat(0))
                .take(word_count)
                .collect::<Vec<_>>();
            &padded
        };
        let geometry = BitsGeometry {
            log_rows: usize::from(exponent) - LOG_ROW_WORDS,
        };
        let shape = CheckedCommitShape::snapshot(geometry).map_err(device)?;
        let rows = self.reserve_snapshot_slot(shape)?;
        let packed = words.as_chunks::<ROW_WORDS>().0;
        let populated = tracing::info_span!("continuation.snapshot.image")
            .in_scope(|| rows.upload(packed))
            .map_err(device)?;
        let oracle = populated.commit_snapshot().map_err(device)?;
        let (handle, _key) = self.register_snapshot(binding, SnapshotSide::Outgoing, oracle);
        Ok(handle)
    }

    pub(crate) fn incoming_snapshot_rows(
        &self,
        cut: u32,
        snapshot: SnapshotIdentity,
    ) -> Option<DeviceTable<[u64; 4]>> {
        let owner = self.oracles.unwrap_or(self);
        let lease = owner
            .snapshots
            .resolve_unique(Some((cut, SnapshotSide::Incoming)), snapshot)
            .or_else(|_| owner.snapshots.resolve_unique(None, snapshot))
            .ok()?;
        let oracle = lock(&lease.oracle);
        oracle.as_ref().map(FoldedSnapshot::rows_table)
    }

    fn evaluate_unique_columns(
        &self,
        filter: Option<(u32, SnapshotSide)>,
        snapshot: SnapshotIdentity,
        row: &[F128],
    ) -> Result<Option<Box<[F128; SHEET_COLUMNS]>>, BinaryJoltProverError> {
        let lease = self
            .snapshots
            .resolve_unique(filter, snapshot)
            .map_err(device)?;
        let oracle = lock(&lease.oracle);
        oracle
            .as_ref()
            .ok_or_else(|| device(MissingSnapshotLease))?
            .evaluate_columns(row)
            .map(Some)
            .map_err(device)
    }
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

fn device(error: impl Error + Send + Sync + 'static) -> BinaryJoltProverError {
    BinaryJoltProverError::Device(Box::new(error))
}

#[cfg(all(test, not(feature = "cuda")))]
mod tests {
    use super::{
        BinaryJoltProverError, BitsGeometry, CheckedCommitShape, Error, FoldedWhirError,
        MissingSnapshotLease, Role, SnapshotBinding, SnapshotIdentity, SnapshotSide,
        SnapshotSlotKey, SnapshotSlotSide, StreamSlots,
    };
    use crate::{CudaBackend, Device, GpuError, Shape};
    use binary_jolt_prover::prover::ProvingBackend;
    use jolt_field::{Zero, F128};

    // keep: (b) Single allocates no seam arena while rotating streams preallocate all three slots once and reuse them across exhaustion
    #[test]
    fn release_slots_follow_live_boundaries() -> Result<(), Box<dyn Error>> {
        let mut single_allocs = 0;
        let single = StreamSlots::new(Role::Single, 25, |shape| {
            single_allocs += 1;
            Device::backed(shape).map_err(GpuError::from)
        })?;
        assert_eq!(single_allocs, 0);
        assert_eq!(single.budget(Role::Single)?, 0);
        assert!(single.budget(Role::First).is_err());

        let mut allocations = 0;
        let pool = StreamSlots::new(Role::First, 8, |shape| {
            allocations += 1;
            Device::backed(shape).map_err(GpuError::from)
        })?;
        assert_eq!(allocations, 3);
        let commit = CheckedCommitShape::snapshot(BitsGeometry { log_rows: 6 })?;
        let first = pool.reserve(commit.clone())?;
        let second = pool.reserve(commit.clone())?;
        let third = pool.reserve(commit.clone())?;
        assert!(matches!(
            pool.reserve(commit.clone()),
            Err(FoldedWhirError::Claimed)
        ));
        drop(first);
        let reused = pool.reserve(commit)?;
        drop((reused, second, third));
        assert_eq!(allocations, 3);
        Ok(())
    }

    // keep: (b) ordinary CUDA commits bind cut and generation so equal-root outgoing and middle-chunk lookups disambiguate, cancel_all keeps the next generation live, and cancelled promote never deadlocks.
    #[test]
    fn snapshot_columns_reject_missing_or_consumed_cuda_lease() -> Result<(), Box<dyn Error>> {
        let mut shape = Shape::new(10, 1, Vec::new());
        shape.continuation_snapshots(8, 3)?;
        let backend = CudaBackend::emulated(&shape)?;
        let session = backend.session(&shape)?;
        let snapshots = session
            .continuation_snapshots()
            .ok_or("snapshot slots should enable the CUDA backend")?;
        let row = [F128::zero(); 6];
        let missing = SnapshotIdentity::new(8, [0; 32], None)?;
        fn assert_missing<T>(result: Result<T, BinaryJoltProverError>) {
            assert!(matches!(
                result,
                Err(BinaryJoltProverError::Device(error)) if error.is::<MissingSnapshotLease>()
            ));
        }
        assert_missing(snapshots.columns(missing, &row));

        let mut words = vec![0_u64; 1 << 8];
        words[0] = 0xfeed_face_cafe_babe;
        words[17] = 0x1234_5678_9abc_def0;
        let commit_shape = CheckedCommitShape::snapshot(BitsGeometry { log_rows: 6 })?;
        let oracle_0 = session
            .reserve_snapshot_slot(commit_shape.clone())?
            .commit_model_snapshot(&words)?;
        let oracle_1 = session
            .reserve_snapshot_slot(commit_shape.clone())?
            .commit_model_snapshot(&words)?;
        let oracle_unbound = session
            .reserve_snapshot_slot(commit_shape)?
            .commit_model_snapshot(&words)?;
        let (snap_0, key_0) =
            session.register_snapshot(SnapshotBinding::Cut(0), SnapshotSide::Outgoing, oracle_0);
        let (snap_1, key_1) =
            session.register_snapshot(SnapshotBinding::Cut(1), SnapshotSide::Outgoing, oracle_1);
        let (snap_unbound, _) = session.register_snapshot(
            SnapshotBinding::Unbound,
            SnapshotSide::Outgoing,
            oracle_unbound,
        );
        let identity = snap_0.identity();
        assert_eq!(identity, snap_1.identity());
        assert_eq!(identity, snap_unbound.identity());
        assert_eq!(key_0.generation, 1);
        assert_eq!(key_1.generation, 2);

        // Two live outgoing snapshots plus an equal-root unbound lease refuse unqualified lookup,
        // while qualified cut lookups exclude the unbound lease and resolve cleanly by cut.
        assert_missing(snapshots.columns(identity, &row));
        assert_eq!(
            session
                .snapshots
                .resolve_unique(Some((0, SnapshotSide::Outgoing)), identity)?
                .key,
            key_0
        );
        assert_eq!(
            session
                .snapshots
                .resolve_unique(Some((1, SnapshotSide::Outgoing)), identity)?
                .key,
            key_1
        );
        drop(snap_unbound);
        // Qualified lookups pass lease resolution (and only reach emulated NoDevice on column pass).
        assert!(matches!(
            snapshots.columns_for_cut(0, SnapshotSlotSide::Outgoing, identity, &row),
            Err(BinaryJoltProverError::Device(error)) if !error.is::<MissingSnapshotLease>()
        ));
        assert!(matches!(
            snapshots.columns_for_cut(1, SnapshotSlotSide::Outgoing, identity, &row),
            Err(BinaryJoltProverError::Device(error)) if !error.is::<MissingSnapshotLease>()
        ));

        // Promote cut 0 to incoming for chunk 1: equal-root middle chunk resolves both sides.
        snap_0.promote_to_incoming();
        assert_missing(snapshots.columns(identity, &row));
        assert_eq!(
            session
                .snapshots
                .resolve_unique(Some((1, SnapshotSide::Incoming)), identity)?
                .key,
            key_0
        );
        assert_eq!(
            session
                .snapshots
                .resolve_unique(Some((1, SnapshotSide::Outgoing)), identity)?
                .key,
            key_1
        );
        assert!(matches!(
            snapshots.columns_for_cut(1, SnapshotSlotSide::Incoming, identity, &row),
            Err(BinaryJoltProverError::Device(error)) if !error.is::<MissingSnapshotLease>()
        ));
        assert!(matches!(
            snapshots.columns_for_cut(1, SnapshotSlotSide::Outgoing, identity, &row),
            Err(BinaryJoltProverError::Device(error)) if !error.is::<MissingSnapshotLease>()
        ));
        assert_missing(snapshots.columns_for_cut(2, SnapshotSlotSide::Outgoing, identity, &row));

        let wrong_side: SnapshotSlotKey = key_1;
        assert_missing(session.snapshot_columns_for_lease(
            wrong_side,
            SnapshotSide::Incoming,
            &row,
        ));

        // Promoting a cancelled lease drops its upgraded Arc outside the lock without deadlocking.
        snap_1.cancel();
        assert!(session.promote_snapshot_to_incoming(key_1).is_err());

        // cancel_all invalidates generations 1..=3 while leaving next unused generation 4 valid.
        session.cancel_snapshots();
        assert!(session.snapshots.is_cancelled(1));
        assert!(session.snapshots.is_cancelled(2));
        assert!(session.snapshots.is_cancelled(3));
        assert!(!session.snapshots.is_cancelled(4));
        assert_missing(snapshots.columns_for_cut(1, SnapshotSlotSide::Incoming, identity, &row));
        drop(snap_0);
        drop(snap_1);
        Ok(())
    }
}
