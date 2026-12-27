//! The device proving backend: one device, its arena, and the proof sessions
//! that borrow it.

pub(crate) mod bitz;
pub(crate) mod continuation;
mod history;
pub(crate) mod memory;
mod outer;
mod pcs;
mod proving;
mod reduce;
mod release;
pub(crate) mod resident;
mod router;

pub use release::StrictReleaseCompletions;
use release::StrictReleaseTracker;

pub(crate) use memory::{ImageLayout, MemoryLayouts};
pub use memory::{MemoryTelemetry, MemoryWork};
pub(crate) use outer::sparse::JointBatch;
use outer::sparse::{PlacedCarry, PlacedLease, Records as SparseRecords};
use outer::{OuterError, ResidentOuter};
pub(crate) use outer::{OuterLayout, ResidentOuterLayout};
pub(crate) use reduce::ReduceLayouts;
pub(crate) use router::{CyclesLayout, RouterLayouts, SlotsLayout};
pub use router::{ResidentCycleAttachment, ResidentCycleKind, ResidentCycleProducer};

use binary_jolt_arith::{BitsRow, Bytecode, Configuration, ROW_WORDS};
use binary_jolt_kernels::memory::ports::RamPortEvents;
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_prover::bitz::auxiliary;
use binary_jolt_prover::bitz::front::IntegerRun;
use binary_jolt_prover::commitment::{BitsCommitmentProver, CommitExecution, PcsDispatchError};
use binary_jolt_prover::continuation::ContinuationSnapshots;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::family::{FamilyWitness, ResidentBigintSource};
use binary_jolt_prover::plane::{BinaryWitnessView, DigitWord};
use binary_jolt_prover::prover::backend::{
    AdviceCommitmentState, AdviceReductionRequest, AuxiliaryCommitted, BitzAuxiliaryState,
    MemoryBytecodeInputs, MemoryReadInputs, MemoryValueInputs, ReduceCyclesInputs,
};
use binary_jolt_prover::prover::backend::{BitzInput, EarlyLink, SourceTicketBinding};
use binary_jolt_prover::prover::bigint::{
    ResidentBigintBridge, ResidentBigintRun, SharedKeccakDriver,
};
#[cfg(doc)]
use binary_jolt_prover::prover::CpuBackend;
use binary_jolt_prover::prover::{
    ClearSends, CpuKernels, ProvingBackend, ResidentRowHandle, SourceTicket, TraceCommit,
    TraceOpeningRequest, TraceRows,
};
use binary_jolt_prover::stages::hosted::device::HostedDeviceSpec;
use binary_jolt_prover::stages::router::cycles::LinkWitness;
use binary_jolt_prover::stages::spartan::lane as spartan_outer;
use binary_jolt_prover::state::{Host, ProofScope, PublishHosted, TakeHosted};
use binary_jolt_transcript::schedule::{Failure, Output as WireOutput};
use binary_jolt_verifier::advice::{reduction::AdviceReductionProof, AdviceRegion};
use binary_jolt_verifier::bitz::auxiliary::AuxSource;
use binary_jolt_verifier::bitz::leaves::NormalizedLeaves;
use binary_jolt_verifier::commitment::{BitsCommitmentScheme, BitsOpening, StaticWire};
use binary_jolt_verifier::grinding::VectorProver;
use binary_jolt_verifier::proof::{BitsColumns, RouterCycleValues};
use binary_jolt_verifier::stages::memory::bytecode::Output as MemoryBytecodeBatchOutput;
use binary_jolt_verifier::stages::memory::image::Output as MemoryImageBatchOutput;
use binary_jolt_verifier::stages::memory::read::Output as MemoryReadBatchOutput;
use binary_jolt_verifier::stages::memory::value::Output as MemoryValueBatchOutput;
use binary_jolt_verifier::stages::reduce::cycles::columns::ColumnsClaim;
use binary_jolt_verifier::stages::reduce::cycles::family::{FamilyMember, TensorClaim};
use binary_jolt_verifier::stages::reduce::cycles::verify::Output as ReduceCyclesBatchOutput;
use binary_jolt_verifier::stages::router::cycles::Output as RouterCyclesBatchOutput;
use binary_jolt_verifier::stages::router::slots::Output as RouterSlotsBatchOutput;
use binary_jolt_verifier::stages::spartan::lane::Output;
use binary_jolt_verifier::statement::{CheckedInputs, FamilyDescriptor};
use binary_jolt_verifier::transcript::PreparedTranscript;
use binary_jolt_verifier::whir::wire::{WhirCommitment, WhirOpeningProof};
use jolt_field::F128;
use jolt_program::preprocess::PublicIoMemory;
use std::collections::BTreeSet;
use std::error::Error as StdError;
use std::ops::Deref;
use std::ptr;
#[cfg(any(test, feature = "test-utils"))]
use std::sync::atomic::AtomicBool;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError, Weak};
use std::thread::ThreadId;

use self::bitz::{
    AdmittedArithmetic, BitzError, ResidentBigintPayloads, StrictBigintState, StrictDispatch,
};
use self::continuation::SnapshotRegistry;
use self::memory::{MemoryState, ReadPorts};
use self::pcs::{scheme, CudaAuxiliaryCommitted, StagedRows};
use self::resident::{ResidentSessionBinding, ResidentTraceLease};
use crate::capability::{strict_release_configuration_capability, virtual_operand_capability};
use crate::device::replay::m_records::RawReaderMask;
use crate::device::replay::session::{
    MixedStreamAdmission, PreparationError, ReplayInputAdapter, ResidentReplayInputs,
    ResidentRowLease, ResidentSourceSpec, ResidentSourceTicket, StageAReservation,
};
use crate::device::schedule::bigint::{
    BigintScheduleError, ResidentArithmetic, ResidentBigintPortView, ResidentBigintSession,
    ResidentBridge,
};
use crate::device::schedule::joint_abi::PlanBinding;
use crate::device::schedule::ram::ports::{
    history::{HistoryIdentity, KeccakHistory},
    indexed::replay::{Receipt, ReplayLayout, ReplayPlan, ReplayTargets},
    CompactPortIdentity, CompactPortIngress, CompactPortLease, FamilyHistory, IndexedHistory,
};
use crate::device::schedule::router_cycles::bridge::{
    BridgeError, CompactR1Tables, CompactR2Tables, MappedGatherDirectory, ProjectedCycleWeights,
};
use crate::device::schedule::router_slots::{
    CrossingMaps, ResidentGatherPlan, ResidentPrefixTables,
};
use crate::device::schedule::ScheduleError;
use crate::device::telemetry::{self, Observation, Phase, Producer, ProofExecution, Stage};
use crate::device::whir::{
    ClaimedRows, ExpansionSlot, FoldedWhirError, FoldedWhirOracle, RecordRows, RecordRowsLease,
};
#[cfg(feature = "cuda")]
use crate::device::whir::{ReduceGate, StagedIngress};
use crate::device::DeviceTable;
#[cfg(all(test, not(feature = "cuda")))]
use crate::device::Refusal;
use crate::device::{
    fits, ArenaPlan, Device, DeviceHandles, DeviceTelemetry, EarlyPrebuildSlot, ExpandedTrace,
    GpuError, HostScratch, OpError, ProgramStatics, ProofContext, Rule49Bounds, Shape,
    StreamInputs,
};
use crate::{CapabilityMiss, CudaError};
use binary_jolt_verifier::bitz::bridge::claims::SourceGather;

#[cfg(test)]
use self::history::observe_batch;
const RESIDENT_OUTER_WORK: usize = 7;
static NEXT_RESIDENT_OWNER: AtomicU64 = AtomicU64::new(1);

#[derive(Debug)]
struct ResidentSessionState {
    owner_id: u64,
    arena_id: u64,
    active_generation: u64,
    poisoned: BTreeSet<u64>,
    ready_events: BTreeSet<u64>,
}

/// One CUDA device with the single arena it allocated for its planned shape.
///
/// [`CudaBackend::new`] refuses a device whose compute capability has no
/// kernel image in this build. Without the `cuda` feature the crate builds the
/// same interface and [`CudaBackend::new`] returns [`GpuError::NoDevice`], so
/// callers name this type in every build. A proof runs on the device through
/// a [`CudaSession`].
#[derive(Debug)]
pub struct CudaBackend {
    device: Device,
}

impl CudaBackend {
    /// Opens device `ordinal`, checks its compute capability, and allocates the
    /// arena planned for `shape` once.
    pub fn new(ordinal: usize, shape: &Shape) -> Result<Self, GpuError> {
        Device::new(ordinal, shape).map(|device| Self { device })
    }

    /// Allocates the arena planned for `shape` while taking ownership of
    /// single-use pre-initialized streams, events, and pinned upload slabs.
    pub fn from_handles(handles: DeviceHandles, shape: &Shape) -> Result<Self, GpuError> {
        Device::from_handles(handles, shape).map(|device| Self { device })
    }

    /// Rebinds this idle backend to `shape`, keeping the allocated streams,
    /// events, VRAM arena, and pinned upload buffers whenever `shape` fits.
    pub fn replan(self, shape: &Shape) -> Result<Self, GpuError> {
        self.device.replan(shape).map(|device| Self { device })
    }

    /// The arena size selected during device admission.
    pub fn arena_bytes(&self) -> u64 {
        self.device.plan().bytes()
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn open_high_water(&self) -> u64 {
        self.device.plan().open_high_water()
    }

    pub fn finish_idle(self) -> Result<(), GpuError> {
        self.device.finish_idle()
    }

    /// Opens one proof session for `shape`, which must be the shape this
    /// backend was created with, unchanged since. Takes `&self` so that two
    /// sessions can later hold disjoint slices of the one arena; until that
    /// plan exists a session uses the whole arena.
    ///
    /// Refuses with [`OpError::ForeignPlan`] before touching the device when
    /// `shape` plans any other arena, including an identically declared
    /// separate shape, whose table IDs the allocated plan does not accept.
    /// Returns [`GpuError::Busy`] while an earlier session's context, or a
    /// clone of it or a table from it, is alive (see [`CudaSession`]).
    pub fn session<'a>(&'a self, shape: &'a Shape) -> Result<CudaSession<'a>, GpuError> {
        self.session_with_oracles(shape, None, shape.stream_inputs().map(Arc::new))
    }

    pub(crate) fn session_with_oracles<'a>(
        &'a self,
        shape: &'a Shape,
        oracles: Option<&'a CudaSession<'a>>,
        stream: Option<Arc<StreamInputs>>,
    ) -> Result<CudaSession<'a>, GpuError> {
        admit(self.device.plan(), shape)?;
        let context = self.device.begin()?;
        let expanded = Arc::default();
        context.whir_workspace().guard_expansion(&expanded);
        let resident_state = ResidentSessionState {
            owner_id: NEXT_RESIDENT_OWNER.fetch_add(1, Ordering::AcqRel),
            arena_id: Arc::as_ptr(context.whir_workspace()) as u64,
            active_generation: 0,
            poisoned: BTreeSet::new(),
            ready_events: BTreeSet::new(),
        };
        Ok(CudaSession {
            source: TraceSource::Host,
            binding: None,
            shared: Arc::new(SessionResources {
                #[cfg(any(test, feature = "test-utils"))]
                session_id: telemetry::next_session_id(),
                #[cfg(any(test, feature = "test-utils"))]
                diagnostic: AtomicBool::new(false),
                context,
                shape,
                oracles,
                work: Default::default(),
                started: DeviceTelemetry::now(),
                proofs: Arc::default(),
                stages: Mutex::default(),
                memory: MemoryState::default(),
                bitz_runs: AtomicUsize::default(),
                strict_bigint: Arc::default(),
                strict_bigint_source: Mutex::default(),
                placed_sparse: Mutex::default(),
                placed_carry: Mutex::default(),
                resident_slots_prefix: Mutex::default(),
                resident_cycles: Mutex::default(),
                resident_bigint: Mutex::default(),
                resident_replay_bigint: Mutex::default(),
                resident_k2_headers: Mutex::default(),
                resident_replay_keccak: Mutex::default(),
                reduce_runs: AtomicUsize::default(),
                staged: Mutex::default(),
                #[cfg(feature = "cuda")]
                staged_ingress: Mutex::default(),
                #[cfg(feature = "cuda")]
                expand_gate: Mutex::default(),
                #[cfg(feature = "cuda")]
                reduce_gate: Mutex::default(),
                record_rows: Mutex::default(),
                expanded,
                replay_invocation: Mutex::default(),
                crossings: Mutex::default(),
                resident_prefix: Mutex::default(),
                projected_weights: Mutex::default(),
                snapshots: Arc::default(),
                program_statics: OnceLock::new(),
                host_scratch: stream
                    .as_ref()
                    .map(|s| s.shared_scratch())
                    .or_else(|| oracles.map(|o| Arc::clone(&o.host_scratch)))
                    .unwrap_or_default(),
                stream,
                early_prebuild: Arc::default(),
                resident_state: Mutex::new(resident_state),
                release_completions: Mutex::default(),
            }),
        })
    }
}

#[cfg(all(test, not(feature = "cuda")))]
impl CudaBackend {
    /// A backend over [`Device::emulated`].
    pub(crate) fn emulated(shape: &Shape) -> Result<Self, Refusal> {
        Device::emulated(shape).map(|device| Self { device })
    }

    /// A host-backed emulated backend whose arena memory is dereferenceable by host C++ kernels.
    pub(crate) fn backed(shape: &Shape) -> Result<Self, Refusal> {
        Device::backed(shape).map(|device| Self { device })
    }
}

#[cfg(all(test, not(feature = "cuda")))]
impl CudaSession<'_> {
    /// Publishes the shape's expansion tables as an expanded trace, without an
    /// expansion, and returns their arena span.
    pub(crate) fn publish_leased_trace(&self) -> Option<(u64, u64)> {
        let layout = self.shape.expand_layout()?;
        let mut slot = self.expanded.lock().unwrap_or_else(PoisonError::into_inner);
        drop(slot.take());
        *slot = layout.lease(&self.context).ok();
        slot.as_ref().map(ExpandedTrace::span)
    }
}

/// Matches the allocated arena against either placement of the same shape.
fn admit(allocated: &ArenaPlan, shape: &Shape) -> Result<(), GpuError> {
    if fits(shape)? != *allocated
        && !crate::device::fits_regenerating(shape).is_ok_and(|plan| plan == *allocated)
    {
        return Err(OpError::ForeignPlan.into());
    }
    Ok(())
}

/// One proof's session on a [`CudaBackend`]: a proof context over its arena,
/// and the [`ProvingBackend`] that places the session's batches.
///
/// Native and continuation plans require device execution from ingress through opening.
/// A missing resource or an unsupported batch returns a [`CapabilityMiss`].
/// Partial shapes built with [`Shape::new`] permit individual CPU batches.
///
/// Ingress stages the committed rows into the arena when the shape declared
/// their WHIR commit, and the commit and opening then run the folded WHIR
/// kernels on them. Batch `spartan.outer` runs folded on the device when the
/// shape declared its tables. Batch `memory.image` runs on the device when
/// the shape declared its tables and the session staged the program image.
/// Each path produces the same proof bytes as [`CpuBackend`]. When the shape
/// declared trace expansion, the outer override expands the trace words
/// into the arena from the staged rows before it proves the batch (see
/// [`CudaSession::with_expanded_trace`]).
///
/// While a proof's committed rows await that expansion, ingress refuses a second
/// proof with [`FoldedWhirError::Claimed`]. The outer batch, the opening and a
/// failed commit release the rows, and the next ingress releases them once their
/// device oracle is gone. A proof that committed on the CPU and was abandoned
/// before its outer batch keeps them until the session drops.
///
/// The session borrows the backend, but the context it holds is shared:
/// [`ProofContext`] clones and every [`DeviceTable`](crate::DeviceTable) taken
/// from it keep the context alive after the session drops. The last owner
/// drains both streams and releases the arena, so until then a new
/// [`CudaBackend::session`] returns [`GpuError::Busy`]. The device's arena,
/// streams and pinned buffers likewise live until the last context owner
/// drops, even if the backend drops first.
#[derive(Debug)]
pub struct CudaSession<'a> {
    source: TraceSource,
    shared: Arc<SessionResources<'a>>,
    binding: Option<Arc<ProofBinding>>,
}

#[derive(Debug)]
enum TraceSource {
    Host,
    Replay(Box<Mutex<Option<SourceTicket>>>),
}

struct ReplayAdmission {
    scope: ProofScope,
    rows: Weak<[BitsRow]>,
    admission: Weak<PublicIoMemory>,
    image: bool,
    program: [u8; 32],
}

impl<'a> Deref for CudaSession<'a> {
    type Target = SessionResources<'a>;

    fn deref(&self) -> &Self::Target {
        &self.shared
    }
}

#[derive(Debug)]
pub(in crate::backend) struct ResidentReplayBigint {
    pub(in crate::backend) identity: HistoryIdentity,
    pub(in crate::backend) invocation: u64,
    pub(in crate::backend) classes: Vec<(FamilyHistory, DeviceTable<u32>)>,
}

#[cfg_attr(
    not(any(feature = "cuda", feature = "test-utils")),
    expect(
        dead_code,
        reason = "read by the cooperative Keccak peer runner under cuda/test-utils"
    )
)]
#[derive(Clone, Debug)]
pub(in crate::backend) struct ResidentReplayKeccak {
    pub(in crate::backend) receipt: Receipt,
    pub(in crate::backend) identity: HistoryIdentity,
    pub(in crate::backend) parts: Vec<KeccakHistory>,
}

#[cfg_attr(
    not(any(feature = "cuda", feature = "test-utils")),
    expect(
        dead_code,
        reason = "read by the cooperative Keccak peer runner under cuda/test-utils"
    )
)]
#[derive(Debug)]
struct ResidentK2Headers {
    proof: ProofScope,
    headers: DeviceTable<F128>,
    live: [u32; 2],
}

#[derive(Debug)]
pub struct SessionResources<'a> {
    #[cfg(any(test, feature = "test-utils"))]
    session_id: u64,
    #[cfg(any(test, feature = "test-utils"))]
    diagnostic: AtomicBool,
    context: ProofContext,
    shape: &'a Shape,
    oracles: Option<&'a CudaSession<'a>>,
    /// Staged ingresses, device commits, device openings, device outer runs,
    /// device trace expansions, device router batches, and resident outer runs.
    work: [AtomicUsize; 8],
    /// The process telemetry when the session opened.
    started: DeviceTelemetry,
    proofs: Arc<Mutex<History>>,
    /// The telemetry of each tracked stage, indexed like `work`.
    stages: Mutex<[DeviceTelemetry; 7]>,
    /// The memory batches' counters and staged program image.
    memory: MemoryState,
    bitz_runs: AtomicUsize,
    strict_bigint: Arc<Mutex<Option<StrictBigintState>>>,
    strict_bigint_source: Mutex<Option<ResidentBigintPayloads>>,
    placed_sparse: Mutex<Option<PlacedLease>>,
    placed_carry: Mutex<Option<PlacedCarry>>,
    resident_slots_prefix: Mutex<Option<(ProofScope, ResidentPrefixTables)>>,
    resident_cycles: Mutex<Option<(ProofScope, Vec<ResidentCycleAttachment>)>>,
    resident_bigint: Mutex<Option<Arc<ResidentBigintSession>>>,
    /// Already device-resident Xbigint port history captured from Stage A
    /// replay for zero-upload automatic promotion in `promote_strict_bigint_resident`.
    resident_replay_bigint: Mutex<Option<ResidentReplayBigint>>,
    /// Pre-attached device-resident Keccak header table (`[Header; capacity]`) and
    /// live record counts per partition for zero-upload cooperative Keccak callbacks.
    resident_k2_headers: Mutex<Option<ResidentK2Headers>>,
    /// Already device-resident Keccak port history captured from Stage A
    /// replay for on-device Keccak header projection and `attach_resident_k2_headers`.
    resident_replay_keccak: Mutex<Option<ResidentReplayKeccak>>,
    reduce_runs: AtomicUsize,
    /// Committed rows kept for expansion or cycle reduction.
    staged: Mutex<Option<StagedRows>>,
    /// Compact ingress pre-staged into the dead tail of the previous cut's arena.
    #[cfg(feature = "cuda")]
    staged_ingress: Mutex<Option<StagedIngress>>,
    /// Gate signaled when this cut finishes consuming or draining `staged_ingress`.
    #[cfg(feature = "cuda")]
    expand_gate: Mutex<Option<Arc<ReduceGate>>>,
    /// Gate signaled when this cut's `REDUCE_CYCLES` finishes on `device.compute`.
    #[cfg(feature = "cuda")]
    reduce_gate: Mutex<Option<Arc<ReduceGate>>>,
    /// Looks up the live oracle's lease for the record reduction.
    record_rows: Mutex<Option<Weak<RecordRows>>>,
    /// The expanded trace, from the outer override until the next write that
    /// may reuse its memory. The WHIR workspace refers to this slot.
    expanded: Arc<ExpansionSlot>,
    /// Independently reserved replay invocation for the active proof's crossing maps.
    replay_invocation: Mutex<Option<(ProofScope, u64)>>,
    /// Validated replay crossing bitmaps published for the active proof's routers.
    crossings: Mutex<Option<CrossingMaps>>,
    /// Pre-built device-resident prefix pairs for the active proof's `router.slots`.
    resident_prefix: Mutex<Option<(ProofScope, DeviceTable<F128>, ResidentGatherPlan)>>,
    /// Device-resident projected cycle weights for the active proof's `router.cycles`.
    projected_weights: Mutex<Option<(ProofScope, ProjectedCycleWeights)>>,
    snapshots: Arc<SnapshotRegistry>,
    program_statics: OnceLock<ProgramStatics>,
    host_scratch: Arc<HostScratch>,
    stream: Option<Arc<StreamInputs>>,
    early_prebuild: Arc<Mutex<Option<EarlyPrebuildSlot>>>,
    resident_state: Mutex<ResidentSessionState>,
    release_completions: Mutex<StrictReleaseTracker>,
}

impl SessionResources<'_> {
    pub(in crate::backend) fn clear_all_compact_ports(&self) {
        self.shape.memory_layouts().clear_compact_ports();
        for layout in self.shape.continuation_memory_layouts() {
            layout.clear_compact_ports();
        }
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn set_staged_ingress(
        &self,
        staged: Option<StagedIngress>,
        expand_gate: Option<Arc<ReduceGate>>,
    ) {
        *self
            .staged_ingress
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = staged;
        *self
            .expand_gate
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = expand_gate;
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn set_reduce_gate(&self, gate: Option<Arc<ReduceGate>>) {
        *self
            .reduce_gate
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = gate;
    }

    pub(super) fn mark_host_quiet(&self) {
        #[cfg(feature = "cuda")]
        if let Some(gate) = self
            .reduce_gate
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
        {
            gate.mark_host_quiet();
        }
        if let Some(stream) = self.stream.as_ref() {
            stream.set_host_quiet(true);
        }
    }

    pub(crate) fn clear_early_prebuild(&self) {
        EarlyPrebuildSlot::clear(&self.early_prebuild);
    }
}

impl Drop for SessionResources<'_> {
    fn drop(&mut self) {
        if let Some(slot) = Arc::get_mut(&mut self.early_prebuild) {
            drop(
                slot.get_mut()
                    .unwrap_or_else(PoisonError::into_inner)
                    .take(),
            );
        } else {
            self.clear_early_prebuild();
        }
        #[cfg(feature = "cuda")]
        {
            if let Some(gate) = self
                .expand_gate
                .get_mut()
                .unwrap_or_else(PoisonError::into_inner)
                .take()
            {
                gate.cancel();
            }
            if let Some(gate) = self
                .reduce_gate
                .get_mut()
                .unwrap_or_else(PoisonError::into_inner)
                .take()
            {
                gate.cancel();
            }
        }
        self.clear_all_compact_ports();
    }
}

#[derive(Default, Debug)]
struct History {
    proofs: Vec<ProofExecution>,
    pending: Vec<ProofBinding>,
    bindings: Vec<Weak<ProofBinding>>,
    program: Option<[u8; 32]>,
}

/// CheckedInputs allocates a distinct shared I/O handle for each admission,
/// even for repeated proofs of the same statement. Weak retains its identity.
#[derive(Debug)]
pub struct ProofBinding {
    ram_ports: Mutex<ReadPorts>,
    compact_ports: Mutex<Option<CompactPortLease>>,
    proof: usize,
    #[cfg(any(test, feature = "test-utils"))]
    diagnostic: bool,
    admission: Weak<PublicIoMemory>,
    rows: Option<Weak<[BitsRow]>>,
    thread: ThreadId,
    program: [u8; 32],
    resident_generation: Option<u64>,
    resident_ready_event: Option<u64>,
    history: Weak<Mutex<History>>,
}

impl CudaSession<'_> {
    pub(crate) fn snapshots(&self) -> Arc<SnapshotRegistry> {
        Arc::clone(&self.snapshots)
    }

    pub(crate) fn early_prebuild_slot(&self) -> Weak<Mutex<Option<EarlyPrebuildSlot>>> {
        Arc::downgrade(&self.early_prebuild)
    }

    pub(crate) fn working_inputs(&self, shape: &Shape) -> Option<Arc<StreamInputs>> {
        let mut inputs = shape.stream_inputs()?;
        inputs.set_single_cut();
        inputs.share_statics(&self.program_statics);
        inputs.share_scratch(&self.host_scratch);
        Some(Arc::new(inputs))
    }

    /// Reserves replay targets before scatter and records
    /// `targets.invocation()` as the independent pre-scatter reservation for
    /// `identity.proof`, clearing any crossing maps from a prior attempt.
    pub fn reserve_replay_targets<'a>(
        &self,
        layout: &'a ReplayLayout,
        identity: HistoryIdentity,
    ) -> Result<ReplayTargets<'a>, ScheduleError> {
        let targets = layout.reserve(self.context(), identity)?;
        self.reserve_replay_invocation(identity.proof, targets.invocation());
        Ok(targets)
    }

    /// Records the independent pre-scatter replay invocation for `proof` and
    /// clears any crossing maps from a prior attempt so late publications from
    /// an earlier attempt cannot satisfy or clobber a retry's reservation.
    pub fn reserve_replay_invocation(&self, proof: ProofScope, invocation: u64) {
        let mut slot = self
            .replay_invocation
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        *slot = Some((proof, invocation));
        *self
            .crossings
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = None;
    }

    /// Returns the independent pre-scatter replay invocation reserved for `proof`.
    pub fn reserved_replay_invocation(&self, proof: ProofScope) -> Option<u64> {
        self.replay_invocation
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .filter(|(owner, _)| *owner == proof)
            .map(|(_, invocation)| invocation)
    }

    /// Publishes validated replay crossing bitmaps for the active proof's resident
    /// `router.slots` and `router.cycles` stages when `maps` matches the
    /// independent pre-scatter reservation. Never overwrites the reservation.
    pub fn publish_crossing_maps(&self, maps: CrossingMaps) {
        let reserved = self
            .replay_invocation
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if reserved
            .is_some_and(|(owner, inv)| owner == maps.identity().proof && inv == maps.invocation())
        {
            *self
                .crossings
                .lock()
                .unwrap_or_else(PoisonError::into_inner) = Some(maps);
        }
    }

    /// Validates the replay's `IndexedHistory` against `(expected, invocation, records, trace)`
    /// via [`CrossingMaps::from_history`] and publishes the crossing bitmaps when
    /// `invocation` matches the independent pre-scatter reservation for `expected.proof`.
    pub fn publish_history_crossings(
        &self,
        expected: HistoryIdentity,
        invocation: u64,
        records: [Option<(usize, usize)>; 2],
        history: &IndexedHistory,
        trace: &ExpandedTrace,
    ) -> Result<(), ScheduleError> {
        if self.reserved_replay_invocation(expected.proof) != Some(invocation) {
            return Err(ScheduleError::at(0, Failure::TableShape));
        }
        let maps = CrossingMaps::from_history(
            self.context(),
            expected,
            invocation,
            records,
            history,
            trace,
        )?;
        let reserved = self
            .replay_invocation
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if *reserved != Some((expected.proof, invocation)) {
            return Err(ScheduleError::at(0, Failure::TableShape));
        }
        *self
            .crossings
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some(maps);
        Ok(())
    }

    pub(crate) fn crossing_maps_for(&self, proof: ProofScope) -> Option<(CrossingMaps, u64)> {
        let reserved = self.reserved_replay_invocation(proof)?;
        let maps = self
            .crossings
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .filter(|maps| maps.identity().proof == proof)
            .cloned()?;
        Some((maps, reserved))
    }

    /// Returns published crossing maps for `proof`, or stages and publishes
    /// validated crossing bitmaps from `ram_ports` under the independent
    /// pre-scatter reservation when `CrossingUploadLayout` is declared.
    pub(crate) fn ensure_crossing_maps<S: BitsCommitmentScheme>(
        &self,
        proof: ProofScope,
        checked: &CheckedInputs<'_, S>,
        trace: &ExpandedTrace,
        ram_ports: &RamPortEvents,
    ) -> Result<Option<(CrossingMaps, u64)>, ScheduleError> {
        if let Some(existing) = self.crossing_maps_for(proof) {
            return Ok(Some(existing));
        }
        let declared = checked.families().straddle_records();
        if !checked.layout().configuration().zicclsm() && !declared.iter().any(Option::is_some) {
            return Ok(None);
        }
        let Some(upload) = self
            .shape
            .router_layouts_for(checked.families())
            .crossings
            .as_ref()
        else {
            return Ok(None);
        };
        let invocation = self
            .reserved_replay_invocation(proof)
            .ok_or_else(|| ScheduleError::at(0, Failure::TableShape))?;
        let layout = checked.layout();
        let preprocessing = checked.preprocessing();
        let identity = HistoryIdentity {
            proof,
            cut: checked.continuation().map_or(0, |c| u64::from(c.index())),
            generation: 0,
            statement: preprocessing.snapshot_key_digest(),
            program: *preprocessing.program().binding_digest(),
            descriptor: preprocessing.descriptor_digest().map_or([0; 32], |d| d.0),
            suite: preprocessing.hash_suite(),
            incoming: checked
                .continuation()
                .and_then(|c| c.snapshot_in())
                .map_or([0; 32], |s| s.root()),
            log_t: checked.log_T() as u32,
            address_bits: layout.ram_ra().iter().map(|c| u32::from(c.bits())).sum(),
            lowest_address: layout.lowest_address(),
        };
        let maps = upload.upload_from_ports(
            self.context(),
            identity,
            invocation,
            declared,
            ram_ports,
            trace,
        )?;
        self.publish_crossing_maps(maps.clone());
        Ok(Some((maps, invocation)))
    }

    /// Publishes pre-built device-resident prefix gather pairs for `proof`'s
    /// `router.slots` execution (`RouterSlotsProgram::run_resident_prefix`).
    pub fn publish_resident_prefix(
        &self,
        proof: ProofScope,
        fields: DeviceTable<F128>,
        plan: ResidentGatherPlan,
    ) -> Result<(), ScheduleError> {
        if fields.is_read_only() || !self.context().same_context(&fields.ctx) {
            return Err(ScheduleError::at(0, Failure::TableShape));
        }
        let mut slot = self
            .resident_prefix
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        *slot = Some((proof, fields, plan));
        Ok(())
    }

    pub(crate) fn take_resident_prefix(
        &self,
        proof: ProofScope,
    ) -> Option<(DeviceTable<F128>, ResidentGatherPlan)> {
        let mut slot = self
            .resident_prefix
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot.as_ref().is_some_and(|(owner, _, _)| *owner == proof) {
            slot.take().map(|(_, fields, plan)| (fields, plan))
        } else {
            None
        }
    }

    /// Compiles and launches the mapped gather projection on the session's declared
    /// `BridgeProjectionLayout`, publishing resident cycle weights for `proof`.
    #[expect(
        clippy::too_many_arguments,
        reason = "projection inputs and live/cycle extents"
    )]
    pub fn project_resident_gathers(
        &self,
        proof: ProofScope,
        gathers: &[SourceGather],
        alphas: &[F128],
        eq_bit: &DeviceTable<F128>,
        record_cycles: &DeviceTable<u32>,
        live_records: usize,
        cycles: usize,
    ) -> Result<ProjectedCycleWeights, BridgeError> {
        let layout = self
            .shape
            .router_layouts()
            .bridge_projection
            .as_ref()
            .ok_or(BridgeError::InvalidBuffer(
                "BridgeProjectionLayout not declared on Shape",
            ))?;
        let directory = MappedGatherDirectory::compile(gathers, alphas)?;
        let projected = layout.project(
            self.context(),
            &directory,
            eq_bit,
            record_cycles,
            live_records,
            cycles,
        )?;
        let mut slot = self
            .projected_weights
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        *slot = Some((proof, projected.clone()));
        Ok(projected)
    }

    /// Production projection helper for `router.cycles`: projects mapped bridge
    /// gathers onto `families`'s declared `BridgeProjectionLayout` and publishes
    /// the resulting resident cycle weights for `proof`.
    #[expect(
        clippy::too_many_arguments,
        reason = "projection inputs, family selector, and trace extent"
    )]
    pub(crate) fn project_resident_gathers_for(
        &self,
        proof: ProofScope,
        families: &FamilyDescriptor,
        gathers: &[SourceGather],
        alphas: &[F128],
        r_bit: &[F128],
        record_cycles: &[usize],
        cycles: usize,
    ) -> Result<ProjectedCycleWeights, BridgeError> {
        let layout = self
            .shape
            .router_layouts_for(families)
            .bridge_projection
            .as_ref()
            .ok_or(BridgeError::InvalidBuffer(
                "BridgeProjectionLayout not declared on Shape",
            ))?;
        let directory = MappedGatherDirectory::compile(gathers, alphas)?;
        let projected =
            layout.project_from_host(self.context(), &directory, r_bit, record_cycles, cycles)?;
        let mut slot = self
            .projected_weights
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        *slot = Some((proof, projected.clone()));
        Ok(projected)
    }

    /// Launches the declared 52-byte planar compact R0 -> R1 device bind.
    pub fn launch_compact_bridge_r1(
        &self,
        tables: &CompactR1Tables<'_>,
        pairs: usize,
    ) -> Result<(), BridgeError> {
        let layout = self.shape.router_layouts().bridge_compact.as_ref().ok_or(
            BridgeError::InvalidBuffer("CompactBridgeLayout not declared on Shape"),
        )?;
        layout.launch_r1(self.context(), tables, pairs)
    }

    /// Launches the declared compact R1 -> R2 device reconstruction and bind.
    pub fn launch_compact_bridge_r2(
        &self,
        tables: &CompactR2Tables<'_>,
        r2_pairs: usize,
    ) -> Result<(), BridgeError> {
        let layout = self.shape.router_layouts().bridge_compact.as_ref().ok_or(
            BridgeError::InvalidBuffer("CompactBridgeLayout not declared on Shape"),
        )?;
        layout.launch_r2(self.context(), tables, r2_pairs)
    }

    pub(crate) fn take_projected_weights(
        &self,
        proof: ProofScope,
    ) -> Option<ProjectedCycleWeights> {
        let mut slot = self
            .projected_weights
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot.as_ref().is_some_and(|(owner, _)| *owner == proof) {
            slot.take().map(|(_, weights)| weights)
        } else {
            None
        }
    }

    /// Drops the session's leases on the crossing maps. The plan keeps their
    /// tables through `router.cycles` and reuses the bytes from `memory.read` on.
    pub(crate) fn release_crossing_maps(&self) {
        *self
            .crossings
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = None;
    }

    pub(crate) fn clear_proof_router_state(&self) {
        *self
            .replay_invocation
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = None;
        self.release_crossing_maps();
        *self
            .resident_prefix
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = None;
        *self
            .resident_slots_prefix
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = None;
        *self
            .projected_weights
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = None;
        self.clear_all_compact_ports();
    }
}

/// The kernel launches and copies each of a session's overrides counted, as
/// [`DeviceTelemetry`] deltas summed over its calls. An override that fell
/// back to the CPU still adds whatever it enqueued before falling back.
///
/// Each delta counts work on the thread that ran the override.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StageTelemetry {
    pub ingress: DeviceTelemetry,
    pub commit: DeviceTelemetry,
    pub open: DeviceTelemetry,
    pub outer: DeviceTelemetry,
    pub router_slots: DeviceTelemetry,
    pub router_cycles: DeviceTelemetry,
}

/// How many times a session ran each override on the device rather than on
/// the CPU.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DeviceWork {
    pub ingress: usize,
    pub commits: usize,
    pub openings: usize,
    pub outer: usize,
}

impl CudaSession<'_> {
    /// Monotonic identifier unique to this session, guarding against stale receipts.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn session_id(&self) -> u64 {
        self.session_id
    }

    /// Returns whether this session collects diagnostic interval receipts.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn diagnostic(&self) -> bool {
        self.diagnostic.load(Ordering::Relaxed)
    }

    /// Toggles opt-in diagnostic interval collection on this session.
    /// Ordinary proving runs leave this false for zero instrumentation overhead.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn set_diagnostic(&self, enabled: bool) {
        self.diagnostic.store(enabled, Ordering::Relaxed);
    }

    pub fn context(&self) -> &ProofContext {
        &self.context
    }

    /// Reserves Stage A on this session's context (validating control bounds,
    /// the device fit against the installed plan and mandatory continuation stream,
    /// and claiming the sole WHIR workspace lease) before any device work runs.
    pub(crate) fn reserve_stage_a(
        &self,
        plan: PlanBinding,
        bounds: Rule49Bounds,
        mixed_stream: &MixedStreamAdmission,
        adapter: ReplayInputAdapter,
        raw_readers: RawReaderMask,
    ) -> Result<StageAReservation, PreparationError> {
        StageAReservation::reserve(
            &self.context,
            plan,
            bounds,
            mixed_stream,
            adapter,
            raw_readers,
        )
    }

    /// Constructs and issues an opaque production [`SourceTicket`] directly on
    /// this session from resident arena [`TableId`](crate::TableId)s without host
    /// witness arrays or crate-private reservation APIs.
    pub fn issue_resident_ticket(
        &self,
        spec: ResidentSourceSpec,
    ) -> Result<SourceTicket, PreparationError> {
        Ok(ResidentSourceTicket::from_resident(&self.context, spec)?.into_source_ticket())
    }

    /// Use this session view for one admitted proof. Its ticket replaces host
    /// trace ingress and cannot be reused, even if preparation fails.
    pub fn with_resident_replay(&self, ticket: SourceTicket) -> Self {
        Self {
            shared: Arc::clone(&self.shared),
            binding: None,
            source: TraceSource::Replay(Box::new(Mutex::new(Some(ticket)))),
        }
    }

    /// Prepares a scoped [`ResidentRowLease`] directly from a [`ResidentSourceTicket`]
    /// on this session by validating the device fit and mixed-stream admission, executing
    /// producer waits, mandatory indexed replay, every populated M/X ingress,
    /// and full-destination placement merge directly into WHIR's claimed rows
    /// without constructing host witness rows.
    pub fn prepare_resident_cut(
        &self,
        ticket: ResidentSourceTicket,
    ) -> Result<ResidentRowLease, PreparationError> {
        self.replay_cut(ticket, None).map(|(lease, _)| lease)
    }

    fn replay_cut(
        &self,
        ticket: ResidentSourceTicket,
        batch: Option<ReplayAdmission>,
    ) -> Result<(ResidentRowLease, ResidentReplayInputs), PreparationError> {
        let program = batch
            .as_ref()
            .map_or(ticket.plan.program_digest, |batch| batch.program);
        let cut = u32::try_from(ticket.replay.cut).ok();
        let integer = ticket
            .adapter
            .m_plan
            .as_ref()
            .is_some_and(|plan| plan.grid_count() != 0)
            || ticket
                .adapter
                .x_plan
                .as_ref()
                .is_some_and(|plan| plan.live() != 0);
        let lease = self.record_resident_replay_ingress(program, cut, integer, batch, || {
            let mut reservation = self.reserve_stage_a(
                ticket.plan,
                ticket.bounds,
                &ticket.mixed_stream,
                ticket.adapter,
                ticket.raw_readers,
            )?;
            self.clear_proof_router_state();
            self.clear_resident_bigint();
            self.clear_resident_k2_headers();
            reservation.wait_producer_events()?;
            telemetry::child(Stage::Expand, Producer::Batch, || {
                reservation.run_resident_replay(&ticket.replay)
            })?;
            if reservation.has_live_m_plan() {
                let m_buffers = ticket
                    .m_buffers
                    .as_ref()
                    .ok_or(PreparationError::Envelope {
                        reason: "populated MScatterPlan requires MStageBuffers",
                    })?;
                reservation.run_m_records(m_buffers)?;
            } else {
                reservation.verify_empty_m()?;
            }
            if reservation.has_x_plan() {
                let x_buffers = ticket
                    .x_buffers
                    .as_ref()
                    .ok_or(PreparationError::Envelope {
                        reason: "populated XIngressPlan requires XStageBuffers",
                    })?;
                reservation.run_x_ingress(x_buffers)?;
            }
            if reservation.has_merge_plan() {
                let merge_buffers =
                    ticket
                        .merge_buffers
                        .as_ref()
                        .ok_or(PreparationError::Envelope {
                            reason: "populated PlacementMergePlan requires MergeStageBuffers",
                        })?;
                reservation.run_placement_merge(merge_buffers)?;
            }
            reservation.finish(ticket.writer_output, ticket.continuation)
        })?;
        self.capture_resident_replay_families(&lease);
        self.record(0);
        Ok((lease, ticket.replay))
    }

    fn release_retired_front(&self) {
        // An abandoned arithmetic front can hold the last share besides
        // the expansion. Release it before WHIR checks for a new claim.
        drop(
            self.placed_sparse
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .take_if(|lease| lease.rows.rows.retired()),
        );
        drop(
            self.placed_carry
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .take_if(|carry| carry.retired()),
        );
        drop(
            self.strict_bigint
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .take_if(|state| state.invalidated()),
        );
    }

    fn capture_resident_replay_families(&self, lease: &ResidentRowLease) {
        let replayed = lease.replayed();
        let history = replayed.history();
        let identity = history.identity();
        let invocation = history.invocation();
        let failure = history.failure().clone();
        let mut bigint_classes = Vec::new();
        let mut keccak_parts = None;
        for family in replayed.families() {
            match family {
                FamilyHistory::Bigint { .. } => {
                    bigint_classes.push((family.clone(), failure.clone()));
                }
                FamilyHistory::Keccak(k) => {
                    keccak_parts.get_or_insert_with(Vec::new).push(k.clone());
                }
                FamilyHistory::EmptyKeccak(_) => {
                    let _ = keccak_parts.get_or_insert_with(Vec::new);
                }
                FamilyHistory::Crossing { .. } => {}
            }
        }
        if !bigint_classes.is_empty() {
            *self
                .resident_replay_bigint
                .lock()
                .unwrap_or_else(PoisonError::into_inner) = Some(ResidentReplayBigint {
                identity,
                invocation,
                classes: bigint_classes,
            });
        }
        if let Some(parts) = keccak_parts {
            *self
                .resident_replay_keccak
                .lock()
                .unwrap_or_else(PoisonError::into_inner) = Some(ResidentReplayKeccak {
                identity,
                parts,
                receipt: history.replay_receipt(),
            });
        }
    }

    pub fn device_work(&self) -> DeviceWork {
        let [ingress, commits, openings, outer, ..] = self
            .work
            .each_ref()
            .map(|count| count.load(Ordering::Relaxed));
        DeviceWork {
            ingress,
            commits,
            openings,
            outer,
        }
    }

    /// Everything counted since the session opened, including work outside
    /// its overrides (see [`StageTelemetry`] for the caveat on other threads).
    pub fn telemetry(&self) -> DeviceTelemetry {
        DeviceTelemetry::now().since(self.started)
    }

    /// The telemetry each override added so far.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn stage_telemetry(&self) -> StageTelemetry {
        let [ingress, commit, open, outer, _, router_slots, router_cycles] =
            *self.stages.lock().unwrap_or_else(PoisonError::into_inner);
        StageTelemetry {
            ingress,
            commit,
            open,
            outer,
            router_slots,
            router_cycles,
        }
    }

    /// How many times the session expanded the trace on the device.
    pub fn expansions(&self) -> usize {
        self.work[4].load(Ordering::Relaxed)
    }

    /// How many times the device outer batch used resident trace words.
    pub fn resident_outer_runs(&self) -> usize {
        self.work[RESIDENT_OUTER_WORK].load(Ordering::Relaxed)
    }

    /// The telemetry that trace expansion added so far.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn expand_telemetry(&self) -> DeviceTelemetry {
        self.stages.lock().unwrap_or_else(PoisonError::into_inner)[4]
    }

    /// Runs `read` on the trace words and bytecode index that the outer
    /// override expanded into the arena, or returns `None` before it ran, when
    /// it kept the CPU's words, or after they were released.
    ///
    /// Every write that may reuse the memory releases them: an opening,
    /// including [`FoldedWhirOracle::open`] called directly, a new WHIR claim
    /// and the outer override. Each waits for `read` to return first. The
    /// expanded trace holds the staged rows claim for the duration of `read`.
    /// Starting any of these operations, or calling this method, from `read`
    /// deadlocks.
    pub fn with_expanded_trace<R>(&self, read: impl FnOnce(&ExpandedTrace) -> R) -> Option<R> {
        let trace = self.expanded.lock().unwrap_or_else(PoisonError::into_inner);
        trace.as_ref().map(read)
    }

    fn with_proof_expansion<R>(
        &self,
        proof: ProofScope,
        read: impl FnOnce(Option<&ExpandedTrace>) -> Result<R, BinaryJoltProverError>,
    ) -> Result<R, BinaryJoltProverError> {
        let trace = self.expanded.lock().unwrap_or_else(PoisonError::into_inner);
        if trace
            .as_ref()
            .is_some_and(|trace| !trace.belongs_to_proof(proof))
        {
            return Err(device(FoldedWhirError::Binding));
        }
        read(trace.as_ref())
    }

    fn record(&self, index: usize) {
        let _ = self.work[index].fetch_add(1, Ordering::Relaxed);
    }

    /// Runs `body` and adds its telemetry delta to stage `index`.
    fn measure<R>(&self, index: usize, body: impl FnOnce() -> R) -> R {
        let before = DeviceTelemetry::local();
        let result = body();
        let delta = DeviceTelemetry::local().since(before);
        let mut stages = self.stages.lock().unwrap_or_else(PoisonError::into_inner);
        stages[index] = stages[index].plus(delta);
        result
    }
}

/// A session's trace oracle: the folded commit's resident rows and tree, or
/// the scheme's dispatch state when the trace committed on the CPU.
pub enum CudaOracle<S: BitsCommitmentProver> {
    Host {
        binding: Option<Arc<ProofBinding>>,
        state: S::DispatchState,
        /// Identifies the pending expansion without keeping the rows claimed.
        expansion_owner: Option<Arc<()>>,
        /// Keeps the committed tables resident while this oracle can use them.
        record_rows: Option<RecordRowsLease>,
    },
    Device(Box<DeviceOracle>),
}

pub struct DeviceOracle {
    binding: Option<Arc<ProofBinding>>,
    shape: CheckedCommitShape,
    oracle: FoldedWhirOracle,
}

impl<S: BitsCommitmentProver> CudaOracle<S> {
    fn binding(&mut self) -> &mut Option<Arc<ProofBinding>> {
        match self {
            Self::Host { binding, .. } => binding,
            Self::Device(device) => &mut device.binding,
        }
    }

    fn binding_ref(&self) -> Option<&Arc<ProofBinding>> {
        match self {
            Self::Host { binding, .. } => binding.as_ref(),
            Self::Device(device) => device.binding.as_ref(),
        }
    }

    fn device_shape(&self) -> Option<&CheckedCommitShape> {
        match self {
            Self::Host { .. } => None,
            Self::Device(device) => Some(&device.shape),
        }
    }
}

/// Rows that a [`CudaSession`]'s ingress staged into its arena's committed-rows
/// region. Only ingress creates them. They hold the session's WHIR claim until
/// the device commit moves it into the oracle, and a strong reference to the
/// host rows they copied, so the commit refuses them with any other session or
/// allocation.
pub struct CudaResidentRows {
    proof: Option<usize>,
    claimed: ClaimedRows,
    /// The staged host rows. Holding them keeps the allocation shared, so
    /// nothing changes it in place while the device copy is live, and a
    /// copy-on-write gives a new allocation that [`Self::matches`] refuses.
    host: Arc<[BitsRow]>,
}

fn device(error: impl StdError + Send + Sync + 'static) -> BinaryJoltProverError {
    BinaryJoltProverError::Device(Box::new(error))
}

/// The bodies of the [`ProvingBackend`] overrides, which wrap each in a
/// telemetry measurement.
impl CudaSession<'_> {
    /// Attaches device-resident Xbigint port views and arithmetic for `proof`:
    /// binds every `PortProjectionPlan` via `bind_port_views`, binds class-link
    /// scratch via `bind_link_scratch`, and wires automatic proof-time prefix/cycle
    /// staging and `bind_record_reductions` into this session. A second attachment
    /// is refused while the first is active.
    pub fn attach_resident_bigint<S: BitsCommitmentScheme>(
        &self,
        proof: ProofScope,
        checked: &CheckedInputs<'_, S>,
        views: Vec<ResidentBigintPortView>,
        expected_identity: HistoryIdentity,
        expected_invocation: u64,
        arithmetic: Option<ResidentArithmetic>,
    ) -> Result<ResidentBigintSource, BigintScheduleError> {
        let layout =
            self.shape
                .bigint_ports_for(checked.families())
                .ok_or(BigintScheduleError::Shape(
                    "shape missing declared bigint ports layout",
                ))?;
        let placement = checked
            .families()
            .bigint_placement()
            .ok_or(BigintScheduleError::Shape("missing bigint placement"))?;
        // Cleanup is keyed by history and invocation, which a retry can repeat.
        // Hold the slot through publication so only one attempt can own cleanup.
        let mut slot = self
            .resident_bigint
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot.is_some() {
            return Err(BigintScheduleError::Shape(
                "resident bigint ports already attached",
            ));
        }
        // A failed attachment can already have published some class bindings.
        let session_state = Arc::new(ResidentBigintSession::new(
            proof,
            views.clone(),
            expected_identity,
            expected_invocation,
            layout.bytecode_plans.clone(),
        ));
        layout
            .bytecode_plans
            .bind_port_views(&views, expected_identity, expected_invocation)?;
        let bridge = ResidentBridge::with_arithmetic(placement, views, arithmetic)?;
        bridge.bind_link_scratch(
            self.context.clone(),
            expected_identity,
            expected_invocation,
            layout.link_scratch,
        )?;
        bridge.bind_session(Arc::downgrade(&session_state))?;
        let bridge = Arc::new(bridge);
        session_state.bind_source(*placement.counts(), Arc::clone(&bridge));
        *slot = Some(session_state);
        Ok(ResidentBigintSource::new(*placement.counts(), bridge))
    }

    pub(in crate::backend) fn is_resident_proof(&self) -> bool {
        self.binding
            .as_ref()
            .is_some_and(|binding| binding.resident_generation.is_some())
    }

    /// Attaches device-resident Keccak headers and per-partition live counts for
    /// `proof` so cooperative `memory.bytecode` Keccak callbacks execute with zero
    /// host header reconstruction or upload.
    pub fn attach_resident_k2_headers(
        &self,
        proof: ProofScope,
        headers: DeviceTable<F128>,
        live: [u32; 2],
    ) -> Result<(), ScheduleError> {
        if !self.context.same_context(&headers.ctx) {
            return Err(ScheduleError::at(0, Failure::TableShape));
        }
        *self
            .resident_k2_headers
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some(ResidentK2Headers {
            proof,
            headers,
            live,
        });
        Ok(())
    }

    pub(in crate::backend) fn has_resident_k2_source(&self, proof: ProofScope) -> bool {
        self.resident_k2_headers
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .is_some_and(|entry| entry.proof == proof)
            || self
                .resident_replay_keccak
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .as_ref()
                .is_some_and(|entry| entry.identity.proof == proof)
    }

    #[cfg(any(feature = "cuda", feature = "test-utils"))]
    pub(crate) fn resident_k2_headers(
        &self,
        proof: ProofScope,
    ) -> Option<(DeviceTable<F128>, [u32; 2])> {
        self.resident_k2_headers
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .filter(|entry| entry.proof == proof)
            .map(|entry| (entry.headers.clone(), entry.live))
    }

    pub(in crate::backend) fn clear_resident_k2_headers(&self) {
        let _ = self
            .resident_k2_headers
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        let _ = self
            .resident_replay_keccak
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
    }

    #[cfg(any(feature = "cuda", feature = "test-utils"))]
    pub(in crate::backend) fn resident_replay_keccak(
        &self,
        proof: ProofScope,
    ) -> Option<ResidentReplayKeccak> {
        self.resident_replay_keccak
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .filter(|entry| entry.identity.proof == proof)
            .cloned()
    }

    pub(in crate::backend) fn release_compact_ports(&self, families: &FamilyDescriptor) {
        if let Some(binding) = &self.binding {
            drop(
                binding
                    .compact_ports
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .take(),
            );
        }
        self.shape
            .memory_layouts_for(families)
            .clear_compact_ports();
    }

    pub(in crate::backend) fn compact_port_reservation(
        &self,
        families: &FamilyDescriptor,
        proof: ProofScope,
    ) -> Option<(CompactPortIdentity, u64)> {
        self.shape
            .memory_layouts_for(families)
            .compact_port_reservation(proof)
    }

    #[cfg(all(test, feature = "test-utils"))]
    pub(in crate::backend) fn compact_port_ingress(
        &self,
        families: &FamilyDescriptor,
        expected: CompactPortIdentity,
        invocation: u64,
    ) -> Result<CompactPortIngress, ScheduleError> {
        self.shape
            .memory_layouts_for(families)
            .compact_port_ingress(expected, invocation)
    }

    pub(in crate::backend) fn take_compact_port_ingress(
        &self,
        families: &FamilyDescriptor,
        expected: CompactPortIdentity,
        invocation: u64,
    ) -> Result<CompactPortIngress, ScheduleError> {
        self.shape
            .memory_layouts_for(families)
            .take_compact_port_ingress(expected, invocation)
    }

    pub(in crate::backend) fn take_resident_replay_bigint(
        &self,
        proof: ProofScope,
    ) -> Option<ResidentReplayBigint> {
        let mut slot = self
            .resident_replay_bigint
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot
            .as_ref()
            .is_some_and(|entry| entry.identity.proof == proof)
        {
            slot.take()
        } else {
            None
        }
    }

    #[cfg(all(test, not(feature = "cuda"), feature = "test-utils"))]
    pub(in crate::backend) fn seed_resident_replay_bigint_for_test(
        &self,
        replay: ResidentReplayBigint,
    ) {
        *self
            .resident_replay_bigint
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some(replay);
    }

    pub(crate) fn resident_bigint_session(
        &self,
        proof: ProofScope,
    ) -> Option<Arc<ResidentBigintSession>> {
        self.resident_bigint
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .filter(|s| s.proof() == proof)
            .cloned()
    }

    fn clear_attached_bigint(&self, scope: Option<ProofScope>) {
        if let Some(previous) = self
            .resident_bigint
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take_if(|state| scope.is_none_or(|proof| state.proof() == proof))
        {
            drop(self.take_resident_slots_prefix(previous.proof()));
            drop(self.take_resident_cycles(previous.proof()));
            previous.clear_bindings();
        }
    }

    pub(in crate::backend) fn clear_resident_bigint(&self) {
        self.clear_attached_bigint(None);
        let _ = self
            .resident_replay_bigint
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
    }

    fn bind_whir_program<S: BitsCommitmentScheme>(
        &self,
        checked: &CheckedInputs<'_, S>,
    ) -> Result<(), BinaryJoltProverError> {
        let preprocessing = checked.preprocessing();
        if let Some(key) = preprocessing.key() {
            let mut bytes = Vec::new();
            StaticWire::write(key.static_key(), &mut bytes);
            let geometry = key.metadata().geometry;
            let expected = <WhirCommitment as StaticWire>::read(&bytes, geometry)
                .ok_or_else(|| device(FoldedWhirError::Binding))?;
            self.context
                .whir_workspace()
                .bind_program(
                    *preprocessing.program().binding_digest(),
                    geometry,
                    key.hash_suite(),
                    expected.root,
                )
                .map_err(device)?;
        }
        Ok(())
    }

    fn oracle_proof_scope<S: BitsCommitmentProver>(
        &self,
        oracle: &CudaOracle<S>,
    ) -> Option<ProofScope> {
        let binding = oracle
            .binding_ref()
            .filter(|b| b.history.ptr_eq(&Arc::downgrade(&self.proofs)))?;
        self.proofs
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .proofs
            .get(binding.proof)
            .and_then(|report| report.scope)
    }

    pub(super) fn is_strict(&self) -> bool {
        self.shape.requires_device() || self.shape.is_strict_release() || self.has_strict_bigint()
    }
    pub(crate) fn resident_session_binding(&self) -> ResidentSessionBinding {
        let state = self
            .resident_state
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        ResidentSessionBinding {
            owner_id: state.owner_id,
            arena_id: state.arena_id,
            active_generation: state.active_generation,
            poisoned: state.poisoned.contains(&state.active_generation),
            ready_events: state.ready_events.iter().copied().collect(),
        }
    }

    pub(crate) fn begin_resident_generation(
        &self,
        generation: u64,
        ready_event: u64,
    ) -> Result<ResidentSessionBinding, FoldedWhirError> {
        if generation == 0 || ready_event == 0 {
            return Err(FoldedWhirError::Binding);
        }
        let mut state = self
            .resident_state
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if state.poisoned.contains(&generation) {
            return Err(FoldedWhirError::Binding);
        }
        self.release_completions
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .reset_for_generation(generation)?;
        state.active_generation = generation;
        state.ready_events.clear();
        let _ = state.ready_events.insert(ready_event);
        Ok(ResidentSessionBinding {
            owner_id: state.owner_id,
            arena_id: state.arena_id,
            active_generation: state.active_generation,
            poisoned: false,
            ready_events: state.ready_events.iter().copied().collect(),
        })
    }

    pub(crate) fn poison_resident_generation(&self, generation: u64) {
        let mut state = self
            .resident_state
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let _ = state.poisoned.insert(generation);
        self.release_completions
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .poison(generation);
    }

    pub(super) fn fail_device_stage(&self, stage: &'static str) -> BinaryJoltProverError {
        telemetry::decline(stage, true);
        self.invalidate_strict_bigint();
        let generation = self.resident_session_binding().active_generation;
        if generation != 0 {
            self.poison_resident_generation(generation);
        }
        device(CapabilityMiss::Stage { stage })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "the outer session also carries a resident trace"
    )]
    fn prove_outer<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        witness: BinaryWitnessView<'_>,
        transcript: &mut T,
        vectors: &mut VectorProver,
        expanded: Option<&ExpandedTrace>,
        wire: &mut WireOutput,
        _sends: &mut ClearSends,
    ) -> Result<Output, BinaryJoltProverError> {
        const BATCH: Host = Host::Outer;
        let placed = {
            let mut pending = self
                .placed_sparse
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            if pending.as_ref().is_some_and(|lease| {
                !expanded
                    .zip(checked.families().integer_placement())
                    .is_some_and(|(trace, placement)| {
                        lease.rows.matches(
                            &self.context,
                            trace,
                            placement,
                            kernels.session().proof_scope(),
                        )
                    })
            }) {
                return Err(device(BitzError::Shape));
            }
            pending.take()
        };
        let products = self.shape.outer_products_for(checked.families());
        if !checked.families().binary().is_empty() && products.is_none() {
            if placed.is_some() {
                self.invalidate_strict_bigint();
                return Err(device(BitzError::Shape));
            }
            return Err(self.fail_device_stage("spartan.outer"));
        }
        let (batch, challenges, plan) = spartan_outer::draw_stream(
            checked,
            kernels,
            transcript,
            vectors,
            wire,
            placed.is_some(),
        )?;
        telemetry::phase(Phase::Drawn);
        let mut members = kernels
            .apply_state(TakeHosted(BATCH))
            .map_err(self::device)?;
        let bitz = self.shape.bitz_layouts_for(checked.families());
        if placed.is_some() && bitz.is_none() {
            return Err(device(BitzError::Shape));
        }
        let admission = match (placed.as_ref(), bitz) {
            (Some(lease), Some(layouts)) => Some(PlacedOuterAdmission {
                has_writer: lease.writer.is_some(),
                has_sparse: !layouts.sparse.is_empty(),
                has_auxiliary: layouts.auxiliary_whir().is_some(),
                has_outer: self.shape.outer_layout().is_some(),
                cuda: cfg!(feature = "cuda"),
            }),
            _ => None,
        };
        let supported = match products {
            Some(plan) => {
                let specs = members
                    .iter()
                    .filter(|member| member.outer_product().is_none())
                    .map(|member| member.device_spec());
                plan.accepts(&members) && admission.is_none_or(|guard| guard.admits(specs))
            }
            None => match admission {
                Some(guard) => guard.admits(members.iter().map(|member| member.device_spec())),
                None if bitz.is_some() => members.iter().all(|member| {
                    matches!(
                        member.device_spec(),
                        Some(HostedDeviceSpec::Sparse(_) | HostedDeviceSpec::ResidentAuxiliary)
                    )
                }),
                None => members.is_empty(),
            },
        };
        if !supported
            || (!members.is_empty()
                && (self.shape.outer_layout().is_none() || !cfg!(feature = "cuda")))
        {
            return Err(self.fail_device_stage("spartan.outer"));
        }
        let layout = self.shape.outer_layout();
        let duplex = transcript
            .device_duplex()
            .map_err(|error| BinaryJoltProverError::Device(Box::new(error)))?;
        let (Some(layout), Some(_)) = (layout, duplex) else {
            return Err(self.fail_device_stage("spartan.outer"));
        };
        let sparse = if let Some(bitz) = bitz {
            let records = if let Some(rows) = placed.as_ref() {
                Some(SparseRecords::Placed(rows))
            } else {
                if !bitz.sparse.is_empty() {
                    return Err(self.fail_device_stage("bitz.sparse"));
                }
                None
            };
            outer::sparse::lower(&self.context, &mut members, &bitz.sparse, records)
                .map_err(device)?
        } else {
            None
        };
        let Some((trace, expand_layout)) = expanded.zip(self.shape.expand_layout()) else {
            return Err(self.fail_device_stage("cuda.outer.split"));
        };
        let crossings = if checked.layout().configuration().zicclsm() {
            self.ensure_crossing_maps(
                kernels.session().proof_scope(),
                checked,
                trace,
                witness.ram_port_events(),
            )
            .map_err(device)?
        } else {
            None
        };
        let resident = ResidentOuter {
            stream: self.stream.as_deref(),
            trace,
            planned: expand_layout.outer(),
            layout: witness.layout(),
            bytecode: witness.bytecode().rows(),
            crossings,
        };
        let outer_proof = layout
            .prove(
                &self.context,
                &batch,
                &challenges,
                &plan,
                witness.cycle_count(),
                transcript.integer_prover_transcript(),
                resident,
                &mut members,
                sparse,
                products,
                wire,
            )
            .map_err(|error| match error {
                OuterError::Lane(error) => *error,
                error => BinaryJoltProverError::Device(Box::new(error)),
            })?;
        let Some(result) = outer_proof else {
            return Err(self.fail_device_stage("spartan.outer"));
        };
        if let Some(lease) = placed {
            self.retain_placed(lease).map_err(device)?;
        }
        telemetry::phase(Phase::Publication);
        kernels
            .apply_state(PublishHosted {
                batch: BATCH,
                outcomes: result.outcomes,
            })
            .map_err(self::device)?;
        self.record(3);
        self.record(RESIDENT_OUTER_WORK);
        Ok(result.proof.1)
    }
}

#[derive(Clone, Copy)]
struct PlacedOuterAdmission {
    has_writer: bool,
    has_sparse: bool,
    has_auxiliary: bool,
    has_outer: bool,
    cuda: bool,
}

impl PlacedOuterAdmission {
    // A placed M cut with no sparse members leaves its auxiliary reduction on
    // the hosted outer queue; all other hosted members require refusal.
    fn admits<'a>(self, specs: impl IntoIterator<Item = Option<HostedDeviceSpec<'a>>>) -> bool {
        fn is_resident_auxiliary(spec: Option<HostedDeviceSpec<'_>>) -> bool {
            matches!(spec, Some(HostedDeviceSpec::ResidentAuxiliary))
        }

        let mut specs = specs.into_iter();
        let Some(first) = specs.next() else {
            return true;
        };
        !self.has_writer
            && !self.has_sparse
            && self.has_auxiliary
            && self.has_outer
            && self.cuda
            && is_resident_auxiliary(first)
            && specs.all(is_resident_auxiliary)
    }
}

#[cfg(all(test, not(feature = "cuda")))]
#[path = "backend/tests/stub.rs"]
mod tests;

#[cfg(test)]
mod proof_tests {
    use super::{observe_batch, telemetry, PlacedOuterAdmission, Producer, Stage};
    use binary_jolt_prover::stages::hosted::device::HostedDeviceSpec;

    // keep: (b) even a nested submission inside a witness producer counts only once.
    #[test]
    fn nested_batches_do_not_charge_the_parent_producer() {
        let (_, events) = observe_batch(Stage::Bitz, || {
            telemetry::child(Stage::Bitz, Producer::WitnessPayload, || {
                telemetry::called("bjg_payload");
                let (_, inner) = observe_batch(Stage::Commit, || {
                    telemetry::called("bjg_commit");
                    Ok::<(), ()>(())
                });
                assert_eq!(inner[0].traffic.launches, 1);
                Ok::<(), ()>(())
            })
        });
        assert_eq!(events.len(), 2);
        assert_eq!(events[0].traffic.launches, 1);
        assert_eq!(events[1].traffic.launches, 0);
    }

    // keep: (b) placed M without sparse members admits ResidentAuxiliary on CUDA and refuses other hosted members.
    #[test]
    fn placed_outer_admits_sparse_free_resident_auxiliary() {
        fn case(
            has_writer: bool,
            has_sparse: bool,
            has_auxiliary: bool,
            has_outer: bool,
            cuda: bool,
        ) -> PlacedOuterAdmission {
            PlacedOuterAdmission {
                has_writer,
                has_sparse,
                has_auxiliary,
                has_outer,
                cuda,
            }
        }

        let aux = || [Some(HostedDeviceSpec::ResidentAuxiliary)];
        let ok = case(false, false, true, true, true);
        assert!(ok.admits(aux()));
        assert!(case(true, true, true, true, true).admits(std::iter::empty()));
        for (writer, sparse, has_aux, outer, cuda) in [
            (true, false, true, true, true),
            (false, true, true, true, true),
            (false, false, false, true, true),
            (false, false, true, false, true),
            (false, false, true, true, false),
        ] {
            assert!(!case(writer, sparse, has_aux, outer, cuda).admits(aux()));
        }
        assert!(!ok.admits([None]));
        assert!(!ok.admits([Some(HostedDeviceSpec::ResidentAuxiliary), None]));
    }
}

#[cfg(test)]
#[path = "backend/tests/resident.rs"]
mod resident_tests;

#[cfg(test)]
#[path = "backend/tests/admission.rs"]
mod admission_tests;
