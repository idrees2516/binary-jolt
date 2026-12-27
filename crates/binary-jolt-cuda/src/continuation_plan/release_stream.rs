//! Strict release continuation stream planning for mask-63
//! (`Configuration::ALL_ON.with(Addon::Xbigint)`) and the strict release ladder
//! (`17 -> 19 -> 51 -> 63`) under `DescriptorPolicy::release()`, returning a
//! direct device [`CudaSession`] with zero CPU fallback.

use std::{
    error::Error,
    mem, slice,
    sync::{Arc, Mutex, PoisonError, Weak},
};

#[cfg(feature = "cuda")]
use binary_jolt_arith::family::segments::Rect;
use binary_jolt_arith::Configuration;
#[cfg(feature = "cuda")]
use binary_jolt_prover::continuation::CompactIngressSource;
use binary_jolt_prover::{
    continuation::AssembledChunk, plane::BinaryJoltWitness, prover::ProverPreprocessing,
};
use binary_jolt_verifier::{
    admission::{
        descriptor::{rows, DescriptorDigest},
        DescriptorPolicy,
    },
    advice::AdviceRegion,
    commitment::StaticGeometry,
    continuation::Role,
    key::ProgramKey,
    proof,
    statement::FamilyDescriptor,
    whir::{params::ParameterSet, WhirBits},
    HashSuite,
};

use super::{trace_commits, AdvisedCut, SNAPSHOT_SLOTS};
#[cfg(feature = "cuda")]
use crate::device::{
    whir::{PendingIngress, ReduceGate, StagedIngressTarget},
    DeviceInner,
};
use crate::{
    capability::{strict_release_configuration_capability, RELEASE_CONFIGURATION},
    device::{
        device_free_bytes, whir, ArenaPlan, DeviceHandles, EarlyPrebuildSlot, ExpandCapacity,
        StreamArtifacts, StreamInputs, ALIGN, DEVICE_BYTES,
    },
    fits, virtual_operand_capability, CapabilityMiss, ContinuationPlanError, CudaBackend,
    CudaSession, GpuError, Refusal, Shape,
};

// Headroom below DEVICE_BYTES for CUDA context, modules, streams, and graphs (~743 MiB on 5090).
const STREAM_WORKING_HEADROOM: u64 = 1 << 30;
// Free VRAM kept below live cudaMemGetInfo after snapshot pre-allocation.
const STREAM_FREE_RESERVE: u64 = 512 << 20;

pub(crate) fn working_envelope_bytes(
    plan_bytes: u64,
    oracle_bytes: u64,
    has_output: bool,
    device_free: Option<u64>,
) -> u64 {
    if !has_output {
        return plan_bytes;
    }
    let budget_cap = (DEVICE_BYTES - STREAM_WORKING_HEADROOM).saturating_sub(oracle_bytes);
    let cap = device_free.map_or(budget_cap, |free| {
        budget_cap.min(free.saturating_sub(STREAM_FREE_RESERVE))
    });
    let cap_aligned = cap - (cap % ALIGN);
    plan_bytes
        .saturating_mul(2)
        .min(cap_aligned)
        .max(plan_bytes)
}

// Excludes index, role, and snapshot, which are validated per cut without changing the working layout.
#[derive(Clone, Debug, PartialEq, Eq)]
struct CutPlanKey {
    program: [u8; 32],
    descriptor: DescriptorDigest,
    suite: HashSuite,
    configuration: Configuration,
    geometry: StaticGeometry,
    bytecode_rows: usize,
    log_t: u8,
    oracle_bytes: u64,
    families: FamilyDescriptor,
}

#[derive(Debug)]
pub(crate) struct CompiledCut {
    pub(crate) shape: Shape,
    pub(crate) arena: ArenaPlan,
    #[cfg(feature = "cuda")]
    rects: Vec<Rect>,
}

#[derive(Debug, Default)]
pub(crate) struct CutPlanCache {
    entries: Vec<(CutPlanKey, Arc<CompiledCut>)>,
    artifacts: StreamArtifacts,
}

impl CutPlanCache {
    pub(crate) fn plan_working(
        &mut self,
        preprocessing: &ProverPreprocessing<WhirBits>,
        log_t: u8,
        index: usize,
        role: Role,
        cut: &AdvisedCut,
        oracle_bytes: u64,
    ) -> Result<Arc<CompiledCut>, Box<dyn Error>> {
        let key = StrictReleaseStreamPlan::validated_key(preprocessing)?;
        StrictReleaseStreamPlan::validate_cut(log_t, preprocessing, key, index, role, cut)?;
        let verifier = preprocessing.verifier();
        let configuration = preprocessing.bytecode().configuration();
        let plan_key = CutPlanKey {
            program: *verifier.program().binding_digest(),
            descriptor: key.descriptor_digest(),
            suite: verifier.hash_suite(),
            configuration,
            geometry: key.metadata().geometry,
            bytecode_rows: preprocessing.bytecode().rows().len(),
            log_t,
            oracle_bytes,
            families: cut.families.clone(),
        };
        if let Some((_, compiled)) = self.entries.iter().find(|(entry, _)| *entry == plan_key) {
            return Ok(Arc::clone(compiled));
        }
        let plan = StrictReleaseStreamPlan::compile(
            log_t,
            preprocessing,
            key,
            slice::from_ref(cut),
            Layout::Working { oracle_bytes },
            &mut self.artifacts,
        )?;
        let compiled = Arc::new(CompiledCut {
            shape: plan.shape,
            arena: plan.arena,
            #[cfg(feature = "cuda")]
            rects: cut.families.placement().rects().to_vec(),
        });
        self.entries.push((plan_key, Arc::clone(&compiled)));
        Ok(compiled)
    }
}

#[cfg(test)]
impl CutPlanCache {
    pub(crate) fn entry_count(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn artifact_counts(&self) -> (usize, usize, usize) {
        self.artifacts.counts()
    }
}

/// Device arena plan for a strict release continuation stream across masks
/// `0, 1, 4, 5` and `17 -> 19 -> 51 -> 63` in both `Sha3_256` and `Keccak256`.
pub struct StrictReleaseStreamPlan {
    shape: Shape,
    arena: ArenaPlan,
    cuts: Vec<FamilyDescriptor>,
    pub arena_bytes: u64,
    pub snapshot_log_words: Option<u8>,
}

#[derive(Clone, Copy)]
enum Layout {
    Whole(AdviceRegion),
    Working { oracle_bytes: u64 },
}

impl StrictReleaseStreamPlan {
    pub fn new(
        log_t: u8,
        preprocessing: &ProverPreprocessing<WhirBits>,
        advice: AdviceRegion,
        cuts: &[AdvisedCut],
    ) -> Result<Self, Box<dyn Error>> {
        let key = Self::validated_key(preprocessing)?;
        for (index, cut) in cuts.iter().enumerate() {
            let role = match (index == 0, index + 1 == cuts.len()) {
                (true, true) => Role::Single,
                (true, false) => Role::First,
                (false, false) => Role::Middle,
                (false, true) => Role::Last,
            };
            Self::validate_cut(log_t, preprocessing, key, index, role, cut)?;
        }
        let mut artifacts = StreamArtifacts::default();
        Self::compile(
            log_t,
            preprocessing,
            key,
            cuts,
            Layout::Whole(advice),
            &mut artifacts,
        )
    }

    fn validated_key(
        preprocessing: &ProverPreprocessing<WhirBits>,
    ) -> Result<&ProgramKey<WhirBits>, Box<dyn Error>> {
        Self::check_program(preprocessing)?;
        preprocessing
            .verifier()
            .key()
            .map(Arc::as_ref)
            .ok_or_else(|| CapabilityMiss::Continuation.into())
    }

    fn check_program(preprocessing: &ProverPreprocessing<WhirBits>) -> Result<(), Box<dyn Error>> {
        let verifier = preprocessing.verifier();
        let configuration = preprocessing.bytecode().configuration();
        strict_release_configuration_capability(configuration)?;
        if *verifier.admission().policy() != DescriptorPolicy::release() {
            return Err(CapabilityMiss::Configuration { configuration }.into());
        }
        if configuration == RELEASE_CONFIGURATION {
            let expected =
                rows::scoped_eth_block_for(RELEASE_CONFIGURATION, verifier.hash_suite())?;
            if verifier.registration()? != Some(&expected) {
                return Err(CapabilityMiss::Configuration { configuration }.into());
            }
        }
        Ok(())
    }

    fn validate_cut(
        log_t: u8,
        preprocessing: &ProverPreprocessing<WhirBits>,
        key: &ProgramKey<WhirBits>,
        index: usize,
        role: Role,
        cut: &AdvisedCut,
    ) -> Result<(), Box<dyn Error>> {
        let verifier = preprocessing.verifier();
        let configuration = preprocessing.bytecode().configuration();
        if cut.families.layout().configuration() != configuration
            || cut.families.log_T() != usize::from(log_t)
            || cut.families.registration_digest() != Some(key.descriptor_digest())
            || cut.families.layout().log_K_bytecode() != key.metadata().geometry.log_K_bytecode()
            || role.has_input() != (index != 0)
            || cut.snapshot.is_some() != role.has_output()
        {
            return Err(ContinuationPlanError::CutGeometry { index }.into());
        }
        proof::check_staged_frontend(verifier.program().shape(), &cut.families, role)?;
        Ok(())
    }

    fn compile(
        log_t: u8,
        preprocessing: &ProverPreprocessing<WhirBits>,
        key: &ProgramKey<WhirBits>,
        cuts: &[AdvisedCut],
        layout: Layout,
        artifacts: &mut StreamArtifacts,
    ) -> Result<Self, Box<dyn Error>> {
        let verifier = preprocessing.verifier();
        let configuration = preprocessing.bytecode().configuration();
        let max_rows = cuts
            .iter()
            .map(AdvisedCut::log_rows)
            .max()
            .ok_or(ContinuationPlanError::NoCuts)?;
        let commits = trace_commits(
            cuts,
            key.metadata().geometry,
            ParameterSet::default(),
            verifier.hash_suite(),
        )?;
        let sheet_bits = max_rows
            .checked_sub(usize::from(log_t))
            .ok_or(CapabilityMiss::Continuation)?;
        let sheets = 1_u32
            .checked_shl(u32::try_from(sheet_bits)?)
            .ok_or(CapabilityMiss::Continuation)?;
        let mut shape = Shape::new(u32::from(log_t), sheets, Vec::new());
        shape.commit_shapes_with_artifacts(&commits, Some(artifacts))?;
        let snapshot_log_words = cuts.iter().filter_map(|cut| cut.snapshot).max();
        match layout {
            Layout::Whole(advice) => {
                shape.continuation_advice(advice)?;
                if let Some(words) = snapshot_log_words {
                    let seams = cuts.len().saturating_sub(1);
                    shape.declare_snapshots(words, seams.min(SNAPSHOT_SLOTS))?;
                }
            }
            Layout::Working { oracle_bytes } => shape.external_oracles(oracle_bytes),
        }
        let cut_families: Vec<&FamilyDescriptor> = cuts.iter().map(|cut| &cut.families).collect();
        let capacity = ExpandCapacity::for_stream_descriptors(
            u32::from(log_t),
            configuration.zicclsm(),
            preprocessing.bytecode().rows().len(),
            &cut_families,
        );
        shape.outer(1 << log_t.saturating_sub(12).max(6))?;
        shape.declare_strict_release_stream(
            &cut_families,
            preprocessing.bytecode(),
            *verifier.program().binding_digest(),
            Some(key.descriptor_digest()),
            verifier.hash_suite(),
            configuration,
            artifacts,
        )?;
        shape.expand(capacity)?;
        shape.memory_image(key.metadata().geometry.log_image_words())?;
        let arena = fits(&shape)?;
        if commits.iter().any(|commit| !whir::admits(&arena, commit)) {
            return Err(CapabilityMiss::Continuation.into());
        }
        let arena_bytes = arena.bytes();
        Ok(Self {
            shape,
            arena,
            cuts: cuts.iter().map(|cut| cut.families.clone()).collect(),
            arena_bytes,
            snapshot_log_words,
        })
    }

    pub fn shape(&self) -> &Shape {
        &self.shape
    }

    pub fn cuts(&self) -> &[FamilyDescriptor] {
        &self.cuts
    }

    pub fn session<'a>(&'a self, backend: &'a CudaBackend) -> Result<CudaSession<'a>, GpuError> {
        backend.session(&self.shape)
    }
}

/// Request-local advice and seam storage, independent of the working trace.
pub struct ReleaseOracles {
    shape: Shape,
    backend: CudaBackend,
    max_log_words: u8,
}

impl ReleaseOracles {
    pub fn new(
        preprocessing: &ProverPreprocessing<WhirBits>,
        advice: AdviceRegion,
        max_log_words: u8,
    ) -> Result<Self, Box<dyn Error>> {
        StrictReleaseStreamPlan::check_program(preprocessing)?;
        let shape = Shape::release_oracles(preprocessing, advice)?;
        let backend = CudaBackend::new(0, &shape)?;
        Ok(Self {
            shape,
            backend,
            max_log_words,
        })
    }

    pub fn stream(&self, handles: DeviceHandles) -> Result<ReleaseStream<'_>, GpuError> {
        Ok(ReleaseStream {
            oracles: self.backend.session(&self.shape)?,
            oracle_bytes: self.backend.arena_bytes(),
            max_log_words: self.max_log_words,
            plans: Mutex::default(),
            #[cfg(feature = "cuda")]
            staging: IngressStagingSlot::default(),
            working: Mutex::new(WorkingArena::Handles(handles)),
        })
    }

    /// Consumes the oracle storage and verifies that no `ProofContext` clone
    /// survived past stream teardown and that the oracle device drained cleanly.
    pub fn finish(self) -> Result<(), GpuError> {
        self.backend.finish_idle()
    }
}

#[cfg(feature = "cuda")]
struct ActiveArena {
    chunk: usize,
    device: Arc<DeviceInner>,
    plan_bytes: u64,
    open_high_water: u64,
    gate: Arc<ReduceGate>,
    prior_expand: Option<Arc<ReduceGate>>,
}

#[cfg(feature = "cuda")]
#[derive(Default)]
struct StagingState {
    active: Option<ActiveArena>,
    pending: Option<PendingIngress>,
}

#[cfg(feature = "cuda")]
#[derive(Default)]
struct IngressStagingSlot(Mutex<StagingState>);

#[cfg(feature = "cuda")]
impl IngressStagingSlot {
    fn install_active(&self, active: ActiveArena) {
        let mut state = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(prev) = state.active.replace(active) {
            prev.gate.cancel();
            if let Some(expand) = prev.prior_expand {
                expand.cancel();
            }
        }
    }

    fn finish_active(&self, ok: bool) -> Option<PendingIngress> {
        let mut state = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(active) = state.active.take() {
            if ok {
                active.gate.mark_uncontended();
                active.gate.cancel_if_waiting();
                if let Some(expand) = active.prior_expand {
                    expand.cancel_if_waiting();
                }
            } else {
                active.gate.cancel();
                if let Some(expand) = active.prior_expand {
                    expand.cancel();
                }
            }
        }
        if ok {
            None
        } else {
            state.pending.take()
        }
    }

    fn take_pending(&self, cancel_active: bool) -> Option<PendingIngress> {
        let mut state = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if cancel_active {
            if let Some(active) = state.active.take() {
                active.gate.cancel();
                if let Some(expand) = active.prior_expand {
                    expand.cancel();
                }
            }
        }
        state.pending.take()
    }

    fn spawn_if_matching(&self, cut: &WorkingCut, source: CompactIngressSource) {
        let mut state = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if state.pending.is_some() {
            return;
        }
        let Some(active) = state.active.as_ref() else {
            return;
        };
        if active.chunk.checked_add(1) != Some(cut.index) {
            return;
        }
        let rects = if source.has_family() {
            cut.compiled.rects.clone()
        } else {
            Vec::new()
        };
        let target = StagedIngressTarget {
            chunk: cut.index,
            device: Arc::clone(&active.device),
            plan_bytes: active.plan_bytes,
            open_high_water: active.open_high_water,
            gate: Arc::clone(&active.gate),
            prior_expand: active.prior_expand.clone(),
        };
        state.pending =
            whir::spawn_staged_ingress(target, source, rects, cut.compiled.arena.upload_bytes());
    }
}

#[cfg(feature = "cuda")]
impl Drop for IngressStagingSlot {
    fn drop(&mut self) {
        drop(self.take_pending(true));
    }
}

#[cfg(feature = "cuda")]
struct ActiveArenaGuard<'a> {
    slot: &'a IngressStagingSlot,
    ok: bool,
}

#[cfg(feature = "cuda")]
impl<'a> ActiveArenaGuard<'a> {
    fn new(slot: &'a IngressStagingSlot, active: ActiveArena) -> Self {
        slot.install_active(active);
        Self { slot, ok: false }
    }

    fn mark_ok(&mut self) {
        self.ok = true;
    }
}

#[cfg(feature = "cuda")]
impl Drop for ActiveArenaGuard<'_> {
    fn drop(&mut self) {
        drop(self.slot.finish_active(self.ok));
    }
}

pub struct ReleaseStream<'a> {
    oracles: CudaSession<'a>,
    oracle_bytes: u64,
    max_log_words: u8,
    plans: Mutex<CutPlanCache>,
    // Declared before `working` so any staging worker is cancelled and joined
    // before `working` drops its parked `CudaBackend` or unused `DeviceHandles`.
    #[cfg(feature = "cuda")]
    staging: IngressStagingSlot,
    working: Mutex<WorkingArena>,
}

enum WorkingArena {
    Handles(DeviceHandles),
    Parked(CudaBackend),
    Closed(Option<GpuError>),
}

impl WorkingArena {
    fn record_fault(&mut self, error: &GpuError) {
        if !matches!(self, Self::Closed(Some(_))) {
            *self = Self::Closed(Some(error.clone()));
        }
    }

    fn close_live(&mut self, live: LiveWorking) -> Result<(), GpuError> {
        if let Err(error) = live.close() {
            self.record_fault(&error);
            return Err(error);
        }
        Ok(())
    }
}

enum LiveWorking {
    Handles(DeviceHandles),
    Parked(CudaBackend),
}

impl LiveWorking {
    fn close(self) -> Result<(), GpuError> {
        match self {
            Self::Handles(handles) => {
                drop(handles);
                Ok(())
            }
            Self::Parked(backend) => backend.finish_idle(),
        }
    }
}

pub struct WorkingCut {
    index: usize,
    role: Role,
    compiled: Arc<CompiledCut>,
    oracle_bytes: u64,
    inputs: Option<Arc<StreamInputs>>,
    early: Weak<Mutex<Option<EarlyPrebuildSlot>>>,
}

impl WorkingCut {
    /// Prepare compact replay inputs while the preceding cut owns the device.
    pub fn prepare_expansion(&self, witness: &BinaryJoltWitness) {
        if self.index == 0 {
            return;
        }
        if let (Some(inputs), Some(layout)) = (&self.inputs, self.compiled.shape.expand_layout()) {
            if let Some(early) = self.early.upgrade() {
                if EarlyPrebuildSlot::adopt(&early, self.index, inputs, witness) {
                    return;
                }
            }
            inputs.start_prebuild(layout, witness, self.index);
        }
    }
}

impl ReleaseStream<'_> {
    pub fn oracles(&self) -> &CudaSession<'_> {
        &self.oracles
    }

    /// Releases any parked working arena and the request-local oracle session
    /// (including snapshot registries, host scratch, and crossing maps),
    /// returning the first device teardown error if any fence, graph destroy,
    /// or CUDA free failed.
    pub fn finish(self) -> Result<(), GpuError> {
        let Self {
            oracles,
            #[cfg(feature = "cuda")]
            staging,
            working,
            ..
        } = self;
        #[cfg(feature = "cuda")]
        drop(staging);
        oracles.clear_early_prebuild();
        let working = working.into_inner().unwrap_or_else(PoisonError::into_inner);
        let mut first_error = None;
        match working {
            WorkingArena::Handles(handles) => drop(handles),
            WorkingArena::Parked(backend) => {
                if let Err(error) = backend.finish_idle() {
                    let _ = first_error.get_or_insert(error);
                }
            }
            WorkingArena::Closed(Some(error)) => {
                let _ = first_error.get_or_insert(error);
            }
            WorkingArena::Closed(None) => {}
        }
        let snapshots = oracles.snapshots();
        drop(oracles);
        if let Err(error) = snapshots.finish_checked() {
            let _ = first_error.get_or_insert(error);
        }
        drop(snapshots);
        first_error.map_or(Ok(()), Err)
    }

    fn oracle_budget(&self, role: Role) -> Result<u64, GpuError> {
        let snapshots = self
            .oracles
            .stream_snapshot_budget(role, self.max_log_words)?;
        self.oracle_bytes
            .checked_add(snapshots)
            .ok_or_else(|| Refusal::Overflow.into())
    }

    fn checked_oracle_budget(&self, role: Role, cut: &AdvisedCut) -> Result<u64, Box<dyn Error>> {
        virtual_operand_capability(&cut.families)?;
        if let Some(words) = cut.snapshot.filter(|&n| n > self.max_log_words) {
            return Err(format!(
                "snapshot exponent {words} exceeds the streaming limit {}",
                self.max_log_words
            )
            .into());
        }
        self.oracle_budget(role).map_err(Into::into)
    }

    /// Validates the cut's streaming limits and installs the stream's rotating
    /// snapshot arenas up front so later chunks never allocate mid-block.
    pub fn prepare_snapshot_slots(
        &self,
        role: Role,
        cut: &AdvisedCut,
    ) -> Result<(), Box<dyn Error>> {
        let _ = self.checked_oracle_budget(role, cut)?;
        Ok(())
    }

    pub fn plan_cut(
        &self,
        preprocessing: &ProverPreprocessing<WhirBits>,
        log_t: u8,
        index: usize,
        role: Role,
        cut: &AdvisedCut,
    ) -> Result<WorkingCut, Box<dyn Error>> {
        let oracle_bytes = self.checked_oracle_budget(role, cut)?;
        let compiled = self
            .plans
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .plan_working(preprocessing, log_t, index, role, cut, oracle_bytes)?;
        let inputs = self.oracles.working_inputs(&compiled.shape);
        let early = self.oracles.early_prebuild_slot();
        if index > 0 {
            if let (Some(inputs), Some(layout)) = (&inputs, compiled.shape.expand_layout()) {
                if let Some(slot) = early.upgrade() {
                    EarlyPrebuildSlot::register(&slot, index, inputs, layout);
                }
            }
        }
        Ok(WorkingCut {
            index,
            role,
            compiled,
            oracle_bytes,
            inputs,
            early,
        })
    }

    /// Packs and DMAs `chunk`'s compact ingress into the dead tail of the
    /// preceding cut's working arena while that cut finishes on the device.
    pub fn prepare_ingress(&self, cut: &WorkingCut, chunk: &AssembledChunk) {
        #[cfg(feature = "cuda")]
        {
            if cut.index == 0 {
                return;
            }
            if let Some(source) = chunk.compact_ingress_source() {
                self.staging.spawn_if_matching(cut, source);
            }
        }
        #[cfg(not(feature = "cuda"))]
        {
            let _ = (cut, chunk);
        }
    }

    /// Retain the working allocation only after a successful seal and session teardown.
    /// The inner result belongs to the sealer.
    pub fn with_cut<T, E>(
        &self,
        cut: WorkingCut,
        preprocessing: &ProverPreprocessing<WhirBits>,
        seal: impl FnOnce(&CudaSession<'_>) -> Result<T, E>,
    ) -> Result<Result<T, E>, Box<dyn Error + Send + Sync>> {
        let setup = tracing::info_span!("continuation.cut.setup", chunk = cut.index).entered();
        let mut working = self
            .working
            .try_lock()
            .map_err(|_| GpuError::Busy { ordinal: 0 })?;
        let live = match mem::replace(&mut *working, WorkingArena::Closed(None)) {
            WorkingArena::Handles(handles) => LiveWorking::Handles(handles),
            WorkingArena::Parked(backend) => LiveWorking::Parked(backend),
            WorkingArena::Closed(Some(error)) => {
                *working = WorkingArena::Closed(Some(error.clone()));
                return Err(error.into());
            }
            WorkingArena::Closed(None) => {
                return Err(ContinuationPlanError::StreamCut {
                    index: cut.index,
                    reason: "release stream is closed".to_owned(),
                }
                .into());
            }
        };
        #[cfg(feature = "cuda")]
        let staged = match self.staging.take_pending(false) {
            Some(pending) => match pending.join() {
                Ok(staged) => staged,
                Err(error) => {
                    let _ = working.close_live(live);
                    return Err(error.into());
                }
            },
            None => None,
        };
        let oracle_budget = match self.oracle_budget(cut.role) {
            Ok(budget) => budget,
            Err(error) => {
                working.close_live(live)?;
                return Err(error.into());
            }
        };
        if cut.oracle_bytes != oracle_budget {
            working.close_live(live)?;
            return Err(CapabilityMiss::Continuation.into());
        }
        let backend = match live {
            LiveWorking::Parked(mut backend) => backend
                .replan_in_place(&cut.compiled.shape, cut.compiled.arena.clone())
                .map(|()| backend),
            LiveWorking::Handles(handles) => {
                let envelope = working_envelope_bytes(
                    cut.compiled.arena.bytes(),
                    cut.oracle_bytes,
                    cut.role.has_output(),
                    device_free_bytes(0),
                );
                CudaBackend::from_handles_with_plan(
                    handles,
                    &cut.compiled.shape,
                    cut.compiled.arena.clone(),
                    envelope,
                )
            }
        }
        .inspect_err(|error| {
            working.record_fault(error);
        })?;
        enum CutRun<T, E> {
            Ran {
                result: Result<T, E>,
                finish: Result<(), GpuError>,
            },
            SessionFault(GpuError),
            StageImage,
        }
        let run = (|| {
            let session = match backend.session_with_oracles(
                &cut.compiled.shape,
                Some(&cut.compiled.arena),
                Some(&self.oracles),
                cut.inputs,
            ) {
                Ok(session) => session,
                Err(error) => return CutRun::SessionFault(error),
            };
            if !session.stage_image(preprocessing) {
                return CutRun::StageImage;
            }
            #[cfg(feature = "cuda")]
            let expand_gate =
                (staged.is_some() && cut.role.has_output()).then(|| Arc::new(ReduceGate::new()));
            #[cfg(feature = "cuda")]
            session.set_staged_ingress(staged, expand_gate.clone());
            #[cfg(feature = "cuda")]
            let active_guard = if cut.role.has_output() {
                let gate = Arc::new(ReduceGate::new());
                session.set_reduce_gate(Some(Arc::clone(&gate)));
                Some(ActiveArenaGuard::new(
                    &self.staging,
                    ActiveArena {
                        chunk: cut.index,
                        device: session.context().device_inner(),
                        plan_bytes: backend.arena_bytes(),
                        open_high_water: backend.open_high_water(),
                        gate,
                        prior_expand: expand_gate,
                    },
                ))
            } else {
                None
            };
            drop(setup);
            // All non-single roles reserve the same snapshot rotation, even on a smaller cut.
            let capacity = session.context().arena_capacity();
            let arenas = tracing::info_span!(
                "continuation.cut.arenas",
                chunk = cut.index,
                advice_bytes = self.oracle_bytes,
                oracle_budget_bytes = cut.oracle_bytes,
                working_bytes = backend.arena_bytes(),
                working_capacity_bytes = capacity,
                admitted_peak_bytes = cut.oracle_bytes + capacity,
            )
            .entered();
            let result = seal(&session);
            drop(arenas);
            #[cfg(feature = "cuda")]
            if let Some(mut guard) = active_guard {
                if result.is_ok() {
                    guard.mark_ok();
                }
            }
            let _teardown =
                tracing::info_span!("continuation.cut.teardown", chunk = cut.index).entered();
            let context = session.context().clone();
            drop(session);
            CutRun::Ran {
                result,
                finish: context.finish_cut(),
            }
        })();
        match run {
            CutRun::Ran { result, finish }
                if cut.role.has_output() && result.is_ok() && finish.is_ok() =>
            {
                *working = WorkingArena::Parked(backend);
                Ok(result)
            }
            CutRun::Ran { result, finish } => {
                #[cfg(feature = "cuda")]
                drop(self.staging.take_pending(true));
                let released = backend.finish_idle();
                if let Err(error) = finish {
                    working.record_fault(&error);
                    return Err(error.into());
                }
                if let Err(error) = released {
                    working.record_fault(&error);
                    return Err(error.into());
                }
                Ok(result)
            }
            CutRun::SessionFault(error) => {
                #[cfg(feature = "cuda")]
                drop(self.staging.take_pending(true));
                working.record_fault(&error);
                let _ = backend.finish_idle();
                Err(error.into())
            }
            CutRun::StageImage => {
                #[cfg(feature = "cuda")]
                drop(self.staging.take_pending(true));
                if let Err(error) = backend.finish_idle() {
                    working.record_fault(&error);
                    return Err(error.into());
                }
                Err(CapabilityMiss::Stage {
                    stage: "memory.image",
                }
                .into())
            }
        }
    }
}
