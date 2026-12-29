use binary_jolt_arith::{BitsRow, BytecodeRow, Layout};
use binary_jolt_prover::continuation::{AssembledChunk, PrecomputedExpandInput};
use binary_jolt_prover::plane::{
    BinaryJoltWitness, CycleReader, DigitWord, InitialRam, WitnessReader,
};
use binary_jolt_verifier::{HashSuite, SuiteHasher};
use rayon::prelude::*;
use std::any::Any;
use std::cmp::Reverse;
use std::mem::{self, size_of};
use std::ptr;
use std::sync::{Arc, Mutex, OnceLock, PoisonError, Weak};

use jolt_field::F128;

use super::{
    static_table, ConstantSuffix, CpuWords, ExpandInput, ExpandInputError, ExpandLayout,
    ExpandScratch, Geometry, HostRows, Limits, TraceOrigin, BASE_WORDS, CHECKPOINT_WORDS, INPUTS,
    MAX_WORDS,
};
use crate::device::schedule::ram::{InputError, RamInitial};
use crate::device::table::{bytes_of, DeviceCopy};
use crate::device::upload::PinnedUpload;
use crate::device::{DeviceTable, GpuError, OpError, ProofContext, TableId};

const MAX_SCRATCH_TAPE_WORDS: usize = (512 << 20) / size_of::<u64>();
const MAX_SCRATCH_CHECKPOINT_WORDS: usize = (32 << 20) / size_of::<u64>();
const MAX_SCRATCH_EXPLICIT_WORDS: usize = (16 << 20) / size_of::<u64>();
const MAX_SCRATCH_PATCH_WORDS: usize = (64 << 20) / size_of::<u64>();
const MAX_SCRATCH_READ_RECORDS: usize = (128 << 20) / size_of::<[u64; 6]>();
const MAX_SCRATCH_READ_DELTAS: usize = (64 << 20) / size_of::<u64>();

/// Reusable host buffers for `cuda.memory.read.precompute` across cuts of one block.
#[derive(Debug, Default)]
pub(crate) struct ReadPortScratch {
    pub records: Vec<[u64; 6]>,
    pub deltas: Vec<u64>,
}

/// Request-scoped host buffer pool shared across cuts of one block stream.
/// Dropped when the block session ends so no block state persists.
#[derive(Debug, Default)]
pub(crate) struct HostScratch {
    expand: Mutex<ExpandScratch>,
    read_ports: Mutex<ReadPortScratch>,
}

fn retain_vec<T>(slot: &mut Vec<T>, mut candidate: Vec<T>, max_cap: usize) {
    candidate.clear();
    if candidate.capacity() <= max_cap && candidate.capacity() > slot.capacity() {
        *slot = candidate;
    }
}

impl HostScratch {
    pub(crate) fn take_expand(&self) -> ExpandScratch {
        mem::take(&mut *self.expand.lock().unwrap_or_else(PoisonError::into_inner))
    }

    pub(crate) fn return_expand(&self, scratch: ExpandScratch) {
        let mut slot = self.expand.lock().unwrap_or_else(PoisonError::into_inner);
        retain_vec(
            &mut slot.checkpoints,
            scratch.checkpoints,
            MAX_SCRATCH_CHECKPOINT_WORDS,
        );
        retain_vec(
            &mut slot.explicit,
            scratch.explicit,
            MAX_SCRATCH_EXPLICIT_WORDS,
        );
        retain_vec(&mut slot.tape, scratch.tape, MAX_SCRATCH_TAPE_WORDS);
        retain_vec(&mut slot.patches, scratch.patches, MAX_SCRATCH_PATCH_WORDS);
    }

    pub(crate) fn take_read_ports(&self) -> ReadPortScratch {
        mem::take(
            &mut *self
                .read_ports
                .lock()
                .unwrap_or_else(PoisonError::into_inner),
        )
    }

    pub(crate) fn return_read_ports(&self, scratch: ReadPortScratch) {
        let mut slot = self
            .read_ports
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        retain_vec(&mut slot.records, scratch.records, MAX_SCRATCH_READ_RECORDS);
        retain_vec(&mut slot.deltas, scratch.deltas, MAX_SCRATCH_READ_DELTAS);
    }
}

/// Only the host encoding of the bytecode can move between working arenas.
#[derive(Debug)]
pub(crate) struct ProgramStatics {
    bytecode: [u8; 32],
    words: Arc<Mutex<Option<Vec<u64>>>>,
}

#[derive(Debug)]
pub(super) struct StagedExpand {
    pub(super) ctx: ProofContext,
    pub(super) inputs: [TableId<u64>; INPUTS],
    pub(super) tables: Vec<DeviceTable<u64>>,
}

#[derive(Debug)]
pub(crate) struct Prebuilt {
    pub(super) backing: Weak<[BitsRow]>,
    pub(super) native: usize,
    pub(super) origin: TraceOrigin,
    pub(super) geometry: Geometry,
    pub(super) limits: Limits,
    pub(super) input: ExpandInput,
    pub(super) staged: Option<StagedExpand>,
    pub(super) from_scout: bool,
}

pub(super) fn upload_inputs(
    ctx: &ProofContext,
    layout: &ExpandLayout,
    input: &ExpandInput,
    stream: Option<&Arc<StreamInputs>>,
    hit: bool,
) -> Result<Vec<DeviceTable<u64>>, GpuError> {
    let values = input.tables();
    let largest = values.iter().map(|values| values.len()).max().unwrap_or(0);
    let _span = tracing::info_span!("cuda.trace.expand.upload", prebuilt = hit).entered();
    let upload = PinnedUpload::<u64>::new(ctx, largest)?;
    let mut tables = layout.inputs.into_iter().zip(values);
    let mut inputs = Vec::with_capacity(INPUTS);
    if let Some(cache) = stream {
        inputs.push(
            cache
                .statics
                .get(ctx, layout.inputs[0], &input.statics, |id| {
                    upload.upload(id, &input.statics)
                })?,
        );
        let _ = tables.next();
    }
    let mut tables = tables.collect::<Vec<_>>();
    tables.sort_unstable_by_key(|(_, values)| Reverse(values.len()));
    tracing::info_span!("cuda.trace.expand.upload.stage").in_scope(|| {
        for (id, values) in tables {
            if values.is_empty() {
                inputs.push(ctx.reserve(id, 0)?);
            } else {
                inputs.push(upload.upload(id, values)?);
            }
        }
        Ok::<_, GpuError>(())
    })?;
    Ok(inputs)
}

impl Prebuilt {
    pub(crate) fn precomputed(&self) -> Option<&Arc<PrecomputedExpandInput>> {
        self.input.precomputed()
    }

    /// Attaches `[checkpoints, explicit, tape, patches]` already D2D-copied into
    /// `layout.inputs[1..5]` during staged ingress, and binds cached `statics`
    /// on `layout.inputs[0]` without host-to-device transfers after chunk 0.
    pub(crate) fn attach_d2d_staged(
        &mut self,
        ctx: &ProofContext,
        layout: &ExpandLayout,
        stream: &Arc<StreamInputs>,
        d2d_tables: [DeviceTable<u64>; 4],
    ) -> bool {
        if self.staged.is_some() || !layout.can_stage_at_commit() {
            return false;
        }
        let plan = &ctx.device().plan;
        if layout
            .launch(plan, 0, self.geometry.clone(), &self.input)
            .is_none()
        {
            return false;
        }
        let Ok(statics) = stream
            .statics
            .get(ctx, layout.inputs[0], &self.input.statics, |id| {
                let upload = PinnedUpload::<u64>::new(ctx, self.input.statics.len())?;
                upload.upload(id, &self.input.statics)
            })
        else {
            return false;
        };
        let mut tables = Vec::with_capacity(INPUTS);
        tables.push(statics);
        tables.extend(d2d_tables);
        self.staged = Some(StagedExpand {
            ctx: ctx.clone(),
            inputs: layout.inputs,
            tables,
        });
        true
    }

    /// Stages prebuilt expansion inputs onto `device.copy` during the WHIR
    /// commit window. Any mismatch or refusal leaves `self.staged` empty so
    /// `expand` performs its normal upload path without altering commit errors.
    pub(crate) fn stage_on(
        &mut self,
        ctx: &ProofContext,
        layout: &ExpandLayout,
        stream: &Arc<StreamInputs>,
    ) {
        if self.staged.is_some() || !layout.can_stage_at_commit() {
            return;
        }
        let plan = &ctx.device().plan;
        if layout
            .launch(plan, 0, self.geometry.clone(), &self.input)
            .is_none()
        {
            return;
        }
        let largest = self
            .input
            .tables()
            .iter()
            .map(|values| values.len())
            .max()
            .unwrap_or(0);
        if largest.saturating_mul(size_of::<u64>()) > plan.upload_bytes() {
            return;
        }
        let Ok(tables) = upload_inputs(ctx, layout, &self.input, Some(stream), true) else {
            return;
        };
        self.staged = Some(StagedExpand {
            ctx: ctx.clone(),
            inputs: layout.inputs,
            tables,
        });
    }
}

/// These inputs occupy disjoint tables for the lifetime of one arena session.
#[derive(Debug, Default)]
pub(crate) struct StreamInputs {
    pub(super) statics: StaticTable<u64>,
    pub(super) prebuilt: Mutex<Option<Prebuilt>>,
    pub(super) committed: Mutex<Weak<Mutex<Option<Prebuilt>>>>,
    rejected: Mutex<Option<(Weak<[BitsRow]>, ExpandInputError)>>,
    fields: Mutex<Vec<StaticFields>>,
    ram_initial: Mutex<Option<CachedRamInitial>>,
    source: Arc<[BytecodeRow]>,
    bytecode: [u8; 32],
    expansion: Arc<Mutex<Option<Vec<u64>>>>,
    scratch: Arc<HostScratch>,
    prepared: Mutex<Vec<Prepared>>,
    single_cut: bool,
}

impl StreamInputs {
    #[expect(
        clippy::unused_self,
        reason = "no-op compatibility hook for unowned backend callers"
    )]
    pub(crate) fn set_host_quiet(&self, _: bool) {}

    fn record_rejected(&self, rows: &Arc<[BitsRow]>, error: ExpandInputError) {
        *self.prebuilt.lock().unwrap_or_else(PoisonError::into_inner) = None;
        *self.rejected.lock().unwrap_or_else(PoisonError::into_inner) =
            Some((Arc::downgrade(rows), error));
    }

    pub(crate) fn take_prepared(
        &self,
        rows: &Arc<[BitsRow]>,
    ) -> Result<Option<Prebuilt>, ExpandInputError> {
        let needle = Arc::downgrade(rows);
        if let Some((_, error)) = self
            .rejected
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take_if(|(backing, _)| backing.ptr_eq(&needle))
        {
            return Err(error);
        }
        Ok(self
            .prebuilt
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take_if(|built| built.backing.ptr_eq(&needle)))
    }

    pub(crate) fn bind_prebuilt(&self, built: Prebuilt) -> Arc<Mutex<Option<Prebuilt>>> {
        // Only the live oracle owns this input, even if staged rows survive it.
        let slot = Arc::new(Mutex::new(Some(built)));
        *self
            .committed
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Arc::downgrade(&slot);
        slot
    }

    /// Installs single-pass expansion inputs emitted for a scouted chunk,
    /// recording a typed rejection if the chunk lacks or fails validation.
    pub(crate) fn install_scout_chunk(
        &self,
        layout: &ExpandLayout,
        upload_bytes: usize,
        chunk: &AssembledChunk,
    ) -> Result<(), ExpandInputError> {
        let rows = chunk.committed_bits();
        let Some(pre) = chunk.precomputed_expand_input() else {
            self.record_rejected(rows, ExpandInputError::Missing);
            return Err(ExpandInputError::Missing);
        };
        self.install_precomputed(
            layout,
            upload_bytes,
            chunk.witness(),
            rows,
            chunk.constant_tail(),
            Arc::clone(pre),
        )
    }

    /// Installs single-pass expansion inputs emitted during `trace.expand`
    /// without re-replaying the chunk on CPU.
    pub(crate) fn install_precomputed(
        &self,
        layout: &ExpandLayout,
        upload_bytes: usize,
        witness: &BinaryJoltWitness,
        rows: &Arc<[BitsRow]>,
        constant_tail: Option<usize>,
        pre: Arc<PrecomputedExpandInput>,
    ) -> Result<(), ExpandInputError> {
        match self.build_precomputed(layout, upload_bytes, witness, rows, constant_tail, pre) {
            Ok(built) => {
                *self.rejected.lock().unwrap_or_else(PoisonError::into_inner) = None;
                *self.prebuilt.lock().unwrap_or_else(PoisonError::into_inner) = Some(built);
                Ok(())
            }
            Err(error) => {
                self.record_rejected(rows, error.clone());
                Err(error)
            }
        }
    }

    fn build_precomputed(
        &self,
        layout: &ExpandLayout,
        upload_bytes: usize,
        witness: &BinaryJoltWitness,
        rows: &Arc<[BitsRow]>,
        constant_tail: Option<usize>,
        pre: Arc<PrecomputedExpandInput>,
    ) -> Result<Prebuilt, ExpandInputError> {
        let bytecode = witness.bytecode().rows();
        let origin = self
            .origin(witness.layout(), bytecode)
            .map_err(|_| ExpandInputError::Invalid("bytecode origin mismatch"))?;
        let cycles = witness.cycle_count();
        let native_sheets = u32::try_from(witness.layout().log_sheets())
            .ok()
            .and_then(|sheets| 1_usize.checked_shl(sheets))
            .ok_or(ExpandInputError::Invalid("native sheet count overflow"))?;
        let native = cycles
            .checked_mul(native_sheets)
            .filter(|&len| len <= rows.len())
            .ok_or(ExpandInputError::Invalid("native row count"))?;
        let mut geometry = Geometry::new(witness.layout(), cycles, native)
            .map_err(|_| ExpandInputError::Invalid("trace geometry"))?;
        let expected_words = if witness.layout().configuration().zicclsm() {
            MAX_WORDS
        } else {
            BASE_WORDS
        };
        if pre.cycles != geometry.cycles || pre.word_count != expected_words {
            return Err(ExpandInputError::Invalid("cycle or word count"));
        }
        let expected_suffix = constant_tail.and_then(|tail| match witness.reader() {
            WitnessReader::Narrow(reader) => ConstantSuffix::of_tail(&reader, cycles, tail),
            WitnessReader::Wide(reader) => ConstantSuffix::of_tail(&reader, cycles, tail),
        });
        geometry.suffix = match (pre.suffix, expected_suffix) {
            (Some(raw), Some(expected)) => {
                let suffix = ConstantSuffix::from(raw);
                if !suffix.is_valid(geometry.cycles, bytecode.len()) || suffix != expected {
                    return Err(ExpandInputError::Invalid("constant suffix mismatch"));
                }
                Some(suffix)
            }
            (None, None) => None,
            (Some(_), None) => return Err(ExpandInputError::Invalid("unexpected constant suffix")),
            (None, Some(_)) => return Err(ExpandInputError::Invalid("missing constant suffix")),
        };
        if geometry.prefix() != pre.prefix
            || pre.checkpoints.len() != geometry.segments() * CHECKPOINT_WORDS
            || pre.explicit.len() != pre.prefix.div_ceil(64)
            || !pre.patches.len().is_multiple_of(2)
        {
            return Err(ExpandInputError::Invalid("table lengths"));
        }
        let limits = layout
            .limits(&geometry, bytecode.len(), upload_bytes)
            .ok_or(ExpandInputError::Invalid("layout limits"))?;
        if pre.tape.len() > limits.tape || pre.patch_count() > limits.patches {
            return Err(ExpandInputError::Invalid("tape or patch capacity"));
        }
        let statics = self
            .take_statics()
            .map_or_else(|| static_table(bytecode), Ok)
            .map_err(|_| ExpandInputError::Invalid("static bytecode table"))?;
        let input = ExpandInput::from_precomputed(statics, pre);
        Ok(Prebuilt {
            backing: Arc::downgrade(rows),
            native,
            origin,
            geometry,
            limits,
            input,
            staged: None,
            from_scout: true,
        })
    }

    #[cfg(all(test, feature = "test-utils"))]
    pub(crate) fn prebuilt_empty(&self) -> bool {
        let committed = self
            .committed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .upgrade();
        let slot = committed
            .as_deref()
            .unwrap_or(&self.prebuilt)
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        slot.is_none()
    }

    #[cfg(test)]
    pub(crate) fn prebuild(
        &self,
        layout: &ExpandLayout,
        upload_bytes: usize,
        witness: &BinaryJoltWitness,
    ) {
        let rows = witness.bits();
        let built = match witness.reader() {
            WitnessReader::Narrow(reader) => self.build_input(layout, upload_bytes, rows, &reader),
            WitnessReader::Wide(reader) => self.build_input(layout, upload_bytes, rows, &reader),
        };
        *self.rejected.lock().unwrap_or_else(PoisonError::into_inner) = None;
        *self.prebuilt.lock().unwrap_or_else(PoisonError::into_inner) = built;
    }

    pub(crate) fn build_input<D: DigitWord>(
        &self,
        layout: &ExpandLayout,
        upload_bytes: usize,
        backing: &Arc<[BitsRow]>,
        reader: &CycleReader<'_, D>,
    ) -> Option<Prebuilt> {
        let view = reader.common();
        let rows = view.bits().ok()?;
        if !reader.canonical_rows(backing.get(..rows.len())?) {
            return None;
        }
        let bytecode = view.bytecode().rows();
        let origin = self.origin(view.layout(), bytecode).ok()?;
        let mut geometry = Geometry::new(view.layout(), view.cycle_count(), rows.len()).ok()?;
        geometry.suffix = ConstantSuffix::of_reader(reader, geometry.cycles);
        let limits = layout.limits(&geometry, bytecode.len(), upload_bytes)?;
        let statics = self
            .take_statics()
            .map_or_else(|| static_table(bytecode), Ok)
            .ok()?;
        let host = HostRows(rows, geometry.cycles);
        let scratch = self.take_expand_scratch();
        let input =
            ExpandInput::build_reusing(&geometry, host, statics, reader, limits, scratch).ok()?;
        Some(Prebuilt {
            backing: Arc::downgrade(backing),
            native: rows.len(),
            origin,
            geometry,
            limits,
            input,
            staged: None,
            from_scout: false,
        })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "reconciles prepared scout geometry and suffix against live expansion inputs"
    )]
    pub(super) fn take_prebuilt(
        &self,
        rows: &[BitsRow],
        truth: &impl CpuWords,
        origin: &TraceOrigin,
        geometry: &mut Geometry,
        layout: &ExpandLayout,
        bytecode_len: usize,
        upload_bytes: usize,
    ) -> Result<Option<Prebuilt>, ExpandInputError> {
        if let Some((_, error)) = self
            .rejected
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take_if(|(backing, _)| {
                backing
                    .upgrade()
                    .is_some_and(|host| ptr::eq(host.as_ptr(), rows.as_ptr()))
            })
        {
            return Err(error);
        }
        let committed = self
            .committed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .upgrade();
        let is_committed = committed.is_some();
        let mut slot = committed
            .as_deref()
            .unwrap_or(&self.prebuilt)
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let Some(built) = slot.as_ref() else {
            return Ok(None);
        };
        let same_rows = built
            .backing
            .upgrade()
            .is_some_and(|host| ptr::eq(host.as_ptr(), rows.as_ptr()));
        if !built.from_scout {
            let Some(limits) = layout.limits(geometry, bytecode_len, upload_bytes) else {
                return Ok(None);
            };
            return Ok(slot.take_if(|built| {
                same_rows
                    && built.native == rows.len()
                    && built.origin == *origin
                    && built.geometry == *geometry
                    && built.limits == limits
                    && truth.canonical_rows(rows)
            }));
        }
        if !is_committed && !same_rows {
            return Ok(None);
        }
        let Some(built) = slot.take() else {
            return Ok(None);
        };
        if !same_rows {
            return Err(ExpandInputError::Mismatch("row allocation"));
        }
        if built.native != rows.len() {
            return Err(ExpandInputError::Mismatch("native row count"));
        }
        if built.origin != *origin {
            return Err(ExpandInputError::Mismatch("trace origin"));
        }
        match (geometry.suffix, built.geometry.suffix) {
            (Some(want), Some(have)) if want == have => {}
            (None, None) => {}
            (None, Some(have)) => {
                let mut row = [[0_u64; MAX_WORDS]];
                let ok = have.is_valid(geometry.cycles, bytecode_len)
                    && truth.fill(have.start, &mut row).is_ok()
                    && row[0][..geometry.words] == have.words[..geometry.words]
                    && have.words[geometry.words..].iter().all(|&word| word == 0);
                if !ok {
                    return Err(ExpandInputError::Mismatch("constant suffix"));
                }
                geometry.suffix = Some(have);
            }
            _ => return Err(ExpandInputError::Mismatch("constant suffix")),
        }
        if built.geometry != *geometry {
            return Err(ExpandInputError::Mismatch("geometry"));
        }
        let Some(limits) = layout.limits(geometry, bytecode_len, upload_bytes) else {
            return Err(ExpandInputError::Mismatch("layout limits"));
        };
        if built.limits != limits {
            return Err(ExpandInputError::Mismatch("limits"));
        }
        if !truth.canonical_rows(rows) {
            return Err(ExpandInputError::Mismatch("non-canonical rows"));
        }
        Ok(Some(built))
    }

    pub(super) fn release_staged(&self, ctx: &ProofContext) {
        let committed = self
            .committed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .upgrade();
        let mut slot = committed
            .as_deref()
            .unwrap_or(&self.prebuilt)
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some(built) = slot.as_mut() {
            drop(built.staged.take_if(|staged| staged.ctx.same_context(ctx)));
        }
    }
}

#[derive(Debug)]
pub(crate) struct RamDigest {
    source: Weak<Vec<(u64, u64)>>,
    digest: [u8; 32],
}

impl RamDigest {
    pub(crate) fn prepare(initial: InitialRam<'_>) -> Option<Self> {
        let InitialRam::Shared(words) = initial else {
            return None;
        };
        Some(Self {
            source: Arc::downgrade(words),
            digest: hash_initial_ram(words),
        })
    }

    fn for_input(self, initial: InitialRam<'_>) -> Option<[u8; 32]> {
        let InitialRam::Shared(words) = initial else {
            return None;
        };
        Arc::ptr_eq(&self.source.upgrade()?, words).then_some(self.digest)
    }
}

#[derive(Debug)]
struct CachedRamInitial {
    id: TableId<F128>,
    address_bits: usize,
    len: usize,
    shared: Option<Weak<Vec<(u64, u64)>>>,
    digest: [u8; 32],
    table: DeviceTable<F128>,
}

#[derive(Debug)]
struct Prepared {
    origin: TraceOrigin,
    input: Arc<dyn Any + Send + Sync>,
}

#[derive(Debug)]
enum StaticKey {
    Bytes(Vec<u8>),
    Source,
}

impl StaticKey {
    fn matches_bytes(&self, bytes: &[u8]) -> bool {
        matches!(self, Self::Bytes(p) if p.as_slice() == bytes)
    }
}

#[derive(Debug)]
struct StaticFields {
    id: TableId<F128>,
    key: StaticKey,
    table: DeviceTable<F128>,
}

fn lookup_source(
    fields: &[StaticFields],
    ctx: &ProofContext,
    id: TableId<F128>,
    len: usize,
) -> Result<Option<DeviceTable<F128>>, GpuError> {
    let Some(item) = fields.iter().find(|item| item.id == id) else {
        return Ok(None);
    };
    let same_key = matches!(item.key, StaticKey::Source);
    if !item.table.ctx.same_context(ctx) || !same_key || item.table.len() != len {
        return Err(OpError::ForeignTable.into());
    }
    Ok(Some(item.table.clone()))
}

impl StreamInputs {
    pub(crate) fn new(source: Arc<[BytecodeRow]>, origin: &TraceOrigin) -> Self {
        Self {
            source,
            bytecode: origin.bytecode,
            ..Self::default()
        }
    }

    pub(crate) fn set_single_cut(&mut self) {
        self.single_cut = true;
    }

    fn same_source(&self, rows: &[BytecodeRow]) -> bool {
        let src = self.source.as_ref();
        let same_ptr = ptr::eq(src.as_ptr(), rows.as_ptr()) && src.len() == rows.len();
        same_ptr || src == rows
    }

    pub(crate) fn origin(
        &self,
        layout: &Layout,
        rows: &[BytecodeRow],
    ) -> Result<TraceOrigin, GpuError> {
        if !self.same_source(rows) {
            return Err(OpError::ForeignTable.into());
        }
        Ok(TraceOrigin {
            layout: layout.clone(),
            bytecode: self.bytecode,
        })
    }

    pub(crate) fn share_statics(&mut self, cache: &OnceLock<ProgramStatics>) {
        let program = cache.get_or_init(|| ProgramStatics {
            bytecode: self.bytecode,
            words: Arc::clone(&self.expansion),
        });
        if self.bytecode == program.bytecode {
            self.expansion.clone_from(&program.words);
        }
    }

    pub(crate) fn share_scratch(&mut self, scratch: &Arc<HostScratch>) {
        self.scratch.clone_from(scratch);
    }

    pub(crate) fn shared_scratch(&self) -> Arc<HostScratch> {
        Arc::clone(&self.scratch)
    }

    pub(super) fn take_expand_scratch(&self) -> ExpandScratch {
        self.scratch.take_expand()
    }

    pub(super) fn return_expand_scratch(&self, scratch: ExpandScratch) {
        self.scratch.return_expand(scratch);
    }

    pub(super) fn take_statics(&self) -> Option<Vec<u64>> {
        self.expansion
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take()
    }

    pub(super) fn return_statics(&self, words: Vec<u64>) {
        *self
            .expansion
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some(words);
    }

    pub(crate) fn prepared<T: Send + Sync + 'static>(
        &self,
        origin: &TraceOrigin,
        build: impl FnOnce() -> Option<T>,
    ) -> Option<Arc<T>> {
        let mut prepared = self.prepared.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(entry) = prepared
            .iter()
            .find(|v| &v.origin == origin && v.input.is::<T>())
        {
            return Arc::clone(&entry.input).downcast().ok();
        }
        let input = Arc::new(build()?);
        prepared.push(Prepared {
            origin: origin.clone(),
            input: input.clone(),
        });
        Some(input)
    }

    pub(crate) fn fetched(
        &self,
        ctx: &ProofContext,
        id: TableId<F128>,
        rows: &[BytecodeRow],
        pack: impl Fn(&BytecodeRow) -> F128,
    ) -> Result<DeviceTable<F128>, GpuError> {
        let pack = || rows.iter().map(pack).collect();
        self.source_fields(ctx, id, rows.len(), rows, pack)
    }

    pub(crate) fn source_fields(
        &self,
        ctx: &ProofContext,
        id: TableId<F128>,
        len: usize,
        rows: &[BytecodeRow],
        pack: impl FnOnce() -> Vec<F128>,
    ) -> Result<DeviceTable<F128>, GpuError> {
        if !self.same_source(rows) {
            return Err(OpError::ForeignTable.into());
        }
        {
            let fields = self.fields.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(table) = lookup_source(&fields, ctx, id, len)? {
                return Ok(table);
            }
        }
        let packed = pack();
        if packed.len() != len {
            return Err(GpuError::Op(OpError::LengthMismatch {
                left: packed.len(),
                right: len,
            }));
        }
        let mut fields = self.fields.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(table) = lookup_source(&fields, ctx, id, len)? {
            return Ok(table);
        }
        let table = ctx.reserve(id, len)?;
        ctx.stage_table(&table, &packed)?;
        let table = table.into_read_only();
        fields.push(StaticFields {
            id,
            key: StaticKey::Source,
            table: table.clone(),
        });
        Ok(table)
    }

    pub(crate) fn fields<T: DeviceCopy>(
        &self,
        ctx: &ProofContext,
        id: TableId<F128>,
        len: usize,
        source: &[T],
    ) -> Result<DeviceTable<F128>, GpuError> {
        if self.single_cut {
            let table = ctx.reserve(id, len)?;
            ctx.stage_table(&table, source)?;
            return Ok(table.into_read_only());
        }
        let mut fields = self.fields.lock().unwrap_or_else(PoisonError::into_inner);
        let bytes = bytes_of(source);
        if let Some(index) = fields.iter().position(|item| item.id == id) {
            let cached = &fields[index];
            if !cached.table.ctx.same_context(ctx) {
                return Err(OpError::ForeignTable.into());
            }
            if cached.key.matches_bytes(bytes) && cached.table.len() == len {
                return Ok(cached.table.clone());
            }
            // A changed RAM layout can change the router's packed lookup tables.
            drop(fields.swap_remove(index));
        }
        let table = ctx.reserve(id, len)?;
        ctx.stage_table(&table, source)?;
        let table = table.into_read_only();
        fields.push(StaticFields {
            id,
            key: StaticKey::Bytes(bytes.to_vec()),
            table: table.clone(),
        });
        Ok(table)
    }

    pub(crate) fn can_cache_initial(ctx: &ProofContext, id: TableId<F128>) -> bool {
        id.plan == ctx.device().plan.id
            && ctx
                .device()
                .plan
                .tables
                .get(id.index)
                .is_some_and(|placement| placement.shares.is_empty())
    }

    /// Reuses a non-aliased initial RAM table when its content matches, avoiding
    /// redundant host sorting, packing and H2D staging on warm invocations.
    pub(crate) fn ram_initial(
        &self,
        ctx: &ProofContext,
        id: TableId<F128>,
        address_bits: usize,
        initial: InitialRam<'_>,
        prepared: Option<RamDigest>,
    ) -> Result<RamInitial, InputError> {
        let can_cache = Self::can_cache_initial(ctx, id);
        let mut slot = self
            .ram_initial
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some(cached) = slot.as_ref() {
            if !cached.table.ctx.same_context(ctx) {
                return Err(InputError::Gpu(OpError::ForeignTable.into()));
            }
            if let InitialRam::Shared(words) = initial {
                if cached.id == id
                    && cached.address_bits == address_bits
                    && cached.len == words.len()
                    && cached
                        .shared
                        .as_ref()
                        .and_then(Weak::upgrade)
                        .is_some_and(|prior| Arc::ptr_eq(&prior, words))
                {
                    return Ok(RamInitial::from_cached(cached.table.clone(), address_bits));
                }
            }
        }
        let mut sorted = Vec::new();
        let words = sorted_initial_ram(initial, &mut sorted);
        if !can_cache {
            return RamInitial::stage(ctx, id, words, address_bits);
        }
        let digest = prepared
            .and_then(|digest| digest.for_input(initial))
            .unwrap_or_else(|| hash_initial_ram(words));
        if let Some(cached) = slot.as_mut() {
            if cached.id == id
                && cached.address_bits == address_bits
                && cached.len == words.len()
                && cached.digest == digest
            {
                if let InitialRam::Shared(shared) = initial {
                    cached.shared = Some(Arc::downgrade(shared));
                }
                return Ok(RamInitial::from_cached(cached.table.clone(), address_bits));
            }
            *slot = None;
        }
        let staged = RamInitial::stage(ctx, id, words, address_bits)?;
        *slot = Some(CachedRamInitial {
            id,
            address_bits,
            len: words.len(),
            shared: match initial {
                InitialRam::Shared(shared) => Some(Arc::downgrade(shared)),
                InitialRam::Host(_) | InitialRam::Split { .. } => None,
            },
            digest,
            table: staged.table().clone(),
        });
        Ok(staged)
    }

    /// Stages `initial` directly without caching when no session stream cache is active.
    pub(crate) fn stage_ram_initial(
        ctx: &ProofContext,
        id: TableId<F128>,
        address_bits: usize,
        initial: InitialRam<'_>,
    ) -> Result<RamInitial, InputError> {
        let mut sorted = Vec::new();
        let words = sorted_initial_ram(initial, &mut sorted);
        RamInitial::stage(ctx, id, words, address_bits)
    }
}

fn sorted_initial_ram<'a>(
    initial: InitialRam<'a>,
    sorted: &'a mut Vec<(u64, u64)>,
) -> &'a [(u64, u64)] {
    match initial {
        InitialRam::Shared(words) => words.as_slice(),
        InitialRam::Host(_) | InitialRam::Split { .. } => {
            *sorted = initial.iter().copied().collect();
            sorted.sort_unstable_by_key(|&(address, _)| address);
            sorted.as_slice()
        }
    }
}

fn hash_initial_ram(words: &[(u64, u64)]) -> [u8; 32] {
    const CHUNK: usize = 8192;
    let hash_slice = |slice: &[(u64, u64)]| {
        let mut hash = SuiteHasher::new(HashSuite::Sha3_256);
        for &(address, value) in slice {
            hash.update(address.to_le_bytes());
            hash.update(value.to_le_bytes());
        }
        hash.finalize()
    };
    if words.len() <= CHUNK {
        return hash_slice(words);
    }
    let digests: Vec<[u8; 32]> = words.par_chunks(CHUNK).map(hash_slice).collect();
    let mut hash = SuiteHasher::new(HashSuite::Sha3_256);
    hash.update(digests.as_flattened());
    hash.finalize()
}

#[derive(Debug, Default)]
pub(crate) struct StaticTable<T>(Mutex<Option<(Vec<u64>, DeviceTable<T>)>>);

impl<T: Clone> StaticTable<T> {
    pub(crate) fn get(
        &self,
        ctx: &ProofContext,
        id: TableId<T>,
        words: &[u64],
        upload: impl FnOnce(TableId<T>) -> Result<DeviceTable<T>, GpuError>,
    ) -> Result<DeviceTable<T>, GpuError> {
        let mut slot = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some((prior, table)) = slot.as_ref() {
            if !table.ctx.same_context(ctx) || prior != words {
                return Err(OpError::ForeignTable.into());
            }
            return Ok(table.clone());
        }
        let table = upload(id)?.into_read_only();
        *slot = Some((words.to_vec(), table.clone()));
        Ok(table)
    }
}
