//! Resident Bytecode projections for `Family::BigintRecord` and Xbigint `Family::Port`
//! behind `hosted_groups`, `Sources`, `ProjectionPlan`, and `ResidentProjection`.

use std::cell::Cell;
use std::ffi::c_void;
use std::fmt::{Debug, Formatter, Result as FmtResult};
use std::mem::size_of;
use std::ptr;
use std::sync::{Arc, Mutex, PoisonError};

use binary_jolt_arith::MemoryFamily;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::stages::hosted::device::HostedDeviceSpec;
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_prover::state::ProofScope;
use binary_jolt_transcript::schedule::Failure;
use binary_jolt_verifier::bitz::bigint::pointer::BigintPointer;
use binary_jolt_verifier::bitz::bigint::BigintClassPlacement;
use binary_jolt_verifier::bitz::bridge::bigint_record::BigintRecordReduction;
use binary_jolt_verifier::bitz::bridge::certificate::PointerRelation;
use binary_jolt_verifier::bitz::bridge::weights::Omega;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::points::equality_table;
use binary_jolt_verifier::stages::link::keccak::RoutedClaims;
use binary_jolt_verifier::stages::link::pointer::MirrorCoefficients;
use binary_jolt_verifier::stages::link::record::RecordRelation;
use binary_jolt_verifier::stages::reduce::cycles::bits_reduction::BitsColumnClaim;
use binary_jolt_verifier::stages::reduce::cycles::family::TensorClaim;
use binary_jolt_verifier::stages::reduce::ports::{PortClaims, PortEndpoint, PortGeometry};
use jolt_field::{One, Zero, F128};
use jolt_transcript::ClearDomain;

use super::view::ResidentBigintPortView;
use super::{
    dispatch_kernel, launch_committed_indicators, launch_project_indicator, BigintBlockDesc,
    BigintCommittedIndicatorArgs, BigintProductTerm, BigintProjectIndicatorArgs,
    BigintScheduleError, MAX_RECORD_BITS, MAX_SUMCHECK_DEGREE, MAX_SUMCHECK_FACTORS,
};
use crate::device::ffi::Handle;
#[cfg(all(test, feature = "cuda"))]
use crate::device::ffi::SUCCESS;
use crate::device::plan::SCRATCH_PARTIALS;
use crate::device::schedule::bytecode::projection::{
    Family, Group, Operation, Piece, ProjectionPlan, ResidentProjection, Sources, Step,
};
use crate::device::schedule::hosted_records::launchers;
use crate::device::schedule::hosted_records::ports::{PortProjectionPlan, PortSourceBinding};
use crate::device::schedule::ram::ports::history::HistoryIdentity;
use crate::device::schedule::ScheduleError;
use crate::device::{DeviceTable, ProofContext, Shape, TableId};

const BLOCK_DESC_FIELDS: usize = size_of::<BigintBlockDesc>() / size_of::<F128>();
const PRODUCT_TERM_FIELDS: usize = size_of::<BigintProductTerm>() / size_of::<F128>();

const _: () = {
    assert!(size_of::<BigintBlockDesc>() == BLOCK_DESC_FIELDS * size_of::<F128>());
    assert!(size_of::<BigintProductTerm>() == PRODUCT_TERM_FIELDS * size_of::<F128>());
    assert!(size_of::<BigintSumcheckRoundArgs>() == 88);
    assert!(size_of::<BigintSumcheckOutputsArgs>() == 56);
};

#[repr(C)]
struct BigintSumcheckRoundArgs {
    src: *const c_void,
    dst: *mut c_void,
    challenge: *const c_void,
    terms: *const BigintProductTerm,
    coefficient: *const c_void,
    out: *mut c_void,
    scratch: Handle,
    scratch_partials: u64,
    num_cols: u32,
    src_stride: u32,
    dst_stride: u32,
    pairs: u32,
    num_terms: u32,
    degree: u32,
}

#[repr(C)]
struct BigintSumcheckOutputsArgs {
    certificate: *const BigintProductTerm,
    certificate_len: u64,
    src: *const c_void,
    dst: *mut c_void,
    challenge: *const c_void,
    out: *mut c_void,
    num_cols: u32,
    count: u32,
}

launchers! {
    "bjg_bigint_sumcheck_round" => fn launch_sumcheck_round(BigintSumcheckRoundArgs);
    "bjg_bigint_sumcheck_outputs" => fn launch_sumcheck_outputs(BigintSumcheckOutputsArgs);
}

/// Computes a checked, provenance-sound device pointer offset into `table` using
/// `wrapping_byte_add` (never `pointer::add` on `ptr::without_provenance` device addresses).
fn checked_device_ptr<T>(
    table: &DeviceTable<F128>,
    elem_offset: usize,
    elem_count: usize,
) -> Result<*const T, Failure> {
    let byte_offset = elem_offset
        .checked_mul(size_of::<T>())
        .ok_or(Failure::TableShape)?;
    let byte_end = elem_offset
        .checked_add(elem_count)
        .and_then(|n| n.checked_mul(size_of::<T>()))
        .ok_or(Failure::TableShape)?;
    let capacity = table
        .len()
        .checked_mul(size_of::<F128>())
        .ok_or(Failure::TableShape)?;
    if byte_end > capacity {
        return Err(Failure::TableShape);
    }
    Ok(table.device().wrapping_byte_add(byte_offset).cast())
}

fn pack_u32_pair(lo: u32, hi: u32) -> u64 {
    u64::from(lo) | (u64::from(hi) << 32)
}

fn pack_u64_pair(lo: u64, hi: u64) -> F128 {
    F128::from_raw(u128::from(lo) | (u128::from(hi) << 64))
}

fn push_u32_slice(out: &mut Vec<F128>, values: &[u32]) {
    if values.is_empty() {
        out.push(F128::zero());
        return;
    }
    out.extend(values.chunks(4).map(|chunk| {
        let get = |idx| chunk.get(idx).copied().unwrap_or(0);
        pack_u64_pair(pack_u32_pair(get(0), get(1)), pack_u32_pair(get(2), get(3)))
    }));
}

fn push_blocks(out: &mut Vec<F128>, blocks: &[BigintBlockDesc]) {
    if blocks.is_empty() {
        out.push(F128::zero());
        return;
    }
    for block in blocks {
        out.push(pack_u64_pair(
            block.rect_row,
            pack_u32_pair(block.rect_col, block.rect_log_cols),
        ));
        out.push(pack_u64_pair(
            pack_u32_pair(block.first_indicator, block.log_width),
            pack_u32_pair(block.first_rank, block.rank_end),
        ));
    }
}

fn push_terms(out: &mut Vec<F128>, terms: &[BigintProductTerm]) {
    if terms.is_empty() {
        out.push(F128::zero());
        return;
    }
    for term in terms {
        out.push(pack_u64_pair(term.coeff[0], term.coeff[1]));
        out.push(pack_u64_pair(
            pack_u32_pair(term.num_factors, term.reserved),
            pack_u32_pair(term.factors[0], term.factors[1]),
        ));
        for &[a, b, c, d] in term.factors[2..].as_chunks::<4>().0 {
            out.push(pack_u64_pair(pack_u32_pair(a, b), pack_u32_pair(c, d)));
        }
    }
}

pub(super) fn encode_term(coeff: F128, factors: &[usize]) -> Result<BigintProductTerm, Failure> {
    if factors.len() > MAX_SUMCHECK_FACTORS {
        return Err(Failure::RoundWidth);
    }
    let raw = coeff.to_raw();
    let mut packed = [0u32; MAX_SUMCHECK_FACTORS];
    for (slot, &factor) in packed.iter_mut().zip(factors) {
        *slot = u32::try_from(factor).map_err(|_| Failure::TableShape)?;
    }
    Ok(BigintProductTerm {
        coeff: [raw as u64, (raw >> 64) as u64],
        num_factors: factors.len() as u32,
        reserved: 0,
        factors: packed,
    })
}

fn pointer_blocks(pointer: &BigintPointer) -> Result<Vec<BigintBlockDesc>, ScheduleError> {
    let invalid = || ScheduleError::at(0, Failure::TableShape);
    pointer
        .blocks()
        .iter()
        .map(|block| {
            let rect = block.rect();
            let cols = block.columns();
            if !cols.len().is_power_of_two() {
                return Err(invalid());
            }
            Ok(BigintBlockDesc {
                rect_row: rect.row,
                rect_col: u32::try_from(rect.column).map_err(|_| invalid())?,
                rect_log_cols: rect.log_columns,
                first_indicator: u32::try_from(cols.start).map_err(|_| invalid())?,
                log_width: cols.len().ilog2(),
                first_rank: u32::try_from(block.records().start).map_err(|_| invalid())?,
                rank_end: u32::try_from(block.records().end).map_err(|_| invalid())?,
            })
        })
        .collect()
}

/// Evaluates resident committed indicator MLEs directly from `committed` (`BitsRow = [u64; 4]`
/// packed as 2 `F128`s per row) at `point` (supporting singleton `point.is_empty()`).
pub fn eval_committed_indicators(
    ctx: &ProofContext,
    committed: &DeviceTable<F128>,
    reduction: &BigintRecordReduction,
    point: Option<&DeviceTable<F128>>,
    blocks_id: TableId<F128>,
    out_id: TableId<F128>,
) -> Result<Vec<F128>, BigintScheduleError> {
    let log_records = reduction.shape().log_records();
    let records = 1usize << log_records;
    let indicator_count = reduction.pointer().pointer().committed_bits();
    if !committed.len().is_multiple_of(2)
        || log_records > MAX_RECORD_BITS
        || (log_records == 0 && point.is_some_and(|p| !p.is_empty()))
        || (log_records != 0 && point.is_none_or(|p| p.len() != log_records))
        || !ctx.same_context(&committed.ctx)
        || point.is_some_and(|p| !ctx.same_context(&p.ctx))
    {
        return Err(BigintScheduleError::Shape(
            "invalid committed indicator dimensions or context",
        ));
    }
    let blocks = pointer_blocks(reduction.pointer())?;
    let mut packed_blocks = Vec::with_capacity((blocks.len() * BLOCK_DESC_FIELDS).max(1));
    push_blocks(&mut packed_blocks, &blocks);
    let blocks_table = DeviceTable::from_host(ctx, blocks_id, &packed_blocks)?;
    let out = ctx.reserve(out_id, indicator_count.max(1))?;
    let mut point_ptrs = [ptr::null::<c_void>(); MAX_RECORD_BITS];
    if let Some(point_table) = point {
        for (b, slot) in point_ptrs.iter_mut().take(log_records).enumerate() {
            *slot = checked_device_ptr::<F128>(point_table, b, 1)
                .map_err(|f| ScheduleError::at(0, f))?
                .cast();
        }
    }
    let args = BigintCommittedIndicatorArgs {
        committed_words: committed.device().cast(),
        blocks: blocks_table.device().cast(),
        out: out.device_mut().cast(),
        committed_rows: (committed.len() / 2) as u64,
        block_count: blocks.len() as u32,
        records: records as u32,
        indicator_count: indicator_count as u32,
        record_bits: log_records as u32,
        point: point_ptrs,
    };
    let mut tables = vec![committed.clone(), blocks_table.clone(), out.clone()];
    if let Some(point_table) = point {
        tables.push(point_table.clone());
    }
    dispatch_kernel(
        ctx,
        "bjg_bigint_committed_indicators",
        tables.iter(),
        |stream| {
            // SAFETY: all tables belong to `ctx`, match validated lengths, and are ordered on `stream`.
            unsafe { launch_committed_indicators(&args, stream) }
        },
    )?;
    let mut values = out.to_host()?;
    values.truncate(indicator_count);
    Ok(values)
}

#[derive(Clone)]
struct BoundRecordReduction {
    proof: ProofScope,
    reduction: Arc<BigintRecordReduction>,
    num_cols: usize,
    num_reads: usize,
    terms_len: usize,
    blocks_off: usize,
    f128_off: usize,
    u32_off: usize,
    packed: Arc<[F128]>,
}

/// Resident Bytecode `ProjectionPlan` for one `Family::BigintRecord { class }` group.
/// Declares static table capacities purely from `BigintClassPlacement`, binds the proof-time
/// `BigintRecordReduction` with `ProofScope` validation, and projects affine indicator columns
/// directly from `sources.committed` on device (supporting singleton classes `rounds == 0`).
pub struct BigintRecordProjectionPlan {
    class: usize,
    fields: usize,
    log_records: usize,
    records: usize,
    live: usize,
    max_cols: usize,
    max_terms: usize,
    max_read_entries: usize,
    degrees: Vec<usize>,
    pointer: BigintPointer,
    blocks: Vec<BigintBlockDesc>,
    meta_id: TableId<F128>,
    banks_id: [TableId<F128>; 2],
    bound: Mutex<Option<BoundRecordReduction>>,
}

impl Debug for BigintRecordProjectionPlan {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        f.debug_struct("BigintRecordProjectionPlan")
            .field("class", &self.class)
            .field("fields", &self.fields)
            .field("rounds", &self.degrees.len())
            .finish_non_exhaustive()
    }
}

impl BigintRecordProjectionPlan {
    /// Declares table capacities purely from the static `BigintClassPlacement` before proving.
    /// Call [`Self::bind_reduction`] at proof time once the bridge prepares `BigintRecordReduction`.
    pub fn declare(
        shape: &mut Shape,
        group: &Group,
        stage: u32,
        class_placement: &BigintClassPlacement,
    ) -> Result<Self, ScheduleError> {
        let invalid = || ScheduleError::at(0, Failure::TableShape);
        let pointer = class_placement.pointer().ok_or_else(invalid)?.clone();
        let expected_fields = BigintRecordReduction::planned_claim_count(class_placement);
        let planned_degrees =
            BigintRecordReduction::planned_degrees(class_placement).map_err(|_| invalid())?;
        let log_records = planned_degrees.len();
        let live = usize::try_from(class_placement.live()).map_err(|_| invalid())?;
        if group.family
            != (Family::BigintRecord {
                class: class_placement.ordinal(),
            })
            || group.degrees.len() != 1
            || group.sender != 0
            || group.fields != expected_fields
            || group.degrees[0] != planned_degrees
            || log_records > MAX_RECORD_BITS
            || planned_degrees.iter().any(|&d| d > MAX_SUMCHECK_DEGREE)
        {
            return Err(invalid());
        }
        let records = 1usize.checked_shl(log_records as u32).ok_or_else(invalid)?;
        let blocks = pointer_blocks(&pointer)?;
        let log_t = pointer.pointer().log_t() as usize;
        let ones_t = vec![F128::one(); log_t];
        let coeffs =
            vec![F128::one(); MirrorCoefficients::affine_draws(pointer.pointer().widths())];
        let relation =
            PointerRelation::new(pointer.pointer(), &ones_t, &coeffs).map_err(|_| invalid())?;
        let max_reads = relation.read_count();
        let max_read_entries = max_reads
            .checked_mul(pointer.pointer().committed_bits())
            .ok_or_else(invalid)?;
        let max_cols = max_reads.checked_add(3).ok_or_else(invalid)?;
        let max_terms = relation.terms(1, 1 + max_reads).len() + 1;

        let lo_bits = log_records / 2;
        let eq_split_fields = (1usize << lo_bits) + (1usize << (log_records - lo_bits));
        let mut meta_fields = (max_terms * PRODUCT_TERM_FIELDS).max(1);
        for term in [
            (blocks.len() * BLOCK_DESC_FIELDS).max(1),
            2 * eq_split_fields,
            max_reads,
            max_read_entries,
            (3 + 2 * max_reads + max_read_entries).div_ceil(4),
        ] {
            meta_fields = meta_fields.checked_add(term).ok_or_else(invalid)?;
        }
        let bank0_fields = max_cols.checked_mul(records).ok_or_else(invalid)?.max(1);
        let bank1_fields = max_cols
            .checked_mul((records / 2).max(1))
            .ok_or_else(invalid)?
            .max(1);
        let mut alloc = |len| {
            shape
                .table::<F128>(len, stage..=stage)
                .map_err(|_| invalid())
        };
        let meta_id = alloc(meta_fields)?;
        let banks_id = [alloc(bank0_fields)?, alloc(bank1_fields)?];
        Ok(Self {
            class: class_placement.ordinal(),
            fields: expected_fields,
            log_records,
            records,
            live,
            max_cols,
            max_terms,
            max_read_entries,
            degrees: planned_degrees,
            pointer,
            blocks,
            meta_id,
            banks_id,
            bound: Mutex::new(None),
        })
    }

    fn compile_bound(
        &self,
        proof: ProofScope,
        reduction: Arc<BigintRecordReduction>,
    ) -> Result<BoundRecordReduction, BigintScheduleError> {
        let invalid = || ScheduleError::at(0, Failure::TableShape);
        if reduction.pointer() != &self.pointer
            || reduction.degrees() != self.degrees.as_slice()
            || reduction.read_count::<ClearDomain>() != self.fields
            || reduction.shape().log_records() != self.log_records
            || reduction.shape().live() != self.live
            || reduction.tau().len() != self.log_records
        {
            return Err(BigintScheduleError::Shape(
                "proof-time BigintRecordReduction disagrees with declared class placement",
            ));
        }
        let [omega] = reduction.offset_weights() else {
            return Err(invalid().into());
        };
        let certificate = reduction.certificate();
        let num_reads = certificate.read_count();
        let num_cols = num_reads + 3;
        let mut terms = certificate
            .terms()
            .into_iter()
            .filter(|t| !t.coefficient.is_zero())
            .map(|t| encode_term(t.coefficient, &t.factors))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| invalid())?;
        let mut factors = vec![num_cols - 1];
        factors.extend(1..=reduction.shape().relation().digits().len());
        terms.push(encode_term(F128::one(), &factors).map_err(|_| invalid())?);

        let relation = certificate.relation();
        let u32_of = |n: usize| u32::try_from(n).map_err(|_| invalid());
        let (mut col_consts, mut read_cols, mut read_weights) =
            (Vec::with_capacity(num_reads), Vec::new(), Vec::new());
        let mut col_descs = Vec::with_capacity(2 * num_reads);
        for read in relation.reads() {
            let offset = read_cols.len();
            for (col, &weight) in relation
                .indicator_weights(read)
                .map_err(|_| invalid())?
                .iter()
                .enumerate()
            {
                if !weight.is_zero() {
                    read_cols.push(u32_of(col)?);
                    read_weights.push(weight);
                }
            }
            col_consts.push(read.constant());
            col_descs.extend([u32_of(offset)?, u32_of(read_cols.len() - offset)?]);
        }
        if num_cols > self.max_cols
            || terms.len() > self.max_terms
            || read_cols.len() > self.max_read_entries
        {
            return Err(BigintScheduleError::Shape(
                "compiled record expression exceeds declared table capacities",
            ));
        }
        let lo_bits = self.log_records / 2;
        let tau = reduction.tau();
        let eq_tau_lo = equality_table(&tau[..lo_bits]).map_err(|_| invalid())?;
        let eq_tau_hi = equality_table(&tau[lo_bits..]).map_err(|_| invalid())?;

        // `terms` sits at offset 0 so sumcheck rounds and outputs pass `meta.device()` directly.
        let mut packed = Vec::new();
        push_terms(&mut packed, &terms);
        let blocks_off = packed.len();
        push_blocks(&mut packed, &self.blocks);
        let f128_off = packed.len();
        packed.extend_from_slice(&eq_tau_lo);
        packed.extend_from_slice(&eq_tau_hi);
        match rank1_omega(omega, self.log_records, reduction.r_bit())? {
            Some((point, coeff)) => {
                let w_lo = equality_table(&point[..lo_bits]).map_err(|_| invalid())?;
                let w_hi = equality_table(&point[lo_bits..]).map_err(|_| invalid())?;
                packed.extend(w_lo.into_iter().map(|v| coeff * v));
                packed.extend_from_slice(&w_hi);
            }
            None => packed.resize(
                packed.len() + eq_tau_lo.len() + eq_tau_hi.len(),
                F128::zero(),
            ),
        }
        let consts_off = u32_of(packed.len() - f128_off)?;
        packed.extend_from_slice(&col_consts);
        let weights_off = u32_of(packed.len() - f128_off)?;
        packed.extend_from_slice(&read_weights);
        let u32_off = packed.len();
        let mut u32_meta = Vec::with_capacity(3 + col_descs.len() + read_cols.len());
        u32_meta.extend_from_slice(&[lo_bits as u32, consts_off, weights_off]);
        u32_meta.extend_from_slice(&col_descs);
        u32_meta.extend_from_slice(&read_cols);
        push_u32_slice(&mut packed, &u32_meta);

        Ok(BoundRecordReduction {
            proof,
            reduction,
            num_cols,
            num_reads,
            terms_len: terms.len(),
            blocks_off,
            f128_off,
            u32_off,
            packed: packed.into(),
        })
    }

    /// Binds the proof-time `BigintRecordReduction` to this plan for `proof`.
    pub fn bind_reduction(
        &self,
        proof: ProofScope,
        reduction: Arc<BigintRecordReduction>,
    ) -> Result<(), BigintScheduleError> {
        let bound = self.compile_bound(proof, reduction)?;
        let mut slot = self
            .bound
            .lock()
            .map_err(|_| BigintScheduleError::DeviceFault)?;
        *slot = Some(bound);
        Ok(())
    }

    pub(super) fn clear_reduction(&self, proof: ProofScope) {
        let mut slot = self.bound.lock().unwrap_or_else(PoisonError::into_inner);
        if slot.as_ref().is_some_and(|bound| bound.proof == proof) {
            *slot = None;
        }
    }

    pub fn class(&self) -> usize {
        self.class
    }

    #[cfg(all(test, feature = "cuda"))]
    pub(super) fn prepare_for_test<'a>(
        &'a self,
        ctx: &'a ProofContext,
        expected_proof: Option<ProofScope>,
        committed: &'a DeviceTable<F128>,
        members: &'a [Box<dyn HostedProver>],
    ) -> Result<PreparedBigintRecord<'a>, BinaryJoltProverError> {
        self.prepare_inner(ctx, expected_proof, committed, members)
    }

    fn prepare_inner<'a>(
        &'a self,
        ctx: &'a ProofContext,
        expected_proof: Option<ProofScope>,
        committed: &'a DeviceTable<F128>,
        members: &'a [Box<dyn HostedProver>],
    ) -> Result<PreparedBigintRecord<'a>, BinaryJoltProverError> {
        let _span = tracing::info_span!(
            "cuda.memory.bytecode.record_check.upload.bigint",
            class = self.class
        )
        .entered();
        let dev_err = |e: BigintScheduleError| BinaryJoltProverError::Device(Box::new(e));
        let fail_err = |f| BinaryJoltProverError::Device(Box::new(ScheduleError::at(0, f)));
        let shape_err = || fail_err(Failure::TableShape);
        let gpu_err = |e| BinaryJoltProverError::Device(Box::new(ScheduleError::Gpu(e)));
        let bound = {
            let slot = self
                .bound
                .lock()
                .map_err(|_| dev_err(BigintScheduleError::DeviceFault))?;
            slot.as_ref()
                .ok_or_else(|| {
                    dev_err(BigintScheduleError::Shape(
                        "record projection requires a proof-time bound BigintRecordReduction",
                    ))
                })?
                .clone()
        };
        if expected_proof.is_some_and(|proof| bound.proof != proof) {
            return Err(dev_err(BigintScheduleError::GenerationMismatch));
        }
        let reduction = bound.reduction;
        let [member] = members else {
            return Err(shape_err());
        };
        if member.degrees() != self.degrees || member.input_claim() != reduction.input_claim() {
            return Err(shape_err());
        }
        match member.device_spec() {
            Some(HostedDeviceSpec::BigintRecord(spec)) => {
                if spec.indicator_count != self.fields {
                    return Err(shape_err());
                }
            }
            Some(HostedDeviceSpec::ResidentBigintRecord(spec)) => {
                if spec.indicator_count != self.fields
                    || spec.log_records != self.log_records
                    || spec.live != reduction.shape().live()
                {
                    return Err(shape_err());
                }
            }
            _ => return Err(shape_err()),
        }
        if !committed.len().is_multiple_of(2) || !ctx.same_context(&committed.ctx) {
            return Err(shape_err());
        }
        let live = reduction.shape().live().min(self.records);
        let coverage = reduction.coverage_coefficient();
        let meta = DeviceTable::from_host(ctx, self.meta_id, &bound.packed).map_err(gpu_err)?;
        let bank0 = ctx
            .reserve(self.banks_id[0], (bound.num_cols * self.records).max(1))
            .map_err(gpu_err)?;
        let bank1 = ctx
            .reserve(
                self.banks_id[1],
                (bound.num_cols * (self.records / 2).max(1)).max(1),
            )
            .map_err(gpu_err)?;

        let ptr_of = |off, len| checked_device_ptr::<F128>(&meta, off, len).map_err(fail_err);
        let blocks_ptr = ptr_of(
            bound.blocks_off,
            (self.blocks.len() * BLOCK_DESC_FIELDS).max(1),
        )?
        .cast();
        let f128_ptr = ptr_of(bound.f128_off, bound.u32_off - bound.f128_off)?.cast();
        let u32_ptr = ptr_of(bound.u32_off, bound.packed.len() - bound.u32_off)?.cast();
        let cov_raw = coverage.to_raw();
        let args = BigintProjectIndicatorArgs {
            committed_words: committed.device().cast(),
            blocks: blocks_ptr,
            read_cols: u32_ptr,
            read_weights: f128_ptr,
            dest: bank0.device_mut().cast(),
            committed_rows: (committed.len() / 2) as u64,
            constant: [cov_raw as u64, (cov_raw >> 64) as u64],
            block_count: self.blocks.len() as u32,
            read_len: u32::try_from(bound.num_reads).map_err(|_| shape_err())?,
            records: u32::try_from(self.records).map_err(|_| shape_err())?,
            reserved: u32::try_from(live).map_err(|_| shape_err())?,
        };
        let tables = [committed.clone(), meta.clone(), bank0.clone()];
        dispatch_kernel(
            ctx,
            "bjg_bigint_project_indicator",
            tables.iter(),
            |stream| {
                // SAFETY: all pointers lie inside leased tables on `ctx` within declared bounds.
                unsafe { launch_project_indicator(&args, stream) }
            },
        )
        .map_err(gpu_err)?;

        Ok(PreparedBigintRecord {
            plan: self,
            reduction,
            num_cols: bound.num_cols,
            terms_len: bound.terms_len,
            committed,
            meta,
            banks: [bank0, bank1],
            bound_rounds: Cell::new(0),
        })
    }
}

impl ProjectionPlan for BigintRecordProjectionPlan {
    fn scratch_fields(&self) -> usize {
        0
    }

    fn prepare<'a>(
        &'a self,
        sources: Sources<'a>,
        members: &'a [Box<dyn HostedProver>],
    ) -> Result<Box<dyn ResidentProjection + 'a>, BinaryJoltProverError> {
        let committed = sources.committed.ok_or_else(|| {
            BinaryJoltProverError::Device(Box::new(ScheduleError::at(0, Failure::TableShape)))
        })?;
        Ok(Box::new(self.prepare_inner(
            sources.context,
            Some(sources.proof),
            committed,
            members,
        )?))
    }
}

impl ProjectionPlan for Arc<BigintRecordProjectionPlan> {
    fn scratch_fields(&self) -> usize {
        (**self).scratch_fields()
    }

    fn prepare<'a>(
        &'a self,
        sources: Sources<'a>,
        members: &'a [Box<dyn HostedProver>],
    ) -> Result<Box<dyn ResidentProjection + 'a>, BinaryJoltProverError> {
        (**self).prepare(sources, members)
    }
}

fn rank1_omega<'a>(
    omega: &'a Omega,
    log_records: usize,
    r_bit: &[F128],
) -> Result<Option<(&'a [F128], F128)>, BigintScheduleError> {
    let mut point: Option<&'a [F128]> = None;
    let mut coeff = F128::zero();
    for tensor in omega.table_tensors() {
        if tensor.start() != 0
            || tensor.low_log() != 0
            || tensor.point().len() != log_records
            || point.is_some_and(|prev| prev != tensor.point())
        {
            return Err(BigintScheduleError::Shape(
                "incompatible bigint record omega window",
            ));
        }
        point = Some(tensor.point());
        let folded = tensor
            .fold_bits(r_bit)
            .map_err(BinaryJoltVerifierError::from)?;
        coeff += folded.first().copied().unwrap_or_default();
    }
    Ok(point.filter(|_| !coeff.is_zero()).map(|pt| (pt, coeff)))
}

pub(super) struct PreparedBigintRecord<'a> {
    plan: &'a BigintRecordProjectionPlan,
    reduction: Arc<BigintRecordReduction>,
    num_cols: usize,
    terms_len: usize,
    committed: &'a DeviceTable<F128>,
    meta: DeviceTable<F128>,
    banks: [DeviceTable<F128>; 2],
    bound_rounds: Cell<usize>,
}

impl PreparedBigintRecord<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "validated device pointers, round/degree, challenge lookup, scratch, and output destination"
    )]
    fn exec_round(
        &self,
        bank_ptrs: [*const c_void; 2],
        terms_ptr: *const c_void,
        round: usize,
        degree: u8,
        challenge: impl Fn(usize) -> Result<*const c_void, Failure>,
        coeff_ptr: *const c_void,
        scratch: Handle,
        dest: *mut c_void,
        stream: *mut c_void,
    ) -> Result<i32, Failure> {
        if self.plan.degrees.get(round) != Some(&usize::from(degree)) {
            return Err(Failure::RoundWidth);
        }
        let bound = self.bound_rounds.get();
        let (src, dst, ch, src_stride, dst_stride) = if round == bound {
            (
                bank_ptrs[round & 1],
                ptr::null_mut(),
                ptr::null(),
                self.plan.records >> round,
                0,
            )
        } else if bound + 1 == round {
            (
                bank_ptrs[bound & 1],
                bank_ptrs[round & 1].cast_mut(),
                challenge(bound)?,
                self.plan.records >> bound,
                self.plan.records >> round,
            )
        } else {
            return Err(Failure::TableShape);
        };
        let round_args = BigintSumcheckRoundArgs {
            src,
            dst,
            challenge: ch,
            terms: terms_ptr.cast(),
            coefficient: coeff_ptr,
            out: dest,
            scratch,
            scratch_partials: SCRATCH_PARTIALS,
            num_cols: self.num_cols as u32,
            src_stride: src_stride as u32,
            dst_stride: dst_stride as u32,
            pairs: (self.plan.records >> (round + 1)) as u32,
            num_terms: self.terms_len as u32,
            degree: u32::from(degree),
        };
        // SAFETY: pointers are validated device pointers on `stream`.
        let status = unsafe { launch_sumcheck_round(&round_args, stream) };
        if !ch.is_null() {
            self.bound_rounds.set(round);
        }
        Ok(status)
    }

    fn exec_outputs(
        &self,
        bank_ptrs: [*const c_void; 2],
        terms_ptr: *const c_void,
        fields: usize,
        challenge: impl Fn(usize) -> Result<*const c_void, Failure>,
        dest: *mut c_void,
        stream: *mut c_void,
    ) -> Result<i32, Failure> {
        if fields != self.plan.fields {
            return Err(Failure::TableShape);
        }
        let rounds = self.plan.log_records;
        let bound = self.bound_rounds.get();
        let (src, dst, ch) = if bound == rounds {
            (bank_ptrs[rounds & 1], ptr::null_mut(), ptr::null())
        } else if bound + 1 == rounds {
            (
                bank_ptrs[bound & 1],
                bank_ptrs[rounds & 1].cast_mut(),
                challenge(bound)?,
            )
        } else {
            return Err(Failure::TableShape);
        };
        let args = BigintSumcheckOutputsArgs {
            certificate: terms_ptr.cast(),
            certificate_len: (self.terms_len - 1) as u64,
            src,
            dst,
            challenge: ch,
            out: dest,
            num_cols: self.num_cols as u32,
            count: fields as u32,
        };
        // SAFETY: the banks, certificate terms and output are leased on this stream.
        let status = unsafe { launch_sumcheck_outputs(&args, stream) };
        if !ch.is_null() {
            self.bound_rounds.set(rounds);
        }
        Ok(status)
    }
}

#[cfg(all(test, feature = "cuda"))]
impl PreparedBigintRecord<'_> {
    fn dispatch_test_step(
        &self,
        ctx: &ProofContext,
        name: &'static str,
        tables: &[DeviceTable<F128>],
        challenges: Option<&DeviceTable<F128>>,
        run: impl FnOnce(
            [*const c_void; 2],
            &dyn Fn(usize) -> Result<*const c_void, Failure>,
            *mut c_void,
        ) -> Result<i32, Failure>,
    ) -> Result<(), BigintScheduleError> {
        let mut inner_err = None;
        let challenge_ptr = |b| {
            let ch = challenges.ok_or(Failure::UnsetValue)?;
            checked_device_ptr::<F128>(ch, b, 1)
                .map(|p| p.cast())
                .map_err(|_| Failure::UnsetValue)
        };
        let banks = [self.banks[0].device(), self.banks[1].device()];
        dispatch_kernel(ctx, name, tables.iter(), |stream| {
            match run(banks, &challenge_ptr, stream) {
                Ok(status) => status,
                Err(fail) => {
                    inner_err = Some(fail);
                    SUCCESS
                }
            }
        })?;
        inner_err.map_or(Ok(()), |fail| Err(ScheduleError::at(0, fail).into()))
    }

    pub(super) fn run_round_for_test(
        &self,
        ctx: &ProofContext,
        round: usize,
        degree: u8,
        challenges: Option<&DeviceTable<F128>>,
        coeff: &DeviceTable<F128>,
        out_id: TableId<F128>,
    ) -> Result<Vec<F128>, BigintScheduleError> {
        if coeff.len() != 1
            || !ctx.same_context(&coeff.ctx)
            || challenges.is_some_and(|c| !ctx.same_context(&c.ctx))
        {
            return Err(BigintScheduleError::Shape(
                "invalid device round test table context or length",
            ));
        }
        let out = ctx.reserve(out_id, usize::from(degree) + 1)?;
        let mut tables = vec![
            self.meta.clone(),
            self.banks[0].clone(),
            self.banks[1].clone(),
            coeff.clone(),
            out.clone(),
        ];
        tables.extend(challenges.cloned());
        self.dispatch_test_step(
            ctx,
            "bjg_bigint_sumcheck_round",
            &tables,
            challenges,
            |banks, ch, stream| {
                self.exec_round(
                    banks,
                    self.meta.device(),
                    round,
                    degree,
                    ch,
                    coeff.device(),
                    ctx.scratch(),
                    out.device_mut(),
                    stream,
                )
            },
        )?;
        Ok(out.to_host()?)
    }

    pub(super) fn run_outputs_for_test(
        &self,
        ctx: &ProofContext,
        challenges: Option<&DeviceTable<F128>>,
        out_id: TableId<F128>,
    ) -> Result<Vec<F128>, BigintScheduleError> {
        let expected_len = self.plan.log_records;
        if (expected_len == 0 && challenges.is_some_and(|c| !c.is_empty()))
            || (expected_len != 0 && challenges.is_none_or(|c| c.len() != expected_len))
            || challenges.is_some_and(|c| !ctx.same_context(&c.ctx))
        {
            return Err(BigintScheduleError::Shape(
                "invalid device output challenge table length or context",
            ));
        }
        let out = ctx.reserve(out_id, self.plan.fields.max(1))?;
        let mut tables = vec![
            self.banks[0].clone(),
            self.banks[1].clone(),
            self.meta.clone(),
            out.clone(),
        ];
        tables.extend(challenges.cloned());
        self.dispatch_test_step(
            ctx,
            "bjg_bigint_sumcheck_outputs",
            &tables,
            challenges,
            |banks, ch, stream| {
                self.exec_outputs(
                    banks,
                    self.meta.device(),
                    self.plan.fields,
                    ch,
                    out.device_mut(),
                    stream,
                )
            },
        )?;
        let mut vals = out.to_host()?;
        vals.truncate(self.plan.fields);
        Ok(vals)
    }
}

impl ResidentProjection for PreparedBigintRecord<'_> {
    fn inputs(&self) -> Vec<&DeviceTable<F128>> {
        vec![self.committed, &self.meta, &self.banks[0], &self.banks[1]]
    }

    fn enqueue(&self, member: usize, step: Step<'_>) -> Result<i32, Failure> {
        if member != 0 {
            return Err(Failure::TableShape);
        }
        let terms_ptr = step.input(&self.meta)?;
        let bank_ptrs = [step.input(&self.banks[0])?, step.input(&self.banks[1])?];
        match step.operation {
            Operation::Round { round, degree } => self.exec_round(
                bank_ptrs,
                terms_ptr,
                round,
                degree,
                |b| step.challenge(b),
                step.coefficient()?,
                step.slots.scratch(),
                step.destination,
                step.stream,
            ),
            Operation::Outputs { fields } => self.exec_outputs(
                bank_ptrs,
                terms_ptr,
                fields,
                |b| step.challenge(b),
                step.destination,
                step.stream,
            ),
        }
    }

    fn piece(&self) -> Result<Piece<'_>, BinaryJoltProverError> {
        Ok(Piece::Bigint(&self.reduction))
    }
}

/// Expected ordered member relations for one Xbigint port family in Bytecode:
/// the family's members (`PortAccess`, `PortWrite`, `PortBounds`, `PortOneHot`),
/// followed by `LinkAddr` and `LinkWeights` when linked.
pub fn expected_bigint_port_relations(
    geometry: &PortGeometry,
    linked: bool,
) -> Result<Vec<RecordRelation>, BigintScheduleError> {
    if geometry.kind() != Ok(MemoryFamily::Bigint) {
        return Err(BigintScheduleError::Shape(
            "expected MemoryFamily::Bigint port geometry",
        ));
    }
    let mut relations = geometry.family.members();
    if linked {
        relations.push(RecordRelation::LinkAddr);
        relations.push(RecordRelation::LinkWeights);
    }
    Ok(relations)
}

/// Proof-time binding handles for all declared resident Xbigint record and port
/// projection plans installed into a `Shape`'s hosted `memory.bytecode` layout.
#[derive(Clone, Debug, Default)]
pub struct BigintBytecodePlans {
    records: Vec<Arc<BigintRecordProjectionPlan>>,
    ports: Vec<Arc<PortProjectionPlan>>,
}

impl BigintBytecodePlans {
    pub(crate) fn new(
        records: Vec<Arc<BigintRecordProjectionPlan>>,
        ports: Vec<Arc<PortProjectionPlan>>,
    ) -> Self {
        Self { records, ports }
    }

    pub fn records(&self) -> &[Arc<BigintRecordProjectionPlan>] {
        &self.records
    }

    pub fn ports(&self) -> &[Arc<PortProjectionPlan>] {
        &self.ports
    }

    /// Releases every bound Z2 port view across all port plans so repeated cuts
    /// can cleanly re-reserve staged device tables on the same session.
    pub fn clear_port_views(&self) {
        for plan in &self.ports {
            plan.clear_source();
        }
    }

    /// Binds every proof-time `BigintRecordReduction` (in class ordinal order) to its
    /// declared `BigintRecordProjectionPlan` under `proof`.
    pub fn bind_record_reductions(
        &self,
        proof: ProofScope,
        reductions: impl IntoIterator<Item = Arc<BigintRecordReduction>>,
    ) -> Result<(), BigintScheduleError> {
        let reductions: Vec<_> = reductions.into_iter().collect();
        if reductions.len() != self.records.len() {
            return Err(BigintScheduleError::Shape(
                "record reduction count disagrees with declared bigint record plans",
            ));
        }
        for (plan, reduction) in self.records.iter().zip(reductions) {
            plan.bind_reduction(proof, reduction)?;
        }
        Ok(())
    }

    /// Binds every Z2 `ResidentBigintPortView` (by `family_id`) to its declared
    /// `PortProjectionPlan` under `(expected_identity, expected_invocation)`.
    pub fn bind_port_views(
        &self,
        views: &[ResidentBigintPortView],
        expected_identity: HistoryIdentity,
        expected_invocation: u64,
    ) -> Result<(), BigintScheduleError> {
        if views.len() != self.ports.len() {
            return Err(BigintScheduleError::Shape(
                "Z2 port view count disagrees with declared bigint port plans",
            ));
        }
        for plan in &self.ports {
            let view = views
                .iter()
                .find(|v| v.family_id() == plan.family_id())
                .ok_or(BigintScheduleError::Shape(
                    "missing Z2 port view for declared bigint port plan",
                ))?;
            if view.record_log() != plan.geometry().family.records
                || view.port_count() != plan.geometry().family.lowering.ports()
            {
                return Err(BigintScheduleError::Shape(
                    "Z2 port view geometry disagrees with declared bigint port plan",
                ));
            }
            view.verify_binding(expected_identity, expected_invocation)?;
            plan.bind_source(PortSourceBinding::Bigint {
                view: Box::new(view.clone()),
                expected_identity,
                expected_invocation,
                prefix: None,
            })?;
        }
        Ok(())
    }
}

/// Closes Xbigint advice/bridge/record endpoints together with port endpoints through the
/// verifier's `BigintRecordReduction::claims`, `PortClaims::new`, and `PortClaims::join`.
/// Keeps the increment column claim separate, preserves segment order and separate bit/lane
/// windows, and omits the zero-length record window at singleton.
pub struct ClosedBigintClaims {
    pub keccak: Option<RoutedClaims>,
    pub bigint: Option<Vec<TensorClaim>>,
    pub increment: Option<BitsColumnClaim<F128>>,
}

pub fn close_bigint_claims(
    advice_claims: Vec<TensorClaim>,
    record_reductions: &[(&BigintRecordReduction, &[F128], &[F128])],
    port_families: &[PortGeometry],
    port_endpoints: Vec<PortEndpoint>,
    keccak_prefix: Option<RoutedClaims>,
    increment: Option<BitsColumnClaim<F128>>,
) -> Result<ClosedBigintClaims, BigintScheduleError> {
    let mut bigint_claims = advice_claims;
    for &(reduction, point, indicators) in record_reductions {
        if point.len() != reduction.degrees().len() {
            return Err(BigintScheduleError::Shape(
                "bigint record endpoint dimension disagrees with reduction",
            ));
        }
        bigint_claims.extend(
            reduction
                .claims(point, indicators)
                .map_err(BinaryJoltVerifierError::from)?,
        );
    }
    let mut port_claims =
        PortClaims::new(port_families, port_endpoints).map_err(BinaryJoltVerifierError::from)?;
    let (keccak, bigint) = port_claims
        .join(
            keccak_prefix,
            (!bigint_claims.is_empty()).then_some(bigint_claims),
        )
        .map_err(BinaryJoltVerifierError::from)?;
    Ok(ClosedBigintClaims {
        keccak,
        bigint,
        increment,
    })
}
