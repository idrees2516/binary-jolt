use binary_jolt_arith::SHEET_COLUMNS;
use jolt_field::F128;

use super::{DeviceTable, FoldedWhirError, Span};
use crate::device::plan::SCRATCH_PARTIALS;
use crate::device::whir::OPEN;
use crate::device::ProofContext;

const MAX_BLOCKS: usize = 4_096;

fn blocks(rows: usize) -> usize {
    rows.div_ceil(256).min(MAX_BLOCKS)
}

pub(super) fn workspace(rows: usize) -> Result<u64, FoldedWhirError> {
    let log = rows.ilog2();
    let equality = (1_u64 << (log / 2)) + (1_u64 << log.div_ceil(2));
    let partials = (blocks(rows) + 1) as u64 * SHEET_COLUMNS as u64;
    (equality + partials)
        .checked_mul(16)
        .ok_or(FoldedWhirError::Geometry)
}

pub(super) fn evaluate(
    rows: &DeviceTable<[u64; 4]>,
    scratch: Span,
    point: &[F128],
) -> Result<Box<[F128; SHEET_COLUMNS]>, FoldedWhirError> {
    run_column_pass(
        &rows.ctx,
        "snapshot column pass",
        rows.lease.address() as u64,
        rows.len(),
        scratch,
        false,
        point,
    )
    .map(Box::new)
}

pub(in crate::device::whir) fn evaluate_resident_sheet(
    ctx: &ProofContext,
    rows_addr: u64,
    cycles: usize,
    point: &[F128],
) -> Result<[F128; SHEET_COLUMNS], FoldedWhirError> {
    let scratch = ctx
        .device()
        .plan
        .regions()
        .iter()
        .find(|(region, _)| region.name == OPEN)
        .map_or(
            Span {
                offset: 0,
                bytes: SCRATCH_PARTIALS * 16,
            },
            |(region, offset)| Span {
                offset: *offset,
                bytes: region.bytes,
            },
        );
    run_column_pass(
        ctx,
        "resident column pass",
        rows_addr,
        cycles,
        scratch,
        true,
        point,
    )
}

#[cfg(feature = "cuda")]
fn run_column_pass(
    ctx: &ProofContext,
    label: &'static str,
    rows_addr: u64,
    cycles: usize,
    scratch: Span,
    clamp_blocks: bool,
    point: &[F128],
) -> Result<[F128; SHEET_COLUMNS], FoldedWhirError> {
    use binary_jolt_kernels::column_pass::ColumnPassPlan;

    use crate::device::encoding::limbs;
    use crate::device::whir::stream::Stream;
    use native::{enqueue_snapshot_columns, BitsColumnsLaunch, BitsColumnsReduceLaunch, DevicePtr};

    let plan = ColumnPassPlan::new(cycles, point).map_err(|_| FoldedWhirError::Geometry)?;
    let equality = plan
        .low()
        .iter()
        .chain(plan.high())
        .flat_map(|&value| limbs(value))
        .collect::<Vec<_>>();
    let eq_bytes = size_of_val(equality.as_slice()) as u64;
    let out_bytes = SHEET_COLUMNS as u64 * 16;
    let blocks = if clamp_blocks {
        let avail = scratch
            .bytes
            .checked_sub(eq_bytes.saturating_add(out_bytes))
            .ok_or(FoldedWhirError::Geometry)?;
        let max_blocks = usize::try_from(avail / out_bytes).unwrap_or(MAX_BLOCKS);
        if max_blocks == 0 {
            return Err(FoldedWhirError::Geometry);
        }
        blocks(cycles).clamp(1, max_blocks)
    } else {
        blocks(cycles)
    };
    let partials_len = blocks * SHEET_COLUMNS;
    let partials = scratch.offset + eq_bytes;
    let out = partials + partials_len as u64 * 16;
    if !scratch.holds(out, out_bytes) {
        return Err(FoldedWhirError::Geometry);
    }
    let base = ctx.device().arena.addr() as u64;
    let cols = BitsColumnsLaunch {
        rows: DevicePtr(rows_addr),
        rows_len: cycles as u64 * 4,
        equalities: DevicePtr(base + scratch.offset),
        equalities_len: (equality.len() / 2) as u64,
        low_len: plan.low().len() as u64,
        high_len: plan.high().len() as u64,
        partials: DevicePtr(base + partials),
        partials_len: partials_len as u64,
        cycles: plan.rows() as u64,
        live_rows: plan.rows() as u64,
        suffix_weight: F128::from_raw(0),
        sheet: 0,
        blocks: blocks as u32,
    };
    let reduce = BitsColumnsReduceLaunch {
        partials: cols.partials,
        partials_len: cols.partials_len,
        blocks: u64::from(cols.blocks),
        out: DevicePtr(base + out),
        out_len: SHEET_COLUMNS as u64,
    };
    let stream = Stream::Arena(ctx.clone());
    stream.upload(scratch.offset, &equality)?;
    ctx.launch(label, std::iter::empty(), |stream| {
        // SAFETY: the packed row and scratch leases cover the checked ranges.
        unsafe { enqueue_snapshot_columns(stream, &cols, &reduce) }
    })?;
    let mut result = [0; 2 * SHEET_COLUMNS];
    stream.download(out, &mut result)?;
    Ok(std::array::from_fn(|i| {
        super::super::element([result[2 * i], result[2 * i + 1]])
    }))
}

#[cfg(not(feature = "cuda"))]
fn run_column_pass(
    _: &ProofContext,
    label: &'static str,
    _: u64,
    _: usize,
    _: Span,
    _: bool,
    _: &[F128],
) -> Result<[F128; SHEET_COLUMNS], FoldedWhirError> {
    use crate::device::ffi::ERROR_NO_DEVICE;
    use crate::device::GpuError;

    Err(GpuError::from_status(label, ERROR_NO_DEVICE).into())
}

#[cfg(feature = "cuda")]
mod native;
