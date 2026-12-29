use std::ffi::c_void;
use std::mem::size_of;
use std::num::NonZeroU64;

use binary_jolt_transcript::schedule::{
    EndState, Failure as ScheduleFailure, FieldSource, Op, Run, Schedule, Values,
};
use jolt_field::F128;

use super::fold::{DeviceFold, ScalarFold};
use super::launch::{AffineRecordTarget, ScalarPass};
use super::{backend, refuse, ArenaLaunch, Failure, FoldedWhirError, WhirArena, LANES};
use crate::device::context::lock;
#[cfg(not(feature = "cuda"))]
use crate::device::ffi::ERROR_NO_DEVICE;
use crate::device::ffi::{Handle, Status, SUCCESS};
use crate::device::schedule::{
    Producer, ProducerStep, ScheduleError, SchedulePlan, ScheduleStorage,
};
use crate::device::{DeviceTable, PlanError, ProofContext, Shape};

const RECORD_FIELDS: usize = 4;
const CHALLENGES: usize = 2;

pub(in crate::device) fn declare_schedule(shape: &mut Shape) -> Result<ScheduleStorage, PlanError> {
    let affine = LANES.ilog2() as usize;
    // At most 32 row variables plus the low word-pair selector.
    let scalar = 33;
    // The slots and their receipt copies, plus the nonce and both sponge states.
    let fields = 32 + ((2 * (RECORD_FIELDS + CHALLENGES) + 1) * affine).max(7 * scalar);
    ScheduleStorage::declare(shape, 3 * scalar.max(affine) + 1, fields)
}

pub(super) fn run(
    ctx: &ProofContext,
    arena: &WhirArena,
    mut fold: DeviceFold,
    first: &[ArenaLaunch],
    schedule: &Schedule,
    start: &EndState,
    overflow: Option<&mut [F128]>,
) -> Result<(DeviceFold, Run), Failure> {
    let storage = ctx
        .device()
        .plan
        .whir_schedule
        .ok_or_else(|| backend(FoldedWhirError::Geometry))?;
    let records = record_indices(schedule, fold.rounds(), CHALLENGES)?;
    let mut passes = (0..fold.rounds())
        .map(|_| fold.next(arena))
        .collect::<Result<Vec<_>, _>>()?;
    let final_pass = passes
        .pop()
        .ok_or_else(|| backend(FoldedWhirError::Geometry))?;
    let producer = Batches {
        base: ctx.device().arena.addr() as u64,
        first,
        passes: &passes,
        records: &records,
    };
    let finalize = |data: &DeviceTable<F128>, slots: &[u32], stream| {
        let [.., a, b] = slots else {
            return 1; // cudaErrorInvalidValue
        };
        let pointers = [*a, *b].map(|slot| {
            data.device()
                .wrapping_add(slot as usize * size_of::<F128>())
        });
        producer.bind(final_pass, pointers, stream)
    };
    let overflow = if let Some(values) = overflow {
        let (at, held) = fold.kept_overflow(arena)?;
        if held != values.len() {
            return refuse(FoldedWhirError::Geometry);
        }
        Some((at, values))
    } else {
        None
    };
    let result = execute(
        ctx, storage, schedule, start, &producer, &finalize, overflow,
    )?;
    Ok((fold, result))
}

fn record_indices(schedule: &Schedule, rounds: usize, width: usize) -> Result<Vec<usize>, Failure> {
    let (_, digests, nonces) = schedule.slot_counts();
    if digests != 0 || rounds == 0 {
        return refuse(FoldedWhirError::Geometry);
    }
    let mut ops = schedule.ops().iter().enumerate().peekable();
    let mut records = Vec::with_capacity(rounds);
    let mut nonce = 0;
    for _ in 0..rounds {
        let Some((
            index,
            Op::Absorb {
                source: FieldSource::Computed,
                values,
                ..
            },
        )) = ops.next()
        else {
            return refuse(FoldedWhirError::Geometry);
        };
        if values.len as usize != 2 * width {
            return refuse(FoldedWhirError::Geometry);
        }
        records.push(index);
        if let Some((_, Op::Grind { nonce: slot, .. })) = ops.peek() {
            if *slot != nonce {
                return refuse(FoldedWhirError::Geometry);
            }
            nonce += 1;
            let _ = ops.next();
        }
        if !matches!(ops.next(), Some((_, Op::Squeeze { into })) if into.len as usize == width) {
            return refuse(FoldedWhirError::Geometry);
        }
    }
    if ops.next().is_some() || nonce != nonces {
        return refuse(FoldedWhirError::Geometry);
    }
    Ok(records)
}

fn execute(
    ctx: &ProofContext,
    storage: ScheduleStorage,
    schedule: &Schedule,
    start: &EndState,
    producer: &impl Producer,
    finalize: &impl Fn(&DeviceTable<F128>, &[u32], Handle) -> Status,
    overflow: Option<(u64, &mut [F128])>,
) -> Result<Run, Failure> {
    let _guard = lock(&ctx.whir_workspace().affine_schedule);
    let plan = SchedulePlan::with_storage(storage, schedule.clone()).map_err(batch_error)?;
    let prepared = plan.prepare(ctx).map_err(batch_error)?;
    let input = Values::new((0..schedule.slot_counts().0).map(|_| None), Vec::new());
    prepared
        .run_whir(start, &input, producer, finalize, overflow)
        .map_err(batch_error)
}

struct ScalarBatch<'a> {
    base: u64,
    setup: &'a [ArenaLaunch],
    passes: Vec<Vec<ArenaLaunch>>,
    records: Vec<usize>,
}

// The schedule owns both the draw and the destination until the window finishes.
// Only the last reduction writes the record. Intermediate blocks still use scratch.
fn schedule_offset(base: u64, slot: *const c_void) -> Result<u64, ScheduleFailure> {
    (slot.addr() as u64)
        .checked_sub(base)
        .filter(|offset| offset.is_multiple_of(size_of::<F128>() as u64))
        .ok_or(ScheduleFailure::Sink)
}

fn scalar_record(pass: &mut ArenaLaunch, out: u64) -> Result<(), ScheduleFailure> {
    match pass {
        ArenaLaunch::Scalar {
            pass:
                ScalarPass::Coefficients { partials }
                | ScalarPass::Fold {
                    partials: Some(partials),
                    ..
                },
            blocks: 1,
            ..
        } => *partials = out,
        ArenaLaunch::ScalarReduce { record, .. } => *record = out,
        _ => return Err(ScheduleFailure::Sink),
    }
    Ok(())
}

fn scalar_bind(mut pass: ArenaLaunch, draw: u64) -> Result<ArenaLaunch, ScheduleFailure> {
    let ArenaLaunch::Scalar {
        pass: ScalarPass::Fold { challenge, .. },
        ..
    } = &mut pass
    else {
        return Err(ScheduleFailure::Sink);
    };
    *challenge = draw;
    Ok(pass)
}

impl Producer for ScalarBatch<'_> {
    fn enqueue(&self, step: ProducerStep<'_>) -> Result<(Status, u8), ScheduleFailure> {
        let round = self
            .records
            .binary_search(&step.index())
            .map_err(|_| ScheduleFailure::Sink)?;
        let (out, stream) = step.destination();
        let (last, before) = self.passes[round]
            .split_last()
            .ok_or(ScheduleFailure::Sink)?;
        let mut last = *last;
        scalar_record(&mut last, schedule_offset(self.base, out)?)?;
        let mut passes = before.iter().copied().chain([last]);
        let first = passes.next().ok_or(ScheduleFailure::Sink)?;
        let status = if let Some(previous) = round.checked_sub(1) {
            let draw = step
                .challenge(previous)
                .ok_or(ScheduleFailure::UnsetValue)?;
            let first = scalar_bind(first, schedule_offset(self.base, step.scalar(draw)?.0)?)?;
            launch(self.base, &first, stream)
        } else {
            prefix(self.base, self.setup, &first, stream)
        };
        if status != SUCCESS {
            return Ok((status, 0));
        }
        for reduce in passes {
            let status = launch(self.base, &reduce, stream);
            if status != SUCCESS {
                return Ok((status, 0));
            }
        }
        Ok((SUCCESS, 0))
    }
}

pub(super) fn run_scalar(
    ctx: &ProofContext,
    arena: &WhirArena,
    mut fold: ScalarFold,
    setup: &[ArenaLaunch],
    schedule: &Schedule,
    start: &EndState,
) -> Result<(ScalarFold, Run), Failure> {
    let storage = ctx
        .device()
        .plan
        .whir_schedule
        .ok_or_else(|| backend(FoldedWhirError::Geometry))?;
    let records = record_indices(schedule, fold.rounds(), 1)?;
    let mut passes = vec![fold.passes(arena, false)?];
    for _ in 1..fold.rounds() {
        passes.push(fold.next(arena)?);
    }
    // The final closing draw affects only the transcript. No later level consumes a fold.
    let last = (!fold.closing_window())
        .then(|| fold.next(arena))
        .transpose()?;
    let producer = ScalarBatch {
        base: ctx.device().arena.addr() as u64,
        setup,
        passes,
        records,
    };
    let finalize = |data: &DeviceTable<F128>, slots: &[u32], stream| {
        let Some(last) = &last else { return SUCCESS };
        let (Some(&slot), [pass]) = (slots.last(), last.as_slice()) else {
            return 1;
        };
        let source = data
            .device()
            .wrapping_add(slot as usize * size_of::<F128>());
        let Ok(pass) =
            schedule_offset(producer.base, source).and_then(|draw| scalar_bind(*pass, draw))
        else {
            return 1;
        };
        launch(producer.base, &pass, stream)
    };
    let receipt = execute(ctx, storage, schedule, start, &producer, &finalize, None)?;
    Ok((fold, receipt))
}

fn batch_error(error: ScheduleError) -> Failure {
    backend(FoldedWhirError::Schedule(error.to_string()))
}

struct Batches<'a> {
    base: u64,
    first: &'a [ArenaLaunch],
    passes: &'a [ArenaLaunch],
    records: &'a [usize],
}

impl Batches<'_> {
    fn bind(
        &self,
        pass: ArenaLaunch,
        challenges: [*const c_void; CHALLENGES],
        stream: Handle,
    ) -> Status {
        let [a, b] = challenges;
        if a.is_null() || a.wrapping_byte_add(size_of::<F128>()) != b {
            return 1;
        }
        #[cfg(feature = "cuda")]
        return super::kernels::enqueue_bind(self.base, &pass, stream, a.addr() as u64);
        #[cfg(not(feature = "cuda"))]
        launch(self.base, &pass, stream)
    }
}

impl Producer for Batches<'_> {
    fn enqueue(&self, step: ProducerStep<'_>) -> Result<(Status, u8), ScheduleFailure> {
        let round = self
            .records
            .binary_search(&step.index())
            .map_err(|_| ScheduleFailure::Sink)?;
        let (out, stream) = step.destination();
        let status = if let Some(previous) = round.checked_sub(1) {
            let challenge = |index| {
                let scalar = step.challenge(index).ok_or(ScheduleFailure::UnsetValue)?;
                Ok(step.scalar(scalar)?.0)
            };
            self.bind(
                record_pass(self.passes[previous], out)?,
                [challenge(2 * previous)?, challenge(2 * previous + 1)?],
                stream,
            )
        } else {
            let (&coefficients, setup) = self.first.split_last().ok_or(ScheduleFailure::Sink)?;
            let coefficients = record_pass(coefficients, out)?;
            prefix(self.base, setup, &coefficients, stream)
        };
        Ok((status, 0))
    }
}

#[cfg(feature = "cuda")]
fn prefix(base: u64, setup: &[ArenaLaunch], coefficients: &ArenaLaunch, stream: Handle) -> Status {
    super::kernels::enqueue_prefix(base, setup, coefficients, stream)
}

#[cfg(not(feature = "cuda"))]
fn prefix(_: u64, _: &[ArenaLaunch], _: &ArenaLaunch, _: Handle) -> Status {
    ERROR_NO_DEVICE
}

fn record_pass(mut pass: ArenaLaunch, out: Handle) -> Result<ArenaLaunch, ScheduleFailure> {
    let ArenaLaunch::Affine {
        record: Some(record),
        ..
    } = &mut pass
    else {
        return Err(ScheduleFailure::Sink);
    };
    // The schedule compiler checks the four output slots in its own data table.
    // Writing there directly avoids a D2D copy from unwritten workspace during capture.
    let address = NonZeroU64::new(out.addr() as u64).ok_or(ScheduleFailure::Sink)?;
    record.target = AffineRecordTarget::Schedule(address);
    Ok(pass)
}

#[cfg(feature = "cuda")]
fn launch(base: u64, launch: &ArenaLaunch, stream: Handle) -> Status {
    super::kernels::enqueue(base, launch, stream)
}

#[cfg(not(feature = "cuda"))]
fn launch(_: u64, _: &ArenaLaunch, _: Handle) -> Status {
    ERROR_NO_DEVICE
}
