//! Device execution of a host-emitted transcript schedule. Before using a receipt
//! to emit a proof, the caller must replay it and check each relation output.

pub mod bigint;
pub mod bytecode;
mod compile;
pub mod hosted_records;
pub mod outer;
pub mod ram;
pub(crate) mod record_check;
pub mod reduce_family;
pub mod reduce_natives;
pub mod registers;
pub mod router_cycles;
pub mod router_slots;
mod submit;

use std::mem::size_of;
use std::sync::OnceLock;

use binary_jolt_transcript::schedule::{
    EndState, Error as ScheduleBuildError, Failure, FieldSource, Op, RoundMessage, Run, Schedule,
    ValueRange, Values,
};
use binary_jolt_transcript::LANE_RATE_BYTES;
use jolt_field::F128;
use rayon::{ThreadPool, ThreadPoolBuilder};
use thiserror::Error;

pub(crate) use self::compile::Command;
use self::compile::{one_slot, slot_bits, Span, Tag, END_WORDS, FIELDS, NO_SLOT, START};
#[cfg(any(test, feature = "test-utils"))]
pub use self::submit::receipts;
pub(crate) use self::submit::DenseTail;
pub use self::submit::{Producer, ProducerStep};
#[cfg(feature = "cuda")]
pub(crate) use crate::device::ffi::{cuda_memcpy_async, MEMCPY_DEVICE_TO_DEVICE, SUCCESS};
use crate::device::table::DeviceCopy;
use crate::device::{DeviceTable, GpuError, PlanError, ProofContext, TableId};
use crate::CapabilityMiss;

const ZERO: F128 = F128::from_raw(0);

pub(crate) fn preparation_pool() -> Result<&'static ThreadPool, ScheduleError> {
    static POOL: OnceLock<Option<ThreadPool>> = OnceLock::new();
    POOL.get_or_init(|| {
        ThreadPoolBuilder::new()
            .num_threads(2)
            .thread_name(|i| format!("schedule-prep-{i}"))
            .build()
            .ok()
    })
    .as_ref()
    .ok_or(ScheduleError::Unsupported {
        op_index: 0,
        op: "schedule preparation pool unavailable",
    })
}

pub(crate) fn coalesce_outputs(schedule: Schedule) -> Result<Schedule, ScheduleError> {
    let mut ops = Vec::with_capacity(schedule.ops().len());
    for &op in schedule.ops() {
        match (ops.last_mut(), op) {
            (
                Some(Op::Absorb {
                    channel,
                    values,
                    source: FieldSource::Computed,
                }),
                Op::Absorb {
                    channel: next,
                    values: more,
                    source: FieldSource::Computed,
                },
            ) if *channel == next && values.start + values.len == more.start => {
                values.len += more.len;
            }
            _ => ops.push(op),
        }
    }

    let (fields, digests, nonces) = schedule.slot_counts();
    let mut builder = Schedule::builder(fields, digests, nonces);
    let error = |error: ScheduleBuildError| ScheduleError::at(error.op_index, error.kind);
    for op in ops {
        builder.push(op).map_err(error)?;
    }
    builder.build(schedule.batch_claim()).map_err(error)
}

#[derive(Debug, Error)]
pub enum ScheduleError {
    #[error("schedule op {op_index}: {kind:?}")]
    Op { op_index: usize, kind: Failure },
    #[error("schedule op {op_index}: device does not support {op}")]
    Unsupported { op_index: usize, op: &'static str },
    #[error(transparent)]
    Plan(#[from] PlanError),
    #[error(transparent)]
    Gpu(#[from] GpuError),
    #[error(transparent)]
    Capability(#[from] CapabilityMiss),
    #[error("the shape already declared spartan.outer")]
    OuterDeclared,
    #[error("the producer was planned for another schedule")]
    ForeignSchedule,
    #[error("the shape already declared {0}")]
    Declared(&'static str),
}

impl ScheduleError {
    pub(crate) fn at(op_index: usize, kind: Failure) -> Self {
        Self::Op { op_index, kind }
    }
}

/// Scratch for a dense product round producer. Rounds visit the two input tables
/// in schedule order. The four destinations are left/right ping-pong pairs.
#[derive(Clone, Copy)]
pub struct Dense<'a> {
    pub left: &'a DeviceTable<F128>,
    pub right: &'a DeviceTable<F128>,
    pub halves: [TableId<F128>; 4],
}

#[derive(Clone, Copy, Debug)]
pub enum TailMode {
    Persistent,
    Graph,
    PerRound,
    /// Selects the persistent or graph route from the schedule and dense batch size.
    Auto,
}

/// Lowered commands and their planned arena regions.
#[derive(Debug)]
pub struct SchedulePlan {
    /// The lowered schedule, which producers check their plans against.
    schedule: Schedule,
    commands: Vec<Command>,
    command_id: TableId<Command>,
    data_id: TableId<F128>,
    data_len: usize,
    digests_at: u32,
    round_at: u32,
    challenges: Vec<u32>,
    spans: Vec<Span>,
    required: Vec<(usize, ValueRange)>,
    rounds: Vec<usize>,
    digests: u32,
    last_grind: Option<usize>,
    last_computed: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ScheduleStorage {
    commands: TableId<Command>,
    fields: TableId<F128>,
}

impl ScheduleStorage {
    pub(super) fn contains(self, index: usize) -> bool {
        self.commands.index == index || self.fields.index == index
    }
}

/// One upload of the immutable commands, reusable across runs in this context.
pub struct PreparedSchedule<'a> {
    plan: &'a SchedulePlan,
    commands: DeviceTable<Command>,
}

impl SchedulePlan {
    pub(crate) fn value_count(&self) -> u32 {
        self.schedule.slot_counts().0
    }

    fn is_whir(&self, ctx: &ProofContext) -> bool {
        ctx.device().plan.whir_schedule
            == Some(ScheduleStorage {
                commands: self.command_id,
                fields: self.data_id,
            })
    }

    fn upload<T: DeviceCopy>(
        &self,
        ctx: &ProofContext,
        id: TableId<T>,
        values: &[T],
    ) -> Result<DeviceTable<T>, GpuError> {
        if self.is_whir(ctx) {
            ctx.whir_table(id, values)
        } else {
            DeviceTable::from_host(ctx, id, values)
        }
    }

    pub fn prepare(&self, ctx: &ProofContext) -> Result<PreparedSchedule<'_>, ScheduleError> {
        let commands = self.upload(ctx, self.command_id, &self.commands)?;
        Ok(PreparedSchedule {
            plan: self,
            commands,
        })
    }

    fn input(&self, start: &EndState, values: &Values) -> Result<Vec<F128>, ScheduleError> {
        let fields = self.digests_at - FIELDS;
        let shape_error = ScheduleError::at(0, Failure::TableShape);
        if values.digest_count() != self.digests as usize
            || values
                .read(ValueRange {
                    start: fields,
                    len: 0,
                })
                .is_err()
            || !matches!(values.read(one_slot(fields)), Err(Failure::ValueRange(_)))
        {
            return Err(shape_error);
        }
        let mut data = vec![ZERO; self.data_len];
        // Each word holds two disjoint skip ranges until Finish overwrites it.
        let omitted = values.derived_ranges();
        if omitted.len() > 2 * END_WORDS {
            return Err(shape_error);
        }
        let encode = |range: &ValueRange| {
            let begin = FIELDS + range.start;
            u64::from(begin) | (u64::from(begin + range.len) << 32)
        };
        for (slot, pair) in data[self.data_len - END_WORDS..]
            .iter_mut()
            .zip(omitted.chunks(2))
        {
            *slot = slot_bits(encode(&pair[0]), pair.get(1).map_or(0, encode));
        }
        data[START..START + END_WORDS].copy_from_slice(&encode_end_state(start)?);
        for (index, cmd) in self.commands.iter().enumerate() {
            if cmd.tag != Tag::Digest as u32 {
                continue;
            }
            let digest = values
                .read_digest((cmd.a - self.digests_at) / 2)
                .map_err(|kind| ScheduleError::at(index, kind))?;
            let start = cmd.a as usize;
            let dest = &mut data[start..start + 2];
            for (slot, bytes) in dest.iter_mut().zip(digest.as_chunks::<16>().0) {
                *slot = F128::from_raw(u128::from_le_bytes(*bytes));
            }
        }
        for &(index, range) in &self.required {
            let source = values
                .read(range)
                .map_err(|kind| ScheduleError::at(index, kind))?;
            let start = (FIELDS + range.start) as usize;
            data[start..start + source.len()].copy_from_slice(source);
        }
        Ok(data)
    }

    fn receipt(&self, data: &[F128]) -> Result<Run, ScheduleError> {
        let (fault, kind) = limbs(data[0]);
        if fault != 0 {
            let failure = match kind {
                1 => Failure::Nonce,
                // A round producer found that the round's endpoints miss the
                // running claim (see `ProducerStep::status`).
                2 => Failure::RoundSum,
                3 => Failure::RoundWidth,
                _ => Failure::Sink,
            };
            return Err(ScheduleError::at((fault - 1) as usize, failure));
        }
        let mut run = Run::default();
        for cmd in self
            .spans
            .iter()
            .flat_map(|span| &self.commands[span.ops.start as usize..span.ops.end as usize])
        {
            let out = cmd.out as usize;
            let len = cmd.b as usize;
            match cmd.tag {
                tag if tag == Tag::Round as u32 => {
                    let start = cmd.a as usize;
                    run.records.rounds.push(RoundMessage {
                        compressed: data[start..start + len].to_vec(),
                        omitted: data[start + len],
                    });
                }
                tag if tag == Tag::Digest as u32 => {
                    let start = cmd.a as usize;
                    let mut digest = [0; 32];
                    for (dest, field) in digest
                        .as_chunks_mut::<16>()
                        .0
                        .iter_mut()
                        .zip(&data[start..start + 2])
                    {
                        *dest = field.to_raw().to_le_bytes();
                    }
                    run.records.digests.push(digest);
                }
                tag if tag == Tag::Grind as u32 => {
                    let (nonce, present) = limbs(data[out]);
                    run.records.nonces.push((present != 0).then_some(nonce));
                }
                tag if tag == Tag::Indices as u32 || tag == Tag::Squeeze as u32 => {
                    run.records
                        .squeezed
                        .extend_from_slice(&data[out..out + len]);
                }
                tag if tag == Tag::Absorb as u32 && cmd.out != NO_SLOT => {
                    run.records
                        .computed
                        .extend_from_slice(&data[out..out + len]);
                }
                _ => {}
            }
        }
        let end_slice: &[F128; END_WORDS] = data[self.data_len - END_WORDS..]
            .try_into()
            .map_err(|_| ScheduleError::at(0, Failure::TableShape))?;
        run.end_state = decode_end_state(end_slice);
        Ok(run)
    }
}

pub(crate) fn encode_end_state(start: &EndState) -> Result<[F128; END_WORDS], ScheduleError> {
    let cursors = seed_cursors(start.absorb_pos, start.squeeze_pos)?;
    let mut seed = start.lanes.into_iter().chain([cursors]);
    let mut encoded = [ZERO; END_WORDS];
    for slot in &mut encoded {
        *slot = slot_bits(
            seed.next().unwrap_or_default(),
            seed.next().unwrap_or_default(),
        );
    }
    Ok(encoded)
}

pub(crate) fn decode_end_state(fields: &[F128; END_WORDS]) -> EndState {
    let mut state = EndState::default();
    let words = fields.iter().flat_map(|&slot| {
        let (lo, hi) = limbs(slot);
        [lo, hi]
    });
    for (dest, word) in state.lanes.iter_mut().zip(words) {
        *dest = word;
    }
    let (_, cursors) = limbs(fields[END_WORDS - 1]);
    state.absorb_pos = cursors as u32 as usize;
    state.squeeze_pos = (cursors >> 32) as usize;
    state
}

fn limbs(value: F128) -> (u64, u64) {
    let bits = value.to_raw();
    (bits as u64, (bits >> 64) as u64)
}

fn seed_cursors(absorb: usize, squeeze: usize) -> Result<u64, ScheduleError> {
    if [absorb, squeeze]
        .into_iter()
        .any(|pos| pos > LANE_RATE_BYTES || !pos.is_multiple_of(size_of::<u64>()))
        || (absorb != 0 && squeeze != LANE_RATE_BYTES)
    {
        return Err(ScheduleError::at(0, Failure::SnapshotAlignment));
    }
    Ok(absorb as u64 | (squeeze as u64) << 32)
}
