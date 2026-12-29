//! Batch planner, schedule lowerer, equality window layout, and receipt codec.

use std::iter::once;
use std::mem::size_of;
use std::ops::{Range, RangeInclusive};

use binary_jolt_transcript::schedule::{
    EndState, Failure, FieldSource, Op, RoundEncoding, RoundForm, RoundMessage, Run, Schedule,
    ValueRange, Values,
};
use binary_jolt_transcript::LANE_RATE_BYTES;
use jolt_field::{Zero, F128};
use jolt_transcript::MAX_POW_BITS;

use super::decl::{BatchDecl, MAX_DEGREE, WIRE_SLOTS};
use super::error::EngineError;
use super::ffi::{BatchState, EngineCommand, MemberState, TailMember, ABSENT, MAX_TAIL_ROUNDS};
#[cfg(feature = "cuda")]
use super::ffi::{RawF128, MEMBER_CLAIM_KNOWN};
use crate::device::{Shape, TableId};

const END_WORDS: usize = 13;
const START_SLOT: usize = 1;
const HEADER_FIELDS: u32 = (START_SLOT + END_WORDS) as u32;
/// Maximum PoW grind difficulty executed inline inside a 256-thread CTA (`common.cuh::inline_cta_grind`).
/// Higher difficulties dispatch the grid-cooperative `bje_schedule_grind` kernel.
const INLINE_GRIND_MAX_BITS: u32 = 10;

pub const TAIL_PAIRS: u64 = 2048;
pub const BLOCK_THREADS: u64 = 256;
pub const MAX_BLOCKS: u32 = 4096;
/// Fields reserved in the shared partials scratch (`3 * MAX_BLOCKS` covers 3-accumulator rounds).
pub const ENGINE_PARTIALS_FIELDS: usize = 3 * MAX_BLOCKS as usize;

/// Arena table IDs shared by every batch execution on the engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreStorage {
    pub(crate) commands: TableId<EngineCommand>,
    pub(crate) data: TableId<F128>,
    pub(crate) state: TableId<BatchState>,
    pub(crate) members: TableId<MemberState>,
    pub(crate) tail_members: TableId<TailMember>,
    pub(crate) partials: TableId<F128>,
}

impl CoreStorage {
    /// Declares the core engine regions in `shape`, sized dynamically to `lowered`.
    pub fn declare(
        shape: &mut Shape,
        lowered: &LoweredSchedule,
        live: RangeInclusive<u32>,
    ) -> Result<Self, EngineError> {
        Ok(Self {
            commands: shape.table(lowered.commands.len(), live.clone())?,
            data: shape.table(lowered.data_len, live.clone())?,
            state: shape.table(1, live.clone())?,
            members: shape.table(lowered.member_count, live.clone())?,
            tail_members: shape.table(lowered.member_count, live.clone())?,
            partials: shape.table(ENGINE_PARTIALS_FIELDS, live)?,
        })
    }

    /// Arena table indices for `[commands, data, state, members, tail_members, partials]`.
    pub fn table_indices(&self) -> [usize; 6] {
        [
            self.commands.index,
            self.data.index,
            self.state.index,
            self.members.index,
            self.tail_members.index,
            self.partials.index,
        ]
    }
}

#[repr(u32)]
enum OpTag {
    Label = 0,
    Absorb = 1,
    Round = 2,
    Digest = 3,
    Grind = 4,
    Squeeze = 5,
    Indices = 6,
    Restart = 7,
    Finish = 8,
}

/// Split equality window `(lo_offset, lo_bits, hi_offset, hi_bits)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EqWindow {
    pub lo_offset: u64,
    pub lo_bits: u32,
    pub hi_offset: u64,
    pub hi_bits: u32,
}

/// Computes split suffix-equality windows matching `cuda/engine/eq.cu` (`mode == 1`).
pub fn suffix_windows(bits: usize) -> Vec<EqWindow> {
    let mut offset = 0u64;
    (0..bits)
        .map(|r| {
            let rem = bits - r - 1;
            let lo_bits = (rem / 2) as u32;
            let hi_bits = (rem - rem / 2) as u32;
            let lo_len = 1u64 << lo_bits;
            let hi_len = 1u64 << hi_bits;
            let win = EqWindow {
                lo_offset: offset,
                lo_bits,
                hi_offset: offset + lo_len,
                hi_bits,
            };
            offset += lo_len + hi_len;
            win
        })
        .collect()
}

/// Total fields occupied by [`suffix_windows`] for `bits` rounds.
pub fn suffix_fields(bits: usize) -> usize {
    suffix_windows(bits)
        .last()
        .map_or(0, |w| (w.hi_offset + (1u64 << w.hi_bits)) as usize)
}

/// Split point-table sizes `(lo_bits, hi_bits, total_fields)` for `bits` coordinates.
pub fn split_point_layout(bits: usize, odd_in_lo: bool) -> (u32, u32, usize) {
    let (lo, hi) = if odd_in_lo {
        let hi = bits / 2;
        (bits - hi, hi)
    } else {
        let lo = bits / 2;
        (lo, bits - lo)
    };
    let total = (1usize << lo) + (1usize << hi);
    (lo as u32, hi as u32, total)
}

/// Grid size capped at [`MAX_BLOCKS`] for `work` items of [`BLOCK_THREADS`] threads.
pub fn grid_blocks(work: u64) -> u32 {
    work.div_ceil(BLOCK_THREADS).clamp(1, u64::from(MAX_BLOCKS)) as u32
}

/// Positive PoW grind inside a schedule op span.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PositiveGrind {
    pub op_index: u32,
    pub bits: u32,
}

/// Schedule segment anchored to one batch round.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundOpPlan {
    pub batch_round: usize,
    /// Native joint degree (`1..=MAX_DEGREE`), selecting the wire's omitted slot.
    pub native_degree: u8,
    /// Scheduled compressed wire width (`>= native_degree`), stored in `cmd.b`.
    pub scheduled_width: u32,
    /// Ops `[op_begin, op_end)` starting at `Op::AbsorbRound` executed after this round's
    /// polynomial is ready, stopping before any positive grind, mid-batch exit, next round,
    /// or postfix boundary.
    pub op_begin: u32,
    pub op_end: u32,
    /// Cooperative grinds between `op_end` and the round's stop boundary, each paired
    /// with the trailing ops `[grind_op + 1, next_stop)` that follow it.
    pub grinds: Vec<(PositiveGrind, Range<u32>)>,
    /// Data slot of the challenge drawn by this round (`None` only if no challenge follows).
    pub challenge_slot: Option<u32>,
}

/// Mid-batch exit segment between a completed prefix round and the following round.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExitOpPlan {
    /// Completed batch round immediately preceding this exit.
    pub after_round: usize,
    /// First index into the schedule's computed output sequence emitted at this exit.
    pub first_output: usize,
    /// Number of computed fields absorbed at this exit (e.g. native claim plus shares).
    pub output_count: usize,
    /// Ops `[op_begin, op_end)` absorbing the exit fields and executing any `RestartClaim`,
    /// stopping before any cooperative grind or the next round.
    pub op_begin: u32,
    pub op_end: u32,
    /// Cooperative grinds inside this exit span.
    pub grinds: Vec<(PositiveGrind, Range<u32>)>,
    /// Value slot named by `Op::RestartClaim { from }`, if this exit restarts the claim.
    pub restart_from: Option<u32>,
}

struct RawExit {
    after_round: usize,
    first_output: usize,
    output_count: usize,
    op_begin: u32,
    restart_from: Option<u32>,
}

/// Lowered transcript schedule and batch round map.
#[derive(Clone, Debug)]
pub struct LoweredSchedule {
    pub(crate) commands: Vec<EngineCommand>,
    pub(crate) data_len: usize,
    pub(crate) member_count: usize,
    digests_at: u32,
    digests: u32,
    required: Vec<(usize, ValueRange)>,
    pub(crate) prefix_end: u32,
    pub(crate) prefix_grinds: Vec<(PositiveGrind, Range<u32>)>,
    pub(crate) rounds: Vec<RoundOpPlan>,
    pub(crate) exits: Vec<ExitOpPlan>,
    output_slots: Vec<u32>,
    post_first_output: usize,
    pub(crate) post_begin: u32,
    pub(crate) post_grinds: Vec<(PositiveGrind, Range<u32>)>,
    coeff_slots: Vec<u32>,
    draw_slots: Vec<Range<u32>>,
    claim_inputs: ValueRange,
}

impl LoweredSchedule {
    /// Lowers `schedule` and validates it against `decl`.
    pub fn lower(schedule: &Schedule, decl: &BatchDecl) -> Result<Self, EngineError> {
        decl.validate()?;
        let total_rounds = decl.total_rounds();
        let claim = schedule
            .batch_claim()
            .ok_or_else(|| EngineError::op(0, Failure::ClaimShape))?;
        if claim.inputs.len as usize != decl.members.len()
            || claim.coefficients.len != claim.inputs.len
        {
            return Err(EngineError::op(0, Failure::ClaimShape));
        }

        for (op_index, &op) in schedule.ops().iter().enumerate() {
            if let Some(name) = unsupported_op(op) {
                return Err(EngineError::UnsupportedOp { op_index, op: name });
            }
        }

        let (fields, digests, _) = schedule.slot_counts();
        let mut next_slot = HEADER_FIELDS;
        let take_slots = |cursor: &mut u32, count: u32, idx: usize| -> Result<u32, EngineError> {
            let start = *cursor;
            *cursor = start
                .checked_add(count)
                .ok_or_else(|| EngineError::op(idx, Failure::TableShape))?;
            Ok(start)
        };
        let _ = take_slots(&mut next_slot, fields, 0)?;
        let digest_words = digests
            .checked_mul(2)
            .ok_or_else(|| EngineError::op(0, Failure::TableShape))?;
        let digests_at = take_slots(&mut next_slot, digest_words, 0)?;

        let mut commands = Vec::with_capacity(schedule.ops().len() + 1);
        let mut required = Vec::new();
        let mut written = Vec::new();
        let mut coeff_slots = vec![None; decl.members.len()];
        let mut draw_slots = Vec::new();
        let mut round_positions: Vec<(u32, u8, u32)> = Vec::with_capacity(total_rounds);
        let mut round_challenges: Vec<Option<u32>> = Vec::with_capacity(total_rounds);
        let mut pending_round: Option<usize> = None;
        let mut output_slots = Vec::new();
        let mut raw_exits: Vec<RawExit> = Vec::new();
        let mut restarted_after: Option<usize> = None;
        let mut post_first_computed_op = None;
        let mut post_first_output = None;
        let mut positive_grinds: Vec<PositiveGrind> = Vec::new();

        for (index, op) in schedule.ops().iter().copied().enumerate() {
            let mut cmd = EngineCommand::default();
            let tag = match op {
                Op::Label(label) => {
                    for (word, bytes) in cmd.words.iter_mut().zip(label.as_chunks::<8>().0) {
                        *word = u64::from_le_bytes(*bytes);
                    }
                    OpTag::Label
                }
                Op::Absorb { values, source, .. } => {
                    cmd.a = HEADER_FIELDS + values.start;
                    cmd.b = values.len;
                    cmd.out = ABSENT;
                    if source == FieldSource::Computed && values.len != 0 {
                        if round_positions.is_empty() {
                            return Err(EngineError::op(index, Failure::TableShape));
                        }
                        if pending_round.is_some() {
                            return Err(EngineError::op(index, Failure::RoundChallenge));
                        }
                        let out = take_slots(&mut next_slot, values.len, index)?;
                        cmd.out = out;
                        let first_out = output_slots.len();
                        output_slots.extend(out..out + values.len);
                        mark_range(&mut written, values.start..values.start + values.len);
                        if round_positions.len() < total_rounds {
                            let after_round = round_positions.len() - 1;
                            if restarted_after == Some(after_round) {
                                return Err(EngineError::op(index, Failure::TableShape));
                            }
                            if let Some(exit) = raw_exits
                                .last_mut()
                                .filter(|e| e.after_round == after_round)
                            {
                                exit.output_count += values.len as usize;
                            } else {
                                raw_exits.push(RawExit {
                                    after_round,
                                    first_output: first_out,
                                    output_count: values.len as usize,
                                    op_begin: index as u32,
                                    restart_from: None,
                                });
                            }
                        } else if post_first_computed_op.is_none() {
                            post_first_computed_op = Some(index as u32);
                            post_first_output = Some(first_out);
                        }
                    } else {
                        require_range(&written, &mut required, index, values);
                    }
                    OpTag::Absorb
                }
                Op::AbsorbRound {
                    round,
                    form: RoundForm::Plain { degree },
                    encoding: RoundEncoding::Private,
                } => {
                    let expected_round = round_positions.len();
                    if round as usize != expected_round || expected_round >= total_rounds {
                        return Err(EngineError::op(index, Failure::ClaimShape));
                    }
                    if pending_round.is_some() {
                        return Err(EngineError::op(index, Failure::RoundChallenge));
                    }
                    if expected_round == 0 && coeff_slots.iter().any(Option::is_none) {
                        return Err(EngineError::op(index, Failure::ClaimShape));
                    }
                    let native_deg = decl.joint_degree(expected_round);
                    if native_deg == 0
                        || usize::from(native_deg) > MAX_DEGREE
                        || usize::from(native_deg) >= WIRE_SLOTS
                    {
                        return Err(EngineError::op(index, Failure::RoundWidth));
                    }
                    let width = u32::try_from(degree)
                        .map_err(|_| EngineError::op(index, Failure::RoundWidth))?;
                    if width < u32::from(native_deg) {
                        return Err(EngineError::op(index, Failure::RoundWidth));
                    }
                    let rec_len = width
                        .checked_add(1)
                        .ok_or_else(|| EngineError::op(index, Failure::TableShape))?;
                    cmd.a = take_slots(&mut next_slot, rec_len, index)?;
                    cmd.b = width;
                    pending_round = Some(expected_round);
                    round_positions.push((index as u32, native_deg, width));
                    round_challenges.push(None);
                    OpTag::Round
                }
                Op::AbsorbDigest { digest } => {
                    cmd.a = digests_at + 2 * digest;
                    OpTag::Digest
                }
                Op::Grind { bits, .. } => {
                    cmd.a = bits;
                    cmd.out = take_slots(&mut next_slot, 1, index)?;
                    cmd.limit = if bits == 0 {
                        0
                    } else {
                        let limit = grind_limit(bits)
                            .ok_or_else(|| EngineError::op(index, Failure::Nonce))?;
                        if bits > INLINE_GRIND_MAX_BITS {
                            positive_grinds.push(PositiveGrind {
                                op_index: index as u32,
                                bits,
                            });
                        }
                        limit
                    };
                    OpTag::Grind
                }
                Op::Squeeze { into } => {
                    cmd.a = HEADER_FIELDS + into.start;
                    cmd.b = into.len;
                    cmd.out = take_slots(&mut next_slot, into.len, index)?;
                    if into.len != 0 {
                        draw_slots.push(cmd.out..cmd.out + into.len);
                        // Coefficient sources freeze at round 0; later draws reusing a value slot
                        // write to their own receipt slot without overwriting `coeff_slots`.
                        if round_positions.is_empty() {
                            if ranges_overlap(into, claim.inputs) {
                                return Err(EngineError::op(index, Failure::ClaimShape));
                            }
                            for local in 0..into.len {
                                let val_slot = into.start + local;
                                if let Some(member_idx) = val_slot
                                    .checked_sub(claim.coefficients.start)
                                    .filter(|&k| (k as usize) < coeff_slots.len())
                                {
                                    if coeff_slots[member_idx as usize]
                                        .replace(cmd.out + local)
                                        .is_some()
                                    {
                                        return Err(EngineError::op(index, Failure::ClaimShape));
                                    }
                                }
                            }
                        }
                        if let Some(r_idx) = pending_round.take() {
                            cmd.limit = 1;
                            round_challenges[r_idx] = Some(cmd.out);
                        }
                        mark_range(&mut written, into.start..into.start + into.len);
                    }
                    OpTag::Squeeze
                }
                Op::SqueezeIndices { count, bits, into } => {
                    let range = ValueRange {
                        start: into,
                        len: count,
                    };
                    if round_positions.is_empty()
                        && (ranges_overlap(range, claim.inputs)
                            || ranges_overlap(range, claim.coefficients))
                    {
                        return Err(EngineError::op(index, Failure::ClaimShape));
                    }
                    cmd.a = HEADER_FIELDS + into;
                    cmd.b = count;
                    cmd.limit = u64::from(bits);
                    cmd.out = take_slots(&mut next_slot, count, index)?;
                    mark_range(&mut written, into..into + count);
                    OpTag::Indices
                }
                Op::RestartClaim { from } => {
                    if round_positions.is_empty()
                        || pending_round.is_some()
                        || round_positions.len() >= total_rounds
                    {
                        return Err(EngineError::op(index, Failure::ClaimRestart));
                    }
                    let after_round = round_positions.len() - 1;
                    if restarted_after == Some(after_round) {
                        return Err(EngineError::op(index, Failure::ClaimRestart));
                    }
                    restarted_after = Some(after_round);
                    require_range(
                        &written,
                        &mut required,
                        index,
                        ValueRange {
                            start: from,
                            len: 1,
                        },
                    );
                    cmd.a = HEADER_FIELDS + from;
                    cmd.b = round_positions.len() as u32;
                    if let Some(exit) = raw_exits
                        .last_mut()
                        .filter(|e| e.after_round == after_round)
                    {
                        exit.restart_from = Some(from);
                    }
                    OpTag::Restart
                }
                _ => {
                    return Err(EngineError::UnsupportedOp {
                        op_index: index,
                        op: unsupported_op(op).unwrap_or("unknown"),
                    });
                }
            };
            cmd.tag = tag as u32;
            commands.push(cmd);
        }

        if round_positions.len() != total_rounds {
            return Err(EngineError::op(schedule.ops().len(), Failure::TableShape));
        }
        if output_slots.len() != decl.total_outputs() {
            return Err(EngineError::op(schedule.ops().len(), Failure::TableShape));
        }
        let coeff_slots = coeff_slots
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| EngineError::op(0, Failure::ClaimShape))?;

        let end_at = take_slots(&mut next_slot, END_WORDS as u32, commands.len())?;
        for cmd in &mut commands {
            if cmd.tag == OpTag::Absorb as u32 {
                cmd.limit = u64::from(end_at);
            }
        }
        commands.push(EngineCommand {
            tag: OpTag::Finish as u32,
            out: end_at,
            ..EngineCommand::default()
        });

        let post_begin = post_first_computed_op.unwrap_or(schedule.ops().len() as u32);
        let post_first_output = post_first_output.unwrap_or(output_slots.len());
        let prefix_limit = round_positions
            .first()
            .map_or(post_begin, |&(pos, _, _)| pos);
        let (prefix_end, prefix_grinds) = split_grinds(0..prefix_limit, &positive_grinds);

        let mut rounds = Vec::with_capacity(total_rounds);
        for r in 0..total_rounds {
            let (round_op, native_degree, scheduled_width) = round_positions[r];
            let next_boundary = if r + 1 < total_rounds {
                round_positions[r + 1].0
            } else {
                post_begin
            };
            let round_stop = raw_exits
                .iter()
                .find(|e| e.after_round == r)
                .map_or(next_boundary, |e| e.op_begin);
            let (op_end, grinds) = split_grinds(round_op..round_stop, &positive_grinds);
            rounds.push(RoundOpPlan {
                batch_round: r,
                native_degree,
                scheduled_width,
                op_begin: round_op,
                op_end,
                grinds,
                challenge_slot: round_challenges[r],
            });
        }

        let mut exits = Vec::with_capacity(raw_exits.len());
        for raw in raw_exits {
            let next_round_op = round_positions[raw.after_round + 1].0;
            let (op_end, grinds) = split_grinds(raw.op_begin..next_round_op, &positive_grinds);
            exits.push(ExitOpPlan {
                after_round: raw.after_round,
                first_output: raw.first_output,
                output_count: raw.output_count,
                op_begin: raw.op_begin,
                op_end,
                grinds,
                restart_from: raw.restart_from,
            });
        }

        let total_cmds = commands.len() as u32;
        let (_, post_grinds) = split_grinds(post_begin..total_cmds, &positive_grinds);

        Ok(Self {
            commands,
            data_len: next_slot as usize,
            member_count: decl.members.len(),
            digests_at,
            digests,
            required,
            prefix_end,
            prefix_grinds,
            rounds,
            exits,
            output_slots,
            post_first_output,
            post_begin,
            post_grinds,
            coeff_slots,
            draw_slots,
            claim_inputs: claim.inputs,
        })
    }

    /// End command index of the prefix op span before cooperative grinds or round 0.
    pub fn prefix_end(&self) -> u32 {
        self.prefix_end
    }

    /// Cooperative grinds inside the prefix span, each paired with its trailing ops.
    pub fn prefix_grinds(&self) -> &[(PositiveGrind, Range<u32>)] {
        &self.prefix_grinds
    }

    /// Per-round schedule segments in batch round order.
    pub fn rounds(&self) -> &[RoundOpPlan] {
        &self.rounds
    }

    /// Mid-batch exit segments in schedule order.
    pub fn exits(&self) -> &[ExitOpPlan] {
        &self.exits
    }

    /// Data slot holding the challenge squeezed after `batch_round`, if any.
    pub fn round_challenge_slot(&self, batch_round: usize) -> Option<u32> {
        self.rounds
            .get(batch_round)
            .and_then(|plan| plan.challenge_slot)
    }

    /// Data slots frozen at round 0 for each batch member's scaling coefficient.
    pub fn coeff_slots(&self) -> &[u32] {
        &self.coeff_slots
    }

    /// Number of `F128` entries in the device schedule `data` buffer.
    pub fn data_len(&self) -> usize {
        self.data_len
    }

    /// Index of the first post-round command (`Op::Absorb` of computed outputs through `Finish`).
    pub fn post_begin(&self) -> u32 {
        self.post_begin
    }

    /// Cooperative grinds inside the postfix span, each paired with its trailing ops.
    pub fn post_grinds(&self) -> &[(PositiveGrind, Range<u32>)] {
        &self.post_grinds
    }

    /// Starting index in the computed output sequence for postfix outputs.
    pub fn post_first_output(&self) -> usize {
        self.post_first_output
    }

    /// Total number of lowered commands, including the trailing `Finish`.
    pub fn command_count(&self) -> u32 {
        self.commands.len() as u32
    }

    /// Total number of computed outputs absorbed across exits and postfix.
    pub fn output_count(&self) -> usize {
        self.output_slots.len()
    }

    /// Number of batch members lowered into this schedule.
    pub fn member_count(&self) -> usize {
        self.member_count
    }

    /// Whether post-round ops contain no cooperative grinds and may run inline at the end of `bje_tail_run`.
    pub fn can_inline_post(&self) -> bool {
        self.post_grinds.is_empty()
    }

    /// Whether `slot` is a receipt slot written by a lowered `Op::Squeeze`.
    pub fn is_draw_slot(&self, slot: u32) -> bool {
        self.draw_slots.iter().any(|r| r.contains(&slot))
    }

    /// Returns the device `data` slot for computed output `output_index`.
    pub fn output_slot(&self, output_index: usize) -> Result<u32, EngineError> {
        self.output_slots
            .get(output_index)
            .copied()
            .ok_or(EngineError::Shape("output index out of schedule range"))
    }

    /// Returns the starting data slot for computed outputs `[first, first + len)` after
    /// verifying they occupy contiguous slots in `data`.
    pub fn contiguous_output_slot(&self, first: usize, len: usize) -> Result<u32, EngineError> {
        let end = first
            .checked_add(len)
            .ok_or(EngineError::Shape("member outputs range overflow"))?;
        let slice = self
            .output_slots
            .get(first..end)
            .ok_or(EngineError::Shape("member outputs out of schedule range"))?;
        let base = *slice
            .first()
            .ok_or(EngineError::Shape("empty member outputs"))?;
        for (i, &slot) in slice.iter().enumerate() {
            if slot != base + i as u32 {
                return Err(EngineError::Shape(
                    "member terminal outputs are not contiguous in receipt",
                ));
            }
        }
        Ok(base)
    }

    /// Encodes the initial transcript state and host-provided values into the device `data` buffer.
    pub fn encode_input(
        &self,
        start: &EndState,
        values: &Values,
    ) -> Result<(Vec<F128>, Vec<F128>), EngineError> {
        let fields = self.digests_at - HEADER_FIELDS;
        let shape_err = EngineError::op(0, Failure::TableShape);
        if values.digest_count() != self.digests as usize
            || values
                .read(ValueRange {
                    start: fields,
                    len: 0,
                })
                .is_err()
            || !matches!(
                values.read(ValueRange {
                    start: fields,
                    len: 1
                }),
                Err(Failure::ValueRange(_))
            )
        {
            return Err(shape_err);
        }
        let initial_claims = values
            .read(self.claim_inputs)
            .map_err(|kind| EngineError::op(0, kind))?
            .to_vec();

        let mut data = vec![F128::zero(); self.data_len];
        let omitted = values.derived_ranges();
        if omitted.len() > 2 * END_WORDS {
            return Err(shape_err);
        }
        let encode = |range: &ValueRange| {
            let begin = HEADER_FIELDS + range.start;
            u64::from(begin) | (u64::from(begin + range.len) << 32)
        };
        for (slot, pair) in data[self.data_len - END_WORDS..]
            .iter_mut()
            .zip(omitted.chunks(2))
        {
            *slot = from_limbs(encode(&pair[0]), pair.get(1).map_or(0, encode));
        }
        data[START_SLOT..START_SLOT + END_WORDS].copy_from_slice(&encode_end_state(start)?);
        for (index, cmd) in self.commands.iter().enumerate() {
            if cmd.tag != OpTag::Digest as u32 {
                continue;
            }
            let digest = values
                .read_digest((cmd.a - self.digests_at) / 2)
                .map_err(|kind| EngineError::op(index, kind))?;
            let start = cmd.a as usize;
            let dest = &mut data[start..start + 2];
            for (slot, bytes) in dest.iter_mut().zip(digest.as_chunks::<16>().0) {
                *slot = F128::from_raw(u128::from_le_bytes(*bytes));
            }
        }
        for &(index, range) in &self.required {
            let src = values
                .read(range)
                .map_err(|kind| EngineError::op(index, kind))?;
            let start = (HEADER_FIELDS + range.start) as usize;
            data[start..start + src.len()].copy_from_slice(src);
        }
        Ok((data, initial_claims))
    }

    /// Decodes the device `data` receipt back into a transcript [`Run`].
    pub fn decode_receipt(&self, data: &[F128]) -> Result<Run, EngineError> {
        if data.len() < self.data_len {
            return Err(EngineError::Shape("receipt buffer shorter than schedule"));
        }
        let (fault, kind) = to_limbs(data[0]);
        if fault != 0 {
            let failure = match kind {
                1 => Failure::Nonce,
                2 => Failure::RoundSum,
                3 => Failure::RoundWidth,
                _ => Failure::Sink,
            };
            return Err(EngineError::op((fault - 1) as usize, failure));
        }
        let mut run = Run::default();
        for cmd in &self.commands {
            let out = cmd.out as usize;
            let len = cmd.b as usize;
            match cmd.tag {
                t if t == OpTag::Round as u32 => {
                    let start = cmd.a as usize;
                    run.records.rounds.push(RoundMessage {
                        compressed: data[start..start + len].to_vec(),
                        omitted: data[start + len],
                    });
                }
                t if t == OpTag::Digest as u32 => {
                    let start = cmd.a as usize;
                    let mut digest = [0u8; 32];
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
                t if t == OpTag::Grind as u32 => {
                    let (nonce, present) = to_limbs(data[out]);
                    run.records.nonces.push((present != 0).then_some(nonce));
                }
                t if t == OpTag::Indices as u32 || t == OpTag::Squeeze as u32 => {
                    run.records
                        .squeezed
                        .extend_from_slice(&data[out..out + len]);
                }
                t if t == OpTag::Absorb as u32 && cmd.out != ABSENT => {
                    run.records
                        .computed
                        .extend_from_slice(&data[out..out + len]);
                }
                _ => {}
            }
        }
        let end_slice: &[F128; END_WORDS] = data[self.data_len - END_WORDS..]
            .try_into()
            .map_err(|_| EngineError::Shape("missing end state in receipt"))?;
        run.end_state = decode_end_state(end_slice);
        Ok(run)
    }

    /// Initializes the per-member device state vector and [`BatchState`] header.
    #[cfg(feature = "cuda")]
    pub(crate) fn initial_state(
        &self,
        decl: &BatchDecl,
        initial_claims: &[F128],
        members_addr: u64,
    ) -> Result<(Vec<MemberState>, BatchState), EngineError> {
        if decl.members.len() != self.member_count || initial_claims.len() != self.member_count {
            return Err(EngineError::Shape("initial claim count mismatch"));
        }
        let mut members = Vec::with_capacity(self.member_count);
        for (idx, (member, &claim)) in decl.members.iter().zip(initial_claims).enumerate() {
            let (lo, hi) = to_limbs(claim);
            members.push(MemberState {
                scalar: RawF128 { lo: 1, hi: 0 },
                initial_claim: RawF128 { lo, hi },
                coeff_slot: self.coeff_slots[idx],
                offset: member.offset as u32,
                end: member.end() as u32,
                gruen_start: member.gruen_start() as u32,
                flags: if member.initial_claim_known {
                    MEMBER_CLAIM_KNOWN
                } else {
                    0
                },
                ..MemberState::default()
            });
        }
        let state = BatchState {
            members: members_addr,
            member_count: self.member_count as u32,
            ..BatchState::default()
        };
        Ok((members, state))
    }
}

/// Computes the first batch round eligible for the universal single-CTA tail kernel
/// (`bje_tail_run`). Every non-scalar member active on or after `tail_start` must already
/// be in a banked phase with `pairs <= TAIL_PAIRS`, and no cooperative grinds or mid-batch
/// exits may occur inside the tail.
pub fn compute_tail_start(
    decl: &BatchDecl,
    lowered: &LoweredSchedule,
    member_bank_ready_round: &[usize],
    member_gruen_rounds: &[usize],
) -> usize {
    let total = decl.total_rounds();
    if member_bank_ready_round.len() != decl.members.len()
        || member_gruen_rounds.len() != decl.members.len()
        || lowered.rounds.len() != total
    {
        return total;
    }
    let mut start = total;
    let max_tail = total.min(MAX_TAIL_ROUNDS);
    for candidate in (total - max_tail)..total {
        if lowered.rounds[candidate..total]
            .iter()
            .any(|r| !r.grinds.is_empty())
        {
            continue;
        }
        if lowered.exits.iter().any(|e| e.after_round >= candidate) {
            continue;
        }
        let mut ok = true;
        for (mi, member) in decl.members.iter().enumerate() {
            if member.is_scalar() || candidate >= member.end() {
                continue;
            }
            if candidate < member_bank_ready_round[mi] || member.banked_summand().is_none() {
                ok = false;
                break;
            }
            let local_first = candidate.saturating_sub(member.offset);
            let banked_start = if member.gruen_start() < member.total_rounds() {
                member.gruen_start()
            } else {
                0
            };
            if local_first < banked_start {
                ok = false;
                break;
            }
            let banked_idx = local_first - banked_start;
            let rem = member_gruen_rounds[mi].saturating_sub(banked_idx);
            let pairs = if rem == 0 {
                0
            } else {
                1u64 << (rem - 1).min(62)
            };
            if pairs > TAIL_PAIRS {
                ok = false;
                break;
            }
        }
        if ok {
            start = candidate;
            break;
        }
    }
    start
}

fn ranges_overlap(a: ValueRange, b: ValueRange) -> bool {
    let a_end = a.start.saturating_add(a.len);
    let b_end = b.start.saturating_add(b.len);
    a.len != 0 && b.len != 0 && a.start < b_end && b.start < a_end
}

fn to_limbs(v: F128) -> (u64, u64) {
    let raw = v.to_raw();
    (raw as u64, (raw >> 64) as u64)
}

fn from_limbs(lo: u64, hi: u64) -> F128 {
    F128::from_raw(u128::from(lo) | (u128::from(hi) << 64))
}

fn grind_limit(bits: u32) -> Option<u64> {
    if bits == 0 || bits > MAX_POW_BITS {
        return None;
    }
    Some(u64::MAX >> (MAX_POW_BITS - bits))
}

fn unsupported_op(op: Op) -> Option<&'static str> {
    match op {
        Op::AbsorbRound {
            form: RoundForm::EqualityFactored { .. },
            ..
        } => Some("EqualityFactored"),
        Op::AbsorbRound {
            encoding: RoundEncoding::PublicWords { .. },
            ..
        } => Some("PublicWords"),
        Op::AbsorbWord(_) => Some("AbsorbWord"),
        Op::AbsorbBytes(_) => Some("AbsorbBytes"),
        Op::SqueezeFiltered { .. } => Some("SqueezeFiltered"),
        Op::InitClaim { .. } => Some("InitClaim"),
        Op::Compute { .. } => Some("Compute"),
        Op::Label(_)
        | Op::Absorb { .. }
        | Op::AbsorbRound { .. }
        | Op::AbsorbDigest { .. }
        | Op::Grind { .. }
        | Op::Squeeze { .. }
        | Op::SqueezeIndices { .. }
        | Op::RestartClaim { .. } => None,
    }
}

fn split_grinds(
    span: Range<u32>,
    grinds: &[PositiveGrind],
) -> (u32, Vec<(PositiveGrind, Range<u32>)>) {
    let inside: Vec<PositiveGrind> = grinds
        .iter()
        .copied()
        .filter(|g| g.op_index >= span.start && g.op_index < span.end)
        .collect();
    let Some(first) = inside.first() else {
        return (span.end, Vec::new());
    };
    let mut parts = Vec::with_capacity(inside.len());
    for i in 0..inside.len() {
        let g = inside[i];
        let next = if i + 1 < inside.len() {
            inside[i + 1].op_index
        } else {
            span.end
        };
        parts.push((g, (g.op_index + 1)..next));
    }
    (first.op_index, parts)
}

fn encode_end_state(start: &EndState) -> Result<[F128; END_WORDS], EngineError> {
    if [start.absorb_pos, start.squeeze_pos]
        .into_iter()
        .any(|pos| pos > LANE_RATE_BYTES || !pos.is_multiple_of(size_of::<u64>()))
        || (start.absorb_pos != 0 && start.squeeze_pos != LANE_RATE_BYTES)
    {
        return Err(EngineError::op(0, Failure::SnapshotAlignment));
    }
    let cursors = start.absorb_pos as u64 | ((start.squeeze_pos as u64) << 32);
    let mut words = start.lanes.into_iter().chain([cursors]);
    let mut out = [F128::zero(); END_WORDS];
    for slot in &mut out {
        *slot = from_limbs(words.next().unwrap_or(0), words.next().unwrap_or(0));
    }
    Ok(out)
}

fn decode_end_state(fields: &[F128; END_WORDS]) -> EndState {
    let mut state = EndState::default();
    let words = fields.iter().flat_map(|&slot| {
        let (lo, hi) = to_limbs(slot);
        [lo, hi]
    });
    for (dst, word) in state.lanes.iter_mut().zip(words) {
        *dst = word;
    }
    let (_, cursors) = to_limbs(fields[END_WORDS - 1]);
    state.absorb_pos = cursors as u32 as usize;
    state.squeeze_pos = (cursors >> 32) as usize;
    state
}

fn mark_range(written: &mut Vec<Range<u32>>, mut range: Range<u32>) {
    let first = written.partition_point(|r| r.end < range.start);
    let last = written.partition_point(|r| r.start <= range.end);
    if first < last {
        range.start = range.start.min(written[first].start);
        range.end = range.end.max(written[last - 1].end);
    }
    drop(written.splice(first..last, [range]));
}

fn require_range(
    written: &[Range<u32>],
    required: &mut Vec<(usize, ValueRange)>,
    index: usize,
    range: ValueRange,
) {
    let mut start = range.start;
    let end = start + range.len;
    let before = written.partition_point(|r| r.end <= start);
    let covered = written[before..].iter().map(|r| r.start..r.end.min(end));
    for r in covered.take_while(|r| r.start < end).chain(once(end..end)) {
        if start < r.start {
            required.push((
                index,
                ValueRange {
                    start,
                    len: r.start - start,
                },
            ));
        }
        start = start.max(r.end);
    }
}
