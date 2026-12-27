//! Capture-time capacity lowering for the shared BitZ and Keccak driver.

use binary_jolt_verifier::{
    bitz::{
        exponent::batch::{Batch, ARITY, ARITY_LOG},
        plan::Levels,
    },
    chains::{Chains, Tick},
    grinding::GrindBits,
    transcript::BinaryJoltTranscript,
};
use std::num::TryFromIntError;

pub(crate) const CAPACITY: usize = 1024;

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum PlanError {
    Geometry,
    Difficulty,
    Overflow,
    Capacity,
}

impl From<TryFromIntError> for PlanError {
    fn from(_: TryFromIntError) -> Self {
        Self::Overflow
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Front {
    /// Low and top Keccak partitions are both present.
    pub mixed: bool,
    pub registration: bool,
}

#[derive(Clone, Copy)]
enum Op {
    Marker,
    Columns { bits: u32 },
    Roots,
    Slots { bits: u32 },
    KeccakHead,
    Round { degree: u32, bits: u32 },
    Children,
    Selector { bits: u32 },
    Leaves,
    BigintRegistration,
}

#[derive(Debug, Default)]
struct Output {
    fields: u32,
    nonces: u32,
}

impl Output {
    fn bytes(&self) -> u64 {
        u64::from(self.fields) * 16 + u64::from(self.nonces) * 8
    }
}

#[derive(Debug, Default)]
pub(crate) struct Plan {
    commands: usize,
    bitz: Output,
    shared: Output,
    challenges: u32,
    vectors: u32,
}

fn reserve(cursor: &mut u32, count: u32) -> Result<(), PlanError> {
    *cursor = cursor.checked_add(count).ok_or(PlanError::Overflow)?;
    Ok(())
}

impl Plan {
    pub fn command_count(&self) -> usize {
        self.commands
    }

    pub fn lower(chains: Chains<'_>, levels: &Levels, front: Front) -> Result<Self, PlanError> {
        Self::with_capacity(chains, levels, front, CAPACITY)
    }

    pub fn with_capacity(
        chains: Chains<'_>,
        levels: &Levels,
        front: Front,
        capacity: usize,
    ) -> Result<Self, PlanError> {
        if capacity > CAPACITY {
            return Err(PlanError::Capacity);
        }
        let batch = Batch::new(levels);
        let has_k = chains.keccak_shape().is_some();
        if front.mixed && !has_k {
            return Err(PlanError::Geometry);
        }
        let mut plan = Self::default();
        let boundary = |plan: &mut Self, op| plan.emit(None, op, batch, front, capacity);
        if !levels.is_empty() {
            boundary(&mut plan, Op::Marker)?;
            if batch.column_log() != 0 {
                let bits = batch
                    .root_grind_bits::<BinaryJoltTranscript>()
                    .map_err(|_| PlanError::Difficulty)?;
                boundary(&mut plan, Op::Columns { bits })?;
            }
            boundary(&mut plan, Op::Roots)?;
            if batch.slot_log() != 0 {
                let bits = batch
                    .slot_grind_bits::<BinaryJoltTranscript>()
                    .map_err(|_| PlanError::Difficulty)?;
                boundary(&mut plan, Op::Slots { bits })?;
            }
        }
        let register_first = front.registration && has_k && !chains.has_shared_ticks();
        if register_first {
            boundary(&mut plan, Op::BigintRegistration)?;
        }
        if has_k {
            boundary(&mut plan, Op::KeccakHead)?;
        }
        let mut layers = batch.layers();
        for tick in chains.ticks() {
            let entry = u32::try_from(plan.commands)?;
            let mut issue = |op| plan.emit(Some(tick), op, batch, front, capacity);
            let k = tick.keccak_rounds();
            let Some(layer) = tick.bitz else {
                let _ = u32::try_from(k)?;
                issue(Op::Marker)?;
                continue;
            };
            let expected = layers.next().ok_or(PlanError::Geometry)?;
            let b = layer.parent_vars();
            if expected.index() != layer.index() || expected.parent_vars() != b {
                return Err(PlanError::Geometry);
            }
            let shared = tick.keccak.is_some();
            let bind = shared || b != 0;
            let start = entry
                .checked_add(1 + u32::from(bind) + u32::from(shared))
                .ok_or(PlanError::Overflow)?;
            let len = u32::try_from(b.max(k))?;
            if start.checked_add(len).ok_or(PlanError::Overflow)? as usize > capacity {
                return Err(PlanError::Capacity);
            }
            issue(Op::Marker)?;
            if bind {
                issue(Op::Marker)?;
            }
            if shared {
                issue(Op::Marker)?;
                for (i, scheduled) in tick.shared_rounds::<BinaryJoltTranscript>().enumerate() {
                    let (degree, bits) = scheduled.map_err(|_| PlanError::Difficulty)?;
                    let _ = u32::try_from(i)?;
                    issue(Op::Round {
                        degree: degree.try_into()?,
                        bits,
                    })?;
                }
            } else {
                for i in 0..b {
                    let bits = layer
                        .round_grind_bits::<BinaryJoltTranscript>(i)
                        .map_err(|_| PlanError::Difficulty)?;
                    let _ = u32::try_from(i)?;
                    issue(Op::Round {
                        degree: ARITY.try_into()?,
                        bits,
                    })?;
                }
            }
            issue(Op::Children)?;
            if shared {
                issue(Op::Marker)?;
            }
            issue(Op::Marker)?;
            let bits = layer
                .child_grind_bits::<BinaryJoltTranscript>()
                .map_err(|_| PlanError::Difficulty)?;
            issue(Op::Selector { bits })?;
            if shared {
                issue(Op::Marker)?;
            }
        }
        if layers.next().is_some() {
            return Err(PlanError::Geometry);
        }
        if !levels.is_empty() {
            boundary(&mut plan, Op::Leaves)?;
            boundary(&mut plan, Op::Marker)?;
        }
        if has_k {
            boundary(&mut plan, Op::Marker)?;
            boundary(&mut plan, Op::Marker)?;
        }
        if front.registration && !register_first {
            boundary(&mut plan, Op::BigintRegistration)?;
        }
        if has_k {
            boundary(&mut plan, Op::Marker)?;
        }
        boundary(&mut plan, Op::Marker)?;
        if u64::from(plan.bitz.fields) != batch.sent_values_with_ticks(chains) {
            return Err(PlanError::Geometry);
        }
        // The resident proof writers take byte offsets as well as field indices.
        for output in [&plan.bitz, &plan.shared] {
            let _ = u32::try_from(output.bytes())?;
        }
        Ok(plan)
    }

    fn emit(
        &mut self,
        tick: Option<Tick>,
        op: Op,
        batch: Batch<'_>,
        front: Front,
        capacity: usize,
    ) -> Result<(), PlanError> {
        if self.commands >= capacity {
            return Err(PlanError::Capacity);
        }
        let _bitz = tick
            .and_then(|t| t.bitz)
            .map(|layer| u8::try_from(layer.index()))
            .transpose()?;
        let keccak = tick.and_then(|t| t.keccak).map(u8::try_from).transpose()?;
        let (width, draws, bits) = match op {
            Op::Columns { bits } => (0, batch.column_log().try_into()?, bits),
            Op::Roots => (batch.asserted_root_count().try_into()?, 0, 0),
            Op::Slots { bits } => (0, batch.slot_log().try_into()?, bits),
            Op::Round { degree, bits } => (degree, 1, bits),
            Op::Children => (ARITY.try_into()?, 0, 0),
            Op::Selector { bits } => (0, ARITY_LOG.try_into()?, bits),
            Op::Leaves => (batch.forest_count().try_into()?, 0, 0),
            Op::Marker | Op::KeccakHead | Op::BigintRegistration => (0, 0, 0),
        };
        if bits != 0 && GrindBits::new(bits).is_none() {
            return Err(PlanError::Difficulty);
        }
        let vectors = match op {
            Op::KeccakHead => 1 + u32::from(front.mixed),
            Op::BigintRegistration => 1,
            Op::Marker
            | Op::Columns { .. }
            | Op::Roots
            | Op::Slots { .. }
            | Op::Round { .. }
            | Op::Children
            | Op::Selector { .. }
            | Op::Leaves => 0,
        };
        let output = if matches!(op, Op::Round { .. }) && keccak.is_some() {
            &mut self.shared
        } else {
            &mut self.bitz
        };
        reserve(&mut output.fields, width)?;
        reserve(&mut output.nonces, u32::from(bits != 0))?;
        reserve(&mut self.challenges, draws)?;
        reserve(&mut self.vectors, vectors)?;
        self.commands += 1;
        Ok(())
    }
}
