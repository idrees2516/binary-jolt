use binary_jolt_arith::integer::placement::RecordPlacement;
use binary_jolt_arith::integer::MOpcode;
use binary_jolt_verifier::bitz::bridge::weights::{COMPACT_TENSOR_LOG_LIMIT, MAX_TERMS};
use jolt_field::F128;

use super::{CompactError, FoldedRecordLayout, IntegerLayout, PayloadLayout, RecordError};
use crate::bitz::aux_reduce::records_projection::{MAX_TILES, SPLIT_TERM_WORDS};
use crate::device::{DeviceTable, ProofContext, Shape, TableId, BITZ_FRONT};

type PlacedClasses = (usize, Vec<(MOpcode, usize, usize)>);

impl FoldedRecordLayout {
    pub(crate) fn placed_advice(&self, trace_rows: u64) -> Result<usize, CompactError> {
        super::super::check_trace_domain(trace_rows)?;
        if self.native.count as u64 > trace_rows {
            return Err(CompactError::Binding);
        }
        let cycles = usize::try_from(trace_rows).map_err(|_| CompactError::Overflow)?;
        cycles
            .checked_mul(size_of::<u32>())
            .and_then(|refs| refs.checked_next_multiple_of(256))
            .zip(self.rows.bytes.checked_next_multiple_of(256))
            .and_then(|(refs, payload)| refs.checked_add(payload))
            .ok_or(CompactError::Overflow)
    }

    // Stage A appends T cycle references and m advice words after the compact payload.
    pub(crate) fn placed_slab_fields(&self, trace_rows: u64) -> Result<usize, CompactError> {
        if self.native.count == 0 {
            return Ok(0);
        }
        self.placed_advice(trace_rows)?
            .checked_add(
                self.native
                    .count
                    .checked_mul(size_of::<u64>())
                    .ok_or(CompactError::Overflow)?,
            )
            .and_then(|end| end.checked_next_multiple_of(256))
            .map(|bytes| bytes / size_of::<F128>())
            .ok_or(CompactError::Overflow)
    }

    pub(crate) fn placed_classes(
        &self,
        placement: &RecordPlacement,
    ) -> Result<PlacedClasses, CompactError> {
        if placement.live() == 0
            || self.native.count as u64 != placement.live()
            || !self.layout.matches_m_counts(placement.counts())
        {
            return Err(CompactError::Binding);
        }
        let cycles = 1u64
            .checked_shl(placement.log_t())
            .ok_or(CompactError::Overflow)?;
        let advice = self.placed_advice(cycles)?;
        let classes = self
            .rows
            .classes
            .iter()
            .map(|span| (span.opcode, span.records, span.pointers.start))
            .collect();
        Ok((advice, classes))
    }
}

#[derive(Debug)]
pub(super) struct NativeLayout {
    count: usize,
    descriptors: TableId<F128>,
    factors: TableId<F128>,
    scratch: TableId<F128>,
    replies: TableId<F128>,
    capacities: [usize; 4],
}

impl NativeLayout {
    pub(super) fn declare(
        shape: &mut Shape,
        layout: &IntegerLayout,
        rows: &PayloadLayout,
        placed_pieces: usize,
    ) -> Result<Self, RecordError> {
        if placed_pieces == 0 {
            return Err(CompactError::Shape.into());
        }
        let count = rows.classes.iter().try_fold(0usize, |sum, span| {
            sum.checked_add(span.records).ok_or(CompactError::Overflow)
        })?;
        // Every tensor uses a bounded low table and two halves of its high equality.
        let log = layout.log_slots();
        let factors = (1usize << COMPACT_TENSOR_LOG_LIMIT)
            + (1usize << (log / 2))
            + (1usize << log.div_ceil(2));
        let capacities = [
            (MAX_TERMS * (SPLIT_TERM_WORDS + 1)).div_ceil(2),
            MAX_TERMS * factors,
            MAX_TERMS * MAX_TILES,
            placed_pieces,
        ];
        let mut table = |i: usize| shape.table(capacities[i], BITZ_FRONT..=BITZ_FRONT);
        let [descriptors, factors, scratch, replies] = [table(0)?, table(1)?, table(2)?, table(3)?];
        Ok(Self {
            count,
            descriptors,
            factors,
            scratch,
            replies,
            capacities,
        })
    }

    pub(super) fn bind_split(
        &self,
        ctx: &ProofContext,
    ) -> Result<[DeviceTable<F128>; 4], RecordError> {
        let [descriptors, factors, scratch, replies] = self.capacities;
        Ok([
            ctx.reserve(self.descriptors, descriptors)?,
            ctx.reserve(self.factors, factors)?,
            ctx.reserve(self.scratch, scratch)?,
            ctx.reserve(self.replies, replies)?,
        ])
    }
}
