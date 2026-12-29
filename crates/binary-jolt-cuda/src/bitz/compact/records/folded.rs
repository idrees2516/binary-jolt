use jolt_field::F128;
use thiserror::Error;

mod witness;
use self::witness::NativeLayout;
use super::binding::PlacedLayout;
use crate::device::{DeviceTable, GpuError, PlanError, ProofContext, Shape};

use super::{CompactError, CompactLayout, IntegerLayout, PayloadLayout, RecordMetadata};

#[derive(Debug, Error)]
pub(crate) enum RecordError {
    #[error(transparent)]
    Compact(#[from] CompactError),
    #[error(transparent)]
    Gpu(#[from] GpuError),
    #[error(transparent)]
    Plan(#[from] PlanError),
}

#[derive(Debug)]
pub(crate) struct FoldedRecordLayout {
    layout: IntegerLayout,
    rows: PayloadLayout,
    native: NativeLayout,
    pub(crate) compact: CompactLayout,
    pub(super) placed: Option<Box<PlacedLayout>>,
}

impl FoldedRecordLayout {
    pub(crate) fn declare_placed(
        shape: &mut Shape,
        metadata: &RecordMetadata,
        split_pieces: usize,
    ) -> Result<Self, RecordError> {
        let layout = metadata.layout();
        let rows =
            PayloadLayout::from_counts(layout.m_blocks().map(|(op, block)| (op, block.records)))?;
        let mut result = Self {
            layout: layout.clone(),
            placed: None,
            native: NativeLayout::declare(shape, layout, &rows, split_pieces)?,
            rows,
            compact: CompactLayout::new(layout)?,
        };
        let trace_rows = 1u64
            .checked_shl(shape.log_t())
            .ok_or(CompactError::Overflow)?;
        result.placed = Some(Box::new(PlacedLayout::new(
            shape,
            metadata,
            result.placed_slab_fields(trace_rows)?,
            trace_rows,
        )?));
        Ok(result)
    }

    pub(crate) fn bind_split(
        &self,
        ctx: &ProofContext,
    ) -> Result<[DeviceTable<F128>; 4], RecordError> {
        if self.placed.is_none() {
            return Err(CompactError::Binding.into());
        }
        self.native.bind_split(ctx)
    }
}
