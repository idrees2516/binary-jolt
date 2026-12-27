use binary_jolt_prover::bitz::witness::WitnessError;
use jolt_field::F128;
use thiserror::Error;

mod witness;
use self::witness::NativeLayout;
use super::binding::PlacedLayout;
#[cfg(all(test, feature = "test-utils", not(feature = "cuda")))]
use super::{binding::Descriptors, CompactSource};
use crate::bitz::aux_reduce::records_projection::RecordProjectionError;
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
    #[error(transparent)]
    Witness(#[from] WitnessError),
    #[error(transparent)]
    Projection(#[from] RecordProjectionError),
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

pub(super) fn pack_words(words: &[u64]) -> Vec<F128> {
    words
        .chunks(2)
        .map(|pair| {
            let (lo, rest) = pair.split_first().unwrap_or((&0, &[]));
            F128::from_raw(u128::from(*lo) | u128::from(rest.first().copied().unwrap_or(0)) << 64)
        })
        .collect()
}

#[cfg(all(test, feature = "test-utils", not(feature = "cuda")))]
impl FoldedRecordLayout {
    pub(crate) fn fixture_payloads(
        &self,
        ctx: &ProofContext,
        source: CompactSource,
    ) -> Result<Descriptors, RecordError> {
        use crate::bitz::compact::test_support::SOURCE;
        self.prepare_placed(ctx, source, 1, |primary, secondary, _, _| {
            for writer in [Some(primary), secondary].into_iter().flatten() {
                let fields = vec![F128::default(); writer.capacity()];
                writer.write_payload(ctx, SOURCE, &fields)?;
            }
            Ok(())
        })
        .map(|(tables, _, _, _)| tables)
    }
}

#[cfg(all(test, feature = "test-utils", not(feature = "cuda")))]
mod tests {
    use super::*;
    use crate::bitz::aux_reduce::records_projection::split_catalogue;
    use binary_jolt_arith::integer::MOpcode;
    use binary_jolt_integer::Modulus;
    use binary_jolt_verifier::bitz::bridge::weights::MAX_TERMS;
    use binary_jolt_verifier::bitz::piop::RecordCounts;
    use binary_jolt_verifier::bitz::plan::plan_bigint_records;
    use binary_jolt_verifier::bitz::prepared::PinnedArithmetic;
    use std::error::Error;

    // keep: (b) the placed writer retains all replies across packet boundaries.
    #[test]
    fn placed_split_capacity_covers_all_classes() -> Result<(), Box<dyn Error>> {
        let wide = [1; 10];
        let mut m = RecordCounts::default();
        m[MOpcode::MUL as usize] = 3;
        let plan = plan_bigint_records(&m, &wide, 16)?.ok_or(CompactError::Shape)?;
        let integer = IntegerLayout::from_bigint_plan(&m, &wide, &plan.layout)?;
        let pinned = PinnedArithmetic::from_layout(integer, plan)?;
        let (_, pieces) = split_catalogue(&pinned.layout, &pinned.plan)?;
        assert_eq!(pieces, pinned.leaves.combined_classes.len());
        assert!(pieces > MAX_TERMS);
        let metadata = Modulus::new((1 << 118) - 5)?
            .with_proof_prime(|fq| RecordMetadata::new(&fq, &pinned.layout))?;
        let mut shape = Shape::new(16, 1, Vec::new());
        assert!(FoldedRecordLayout::declare_placed(&mut shape, &metadata, 0).is_err());
        let layout = FoldedRecordLayout::declare_placed(&mut shape, &metadata, pieces)?;
        let ctx = ProofContext::unsubmitted(&shape)?;
        let [_, _, _, replies] = layout.bind_split(&ctx)?;
        assert_eq!(replies.len(), pieces);
        Ok(())
    }
}
