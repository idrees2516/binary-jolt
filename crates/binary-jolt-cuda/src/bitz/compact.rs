//! Resident compact integer records and the placed Fq workspace geometry.

mod layout;
mod records;
pub(crate) use layout::CompactLayout;
#[cfg(test)]
pub(crate) use records::payload_bytes;
#[cfg(all(test, feature = "test-utils"))]
pub(crate) use records::CompactClassInput;
pub(crate) use records::{
    BigintPayloadLayout, CompactError, CompactSource, FoldedRecordLayout, PayloadLayout,
    PayloadWriter, RecordError, RecordMetadata, RecordTables, ScatterReceipt,
};

use crate::device::launch::MAX_BLOCKS;
use binary_jolt_verifier::bitz::piop::IntegerLayout;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum BitzZerocheckError {
    #[error("the compact zerocheck has incompatible geometry or challenges")]
    Geometry,
    #[error(transparent)]
    Records(#[from] CompactError),
}

#[derive(Debug)]
pub(crate) struct Geometry {
    round_tasks: u64,
}

impl Geometry {
    pub(crate) fn workspace_bytes(
        layout: &IntegerLayout,
        compact: &CompactLayout,
        initial_words: usize,
        bank_words: [usize; 2],
    ) -> Result<u64, CompactError> {
        let g = Self::new(layout, compact, 0).map_err(|_| CompactError::Shape)?;
        let rounds = layout.log_slots();
        let rest = rounds.saturating_sub(1);
        let inner = 1u64 << (rest / 2);
        let eq_tasks = inner + (1u64 << rest.div_ceil(2));
        let equations = layout.equation_slots() as u64;
        [
            rounds as u64 + equations,
            initial_words as u64,
            bank_words[0] as u64,
            bank_words[1] as u64,
            eq_tasks,
            2 * g.partial_blocks(),
            2,
            3 * equations,
        ]
        .into_iter()
        .try_fold(0u64, u64::checked_add)
        .and_then(|words| words.checked_mul(size_of::<u128>() as u64))
        .ok_or(CompactError::Overflow)
    }

    pub(crate) fn new(
        layout: &IntegerLayout,
        compact: &CompactLayout,
        round: usize,
    ) -> Result<Self, BitzZerocheckError> {
        let rounds = layout.log_slots();
        if rounds >= 63 || round > rounds {
            return Err(BitzZerocheckError::Geometry);
        }
        let mut round_tasks = compact.blocks().len() as u64 * layout.equation_slots() as u64;
        for block in compact.blocks() {
            let equations = block.kind.equations().len() as u64;
            let pairs = block.records.div_ceil(1u64 << (round + 1));
            if block.log_capacity > round {
                round_tasks = round_tasks
                    .checked_add(
                        equations
                            .checked_mul(pairs)
                            .ok_or(BitzZerocheckError::Geometry)?,
                    )
                    .ok_or(BitzZerocheckError::Geometry)?;
            }
        }
        Ok(Self { round_tasks })
    }

    fn blocks(&self) -> u64 {
        self.round_tasks.div_ceil(128).clamp(1, MAX_BLOCKS)
    }

    pub(crate) fn partial_blocks(&self) -> u64 {
        let blocks = self.blocks();
        if blocks == 1 {
            0
        } else {
            blocks
        }
    }
}

#[cfg(all(test, feature = "test-utils"))]
pub(crate) mod test_support {
    use binary_jolt_verifier::bitz::piop::BigintCounts;

    use super::CompactSource;

    pub(crate) const SOURCE: CompactSource = CompactSource {
        epoch: 1,
        source_id: 7,
        trace_rows: 1 << 16,
    };

    pub(crate) const B: BigintCounts = [5, 0, 0, 0, 0, 0, 0, 0, 0, 0];
}
