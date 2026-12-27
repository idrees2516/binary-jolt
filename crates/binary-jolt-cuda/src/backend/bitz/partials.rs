use binary_jolt_verifier::bitz::plan::Levels;
use jolt_field::F128;

use crate::device::{DeviceTable, GpuError, PlanError, ProofContext, Shape, TableId, BITZ_FRONT};

#[derive(Debug)]
pub(super) struct PartialLayout {
    factors: TableId<F128>,
    subsets: TableId<F128>,
    terminal: TableId<F128>,
    capacities: [usize; 3],
}

impl PartialLayout {
    pub(super) fn declare(shape: &mut Shape, levels: &Levels) -> Result<Self, PlanError> {
        let r = levels
            .as_slice()
            .iter()
            .map(|level| level.r())
            .max()
            .unwrap_or_default();
        let rows = 1usize
            .checked_shl(u32::from(r))
            .ok_or(PlanError::Overflow)?;
        let width = rows.min(8);
        let entries = (rows / width)
            .checked_mul(1 << width)
            .ok_or(PlanError::Overflow)?;
        let columns = levels.terminal().map_or(1, |level| level.columns());
        Ok(Self {
            factors: shape.table((usize::from(r) * 2).max(1), BITZ_FRONT..=BITZ_FRONT)?,
            subsets: shape.table(entries, BITZ_FRONT..=BITZ_FRONT)?,
            terminal: shape.table(columns, BITZ_FRONT..=BITZ_FRONT)?,
            capacities: [(usize::from(r) * 2).max(1), entries, columns],
        })
    }

    pub(super) fn bind(&self, ctx: &ProofContext) -> Result<[DeviceTable<F128>; 3], GpuError> {
        let [factors, subsets, terminal] = self.capacities;
        Ok([
            ctx.reserve(self.factors, factors)?,
            ctx.reserve(self.subsets, subsets)?,
            ctx.reserve(self.terminal, terminal)?,
        ])
    }
}
