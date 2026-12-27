use binary_jolt_kernels::product_tree::{pattern_rounds, TABLE_LOG};

use super::{BitzTreeError, Layer};

/// Sizes are in F128 elements until admission.
#[derive(Clone, Copy)]
pub(super) struct Geometry {
    pub(super) rows: usize,
    pub(super) columns: usize,
    pub(super) level: u32,
    pub(super) layer: Layer,
}

/// One u64 per four adjacent children across sixteen columns.
pub(super) struct LeafStripes;

impl LeafStripes {
    pub(super) const COLUMN_LOG: u64 = 4;

    pub(super) fn applies(rows: u64, columns: u64) -> bool {
        rows.checked_mul(columns).is_some_and(|bits| {
            // A shuffle tile spans sixteen groups. For small layers the four
            // consumers save too little traffic to justify a separate launch.
            rows.is_power_of_two()
                && rows >= 64
                && columns.is_power_of_two()
                && pattern_rounds(0, columns.trailing_zeros()) == Self::COLUMN_LOG as usize
                && bits >= 1 << 24
        })
    }
}

impl Geometry {
    pub(super) fn new(
        row_log: u32,
        column_log: u32,
        level: u32,
        layer: Layer,
    ) -> Result<Self, BitzTreeError> {
        let vars = row_log
            .checked_sub(
                level
                    .checked_add(layer.arity_log())
                    .ok_or(BitzTreeError::Geometry)?,
            )
            .and_then(|log| log.checked_add(column_log))
            .ok_or(BitzTreeError::Geometry)?;
        let rows = 1usize.checked_shl(row_log).ok_or(BitzTreeError::Geometry)?;
        let columns = 1usize
            .checked_shl(column_log)
            .ok_or(BitzTreeError::Geometry)?;
        if vars as usize != layer.parent_vars()
            || rows.checked_mul(columns).is_none()
            || rows.checked_mul(32).is_none()
        {
            return Err(BitzTreeError::Geometry);
        }
        Ok(Self {
            rows,
            columns,
            level,
            layer,
        })
    }

    pub(super) fn subset(self) -> (usize, usize, usize) {
        let width = 1usize << self.level.min(TABLE_LOG);
        let blocks = self.rows / width;
        (width, blocks, blocks * (1 << width))
    }

    pub(super) fn packed_rounds(self) -> Option<usize> {
        let rounds = pattern_rounds(self.level, self.columns.trailing_zeros());
        (rounds != 0).then_some(rounds)
    }

    pub(super) fn stripes(self, patterns: Option<usize>) -> bool {
        self.level == 0
            && self.layer.arity() == 4
            && patterns.is_some()
            && LeafStripes::applies(self.rows as u64, self.columns as u64)
    }
}

fn equality_halves(variables: usize) -> Option<(usize, usize)> {
    let table = |log: usize| 1usize.checked_shl(u32::try_from(log).ok()?);
    Some((table(variables.div_ceil(2))?, table(variables / 2)?))
}

/// Split a root table only when the two halves need fewer fields.
pub(super) fn root_equality_split(columns: u64) -> Option<(u64, u64)> {
    if columns <= 4 || !columns.is_power_of_two() {
        return None;
    }
    let (inner, outer) = equality_halves(columns.ilog2() as usize)?;
    Some((inner as u64, outer as u64))
}

/// Round `bound` weights its pairs by an inner table over the low half of
/// the remaining coordinates and an outer table over the rest.
pub(super) fn equality_split(vars: usize, bound: usize) -> Option<(usize, usize)> {
    equality_halves(vars.checked_sub(bound.checked_add(1)?)?)
}

/// The start of round `bound`'s tables when every round's tables are laid
/// out in round order; `bound = vars` gives the total.
pub(super) fn equality_offset(vars: usize, bound: usize) -> Option<usize> {
    (0..bound).try_fold(0usize, |offset, round| {
        let (inner, outer) = equality_split(vars, round)?;
        offset.checked_add(inner)?.checked_add(outer)
    })
}
