//! Linear bit claims that the exponent and parity reductions emit.

use super::Terminal;
use crate::{
    bitz::plan::{Level, Levels, PARTIAL_ROW_LOG},
    points::{equality_table, PointsError},
};
use jolt_field::F128;

/// A bit table of the recursion. Table 0 is the input bits x; table k >= 1
/// holds the partial bits `t` of level k-1, in the auxiliary payload, and is
/// level k's input. A zero-knowledge chain routes its inputs by
/// [`Levels::input_table`] and [`Levels::merged`], and its quotient digits to
/// [`Levels::quotient`].
pub type TableIndex = usize;

/// `sum_s rows[s mod |rows|] eq(columns, s / |rows|) bit_table(s)`: a tensor
/// weight whose low factor is an explicit row table and whose high factor is
/// an equality point, low coordinate first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TensorTerm {
    pub table: TableIndex,
    pub rows: Vec<F128>,
    pub columns: Vec<F128>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimKind {
    /// A left leaf endpoint of `level`, on table `level`.
    LeftLeaf,
    /// A right leaf endpoint of `level`, on table `level + 1`.
    RightLeaf,
    /// The parity obligation of `level` at its column point.
    Parity,
}

impl ClaimKind {
    pub(super) fn table(self, level: usize) -> TableIndex {
        match self {
            Self::LeftLeaf | Self::Parity => level,
            Self::RightLeaf => level + 1,
        }
    }
}

/// Public table identities of one exponent output, without challenge-dependent
/// coefficients or values. The composition uses these identities to count table
/// splits; the claim constructors use the same [`ClaimKind::table`] mapping.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimTables {
    pub kind: ClaimKind,
    pub level: usize,
    pub tables: Vec<TableIndex>,
}

const TERMINAL_CLAIMS: [ClaimKind; 2] = [ClaimKind::LeftLeaf, ClaimKind::Parity];
const NONTERMINAL_CLAIMS: [ClaimKind; 3] =
    [ClaimKind::LeftLeaf, ClaimKind::RightLeaf, ClaimKind::Parity];

fn level_claim_kinds(level: Level) -> &'static [ClaimKind] {
    if level.is_terminal() {
        &TERMINAL_CLAIMS
    } else {
        &NONTERMINAL_CLAIMS
    }
}

pub(crate) fn planned_equation_count(level: Level) -> u64 {
    level_claim_kinds(level).len() as u64
}

pub fn schedule_equation_count(levels: u8) -> u64 {
    u64::from(levels.saturating_sub(1)) * NONTERMINAL_CLAIMS.len() as u64
        + u64::from(levels != 0) * TERMINAL_CLAIMS.len() as u64
}

/// Field products to scale the row tables at the combination boundary.
pub(crate) fn planned_row_scalings(level: Level) -> u64 {
    let rows = 1u64 << level.left().row_log();
    let partial_rows = 1 << PARTIAL_ROW_LOG;
    level_claim_kinds(level)
        .iter()
        .map(|kind| match kind {
            ClaimKind::LeftLeaf => rows,
            ClaimKind::RightLeaf => partial_rows,
            ClaimKind::Parity => 0,
        })
        .sum()
}

/// Output order of [`super::verify`]: left leaf, optional right leaf, parity.
pub fn planned_claim_tables(levels: &Levels) -> Vec<ClaimTables> {
    levels
        .as_slice()
        .iter()
        .enumerate()
        .flat_map(|(index, level)| {
            level_claim_kinds(*level).iter().copied().map(move |kind| {
                let mut tables = if kind == ClaimKind::RightLeaf {
                    vec![kind.table(index)]
                } else {
                    input_tables(levels, index)
                };
                if kind == ClaimKind::Parity && !level.is_terminal() {
                    tables.push(ClaimKind::RightLeaf.table(index));
                }
                ClaimTables {
                    kind,
                    level: index,
                    tables,
                }
            })
        })
        .collect()
}

fn input_tables(levels: &Levels, index: usize) -> Vec<TableIndex> {
    match levels.merged() {
        Some(merged) if index + 1 == levels.len() => (merged.map(|(table, _)| table).into_iter())
            .chain(levels.quotient().map(|(table, _)| table))
            .collect(),
        _ => vec![levels.input_table(index)],
    }
}

/// Points the terms of level `level` on its input, written as table `level`,
/// at the tables that `levels` routes it to. The merged terminal's `2^r` rows
/// split into the witness block's terms, then the pad block's; the rows past
/// both are virtual zeros with no term. The quotient's digits follow at row
/// `2^r`, padded with identity rows to a power of two.
pub(super) fn route_term(
    levels: &Levels,
    level: usize,
    mut term: TensorTerm,
    routed: &mut Vec<TensorTerm>,
) -> Option<()> {
    match levels.merged() {
        Some(merged) if term.table == level && level + 1 == levels.len() => {
            let mut start = 0usize;
            for (table, log) in merged {
                let end = start.checked_add(1usize.checked_shl(log.into())?)?;
                let rows = term.rows.get(start..end)?.to_vec();
                let columns = term.columns.clone();
                routed.push(TensorTerm {
                    table,
                    rows,
                    columns,
                });
                start = end;
            }
            let (table, digits) = levels.quotient()?;
            let start = levels.terminal()?.rows();
            let end = start.checked_add(usize::from(digits).next_power_of_two())?;
            let rows = term.rows.get(start..end)?.to_vec();
            routed.push(TensorTerm {
                table,
                rows,
                columns: term.columns,
            });
        }
        _ => {
            if term.table == level {
                term.table = levels.input_table(level);
            }
            routed.push(term);
        }
    }
    Some(())
}

/// `sum of terms = value`. Each claim is a fixed polynomial before its
/// consumer's batching coefficient is drawn, so the consumer gives every claim
/// its own coefficient.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitClaim {
    pub kind: ClaimKind,
    pub level: usize,
    pub terms: Vec<TensorTerm>,
    pub value: F128,
}

/// The leaf endpoint `v = sum eq(r_i,i) eq(r_j,j) [1 + (beta_i + 1) x_ij]`
/// expanded directly: since the equality weights sum to one, the bits satisfy
/// `sum eq(r_i,i) (beta_i + 1) eq(r_j,j) x_ij = v + 1`. Costs `2R - 2`
/// products.
pub fn leaf_claim(
    kind: ClaimKind,
    level: usize,
    bases: &[F128],
    point: LeafPoint,
    value: F128,
) -> Result<BitClaim, PointsError> {
    let rows = equality_table(&point.rows)?
        .into_iter()
        .zip(bases)
        .map(|(weight, &base)| weight * (base + F128::from_raw(1)))
        .collect();
    Ok(BitClaim {
        kind,
        level,
        terms: vec![TensorTerm {
            table: kind.table(level),
            rows,
            columns: point.columns,
        }],
        value: value + F128::from_raw(1),
    })
}

/// A leaf point split into the bit table's row and column coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafPoint {
    pub rows: Vec<F128>,
    pub columns: Vec<F128>,
}

/// Where the parity claim reads `t_0j`, the low bit of each partial.
#[derive(Clone, Copy, Debug)]
pub enum PartialParity<'a> {
    /// A nonterminal level: bit position 0 of table `level + 1`.
    Committed,
    Terminal {
        terminal: Terminal<'a>,
        column_weights: &'a [F128],
    },
}

/// `0 = sum_j eq(ell,j) [sum_i par_i x_ij + t_0j]` at the final left leaf's
/// column point. A disclosed `t_0j` moves to the value side explicitly, and
/// the merged terminal's value is the low bit of `lift(u_*)`, with the
/// quotient's `k_0` among its rows.
pub fn parity_claim(
    level: usize,
    parities: &[bool],
    columns: &[F128],
    partial: PartialParity<'_>,
) -> BitClaim {
    let rows = parities
        .iter()
        .map(|&parity| F128::from_raw(u128::from(parity)))
        .collect();
    let mut terms = vec![TensorTerm {
        table: ClaimKind::Parity.table(level),
        rows,
        columns: columns.to_vec(),
    }];
    let value = match partial {
        PartialParity::Committed => {
            let mut low_bit = vec![F128::from_raw(0); 1 << PARTIAL_ROW_LOG];
            if let Some(first) = low_bit.first_mut() {
                *first = F128::from_raw(1);
            }
            terms.push(TensorTerm {
                table: ClaimKind::RightLeaf.table(level),
                rows: low_bit,
                columns: columns.to_vec(),
            });
            F128::from_raw(0)
        }
        PartialParity::Terminal {
            terminal,
            column_weights,
        } => terminal.parity(column_weights),
    };
    BitClaim {
        kind: ClaimKind::Parity,
        level,
        terms,
        value,
    }
}

pub(super) fn disclosed_parity(partials: &[u128], column_weights: &[F128]) -> F128 {
    partials
        .iter()
        .zip(column_weights)
        .filter(|(&partial, _)| partial & 1 == 1)
        .map(|(_, &weight)| weight)
        .sum()
}

/// Forms the parity equation at the final left leaf, using the terminal side
/// or the next committed table.
pub fn level_parity(
    level: usize,
    parities: &[bool],
    point: &LeafPoint,
    terminal: Option<Terminal<'_>>,
) -> Result<BitClaim, PointsError> {
    let weights;
    let partial = if let Some(terminal) = terminal {
        weights = equality_table(&point.columns)?;
        PartialParity::Terminal {
            terminal,
            column_weights: &weights,
        }
    } else {
        PartialParity::Committed
    };
    Ok(parity_claim(level, parities, &point.columns, partial))
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "the planned output identities are a frozen protocol fixture"
)]
mod tests {
    use super::{planned_claim_tables, ClaimKind};
    use crate::bitz::plan::{BitzVersion, Levels};

    // keep: (d) Exponent claims follow level and table order
    #[test]
    fn planned_outputs_preserve_level_and_table_order() {
        let levels = Levels::checked(10, &[8, 8], &BitzVersion::DEFAULT).unwrap();
        let tables = planned_claim_tables(&levels)
            .into_iter()
            .map(|claim| (claim.kind, claim.level, claim.tables))
            .collect::<Vec<_>>();
        assert_eq!(
            tables,
            [
                (ClaimKind::LeftLeaf, 0, vec![0]),
                (ClaimKind::RightLeaf, 0, vec![1]),
                (ClaimKind::Parity, 0, vec![0, 1]),
                (ClaimKind::LeftLeaf, 1, vec![1]),
                (ClaimKind::Parity, 1, vec![1]),
            ]
        );
        assert_eq!(planned_claim_tables(&Levels::absent()), vec![]);
    }
}
