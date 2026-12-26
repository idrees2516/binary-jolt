//! Active-prefix compaction: in-place compaction of structurally-zero trailing
//! columns across sumchecks — the paper's flat-lattice provers compact the
//! structurally-zero trailing columns of their folded matrices in place, the
//! analog of our deferred-codeword working-set management.
//!
//! A sumcheck's column table holds, per column, the value it carries at each
//! round; when a column is structurally zero from some round on — it cannot
//! influence any later round's message — its trailing words are dead weight in
//! the working set. The compaction walks the table in place and truncates every
//! column's trailing zero run, keeping the leading active prefix.

/// A column table for compaction: one entry per column, the column's per-round
/// values.
///
/// The compaction is in place: [`compact_active_prefix`] mutates the table.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ColumnTable {
    columns: Vec<Vec<u64>>,
}

impl ColumnTable {
    /// An empty table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// One table of `columns`.
    #[must_use]
    pub fn from_columns(columns: Vec<Vec<u64>>) -> Self {
        Self { columns }
    }

    /// The table's columns.
    #[must_use]
    pub fn columns(&self) -> &[Vec<u64>] {
        &self.columns
    }

    /// The words the table holds.
    #[must_use]
    pub fn words(&self) -> usize {
        self.columns.iter().map(Vec::len).sum()
    }
}

/// Compacts the table in place: every column's trailing run of structural
/// zeros is truncated, keeping the active prefix.
///
/// A column that is entirely zero keeps exactly one word — its activity is not
/// the number of words it holds but whether it can be dropped from the
/// working set, and an all-zero column's single word is the cheapest witness
/// of its structure.
///
/// Returns the number of words the compaction saved.
#[must_use]
pub fn compact_active_prefix(table: &mut ColumnTable) -> usize {
    let before = table.words();
    for column in &mut table.columns {
        let active = column
            .iter()
            .rposition(|&value| value != 0)
            .map_or(0, |position| position + 1)
            .max(1);
        column.truncate(active);
    }
    before - table.words()
}

#[cfg(test)]
mod tests {
    use super::{compact_active_prefix, ColumnTable};

    // keep: (a) trailing structural zeros compact in place
    #[test]
    fn trailing_zeros_compact() {
        let mut table = ColumnTable::from_columns(vec![
            vec![1, 2, 3, 0, 0, 0, 0],
            vec![0, 0, 0, 0, 0, 0, 0],
            vec![9, 0, 0],
        ]);
        let saved = compact_active_prefix(&mut table);
        assert_eq!(saved, 4 + 6 + 2);
        assert_eq!(table.columns(), &[
            vec![1, 2, 3],
            vec![0],
            vec![9],
        ]);
    }

    // keep: (b) the all-zero column keeps one word
    #[test]
    fn zero_column_keeps_one_word() {
        let mut table = ColumnTable::from_columns(vec![vec![0, 0, 0, 0]]);
        assert_eq!(compact_active_prefix(&mut table), 3);
        assert_eq!(table.columns(), &[vec![0]]);
    }

    // keep: (c) fully active tables save nothing
    #[test]
    fn active_tables_save_nothing() {
        let mut table = ColumnTable::from_columns(vec![
            vec![1, 2, 3, 4],
            vec![0, 1, 0, 2],
        ]);
        assert_eq!(compact_active_prefix(&mut table), 0);
        assert_eq!(table.words(), 8);
    }

    // keep: (d) the compaction compounds across sumcheck rounds
    #[test]
    fn compaction_compounds_across_rounds() {
        // The paper's shape: each sumcheck round leaves more trailing structure
        // dead; the working set shrinks round by round.
        let columns = vec![
            vec![1, 1, 0, 0, 0, 0, 0, 0],
            vec![2, 2, 2, 0, 0, 0, 0, 0],
            vec![3, 3, 3, 3, 3, 0, 0, 0],
        ];
        let mut table = ColumnTable::from_columns(columns);
        let mut total = 0;
        // The rounds consume the leading columns one by one; the compaction
        // runs after each.
        let mut previous = table.words();
        for _ in 0..3 {
            for column in &mut table.columns {
                if column.is_empty() {
                    break;
                }
                column.remove(0);
            }
            total += compact_active_prefix(&mut table);
            assert!(
                table.words() <= previous,
                "the working set shrinks monotonically"
            );
            previous = table.words();
        }
        assert!(total > 0, "the compaction saved words across rounds");
    }
}
