//! Variable orders for the unified sum-check runner.

use jolt_field::F128;

/// The order in which the runner binds the summand's variables.
///
/// Both orders are sound; they differ in the pairing rule the accumulator
/// kernel uses and in how the final point's coordinates map to per-round
/// challenges. Cube indices are little-endian: bit `j` of the index is
/// variable `x_j`.
///
/// * `Msb` — the "half-split" order: each round binds the
///   highest-index remaining variable, so the live table halves pair as
///   `(i, i + half)`. The final point's coordinate `j` took round
///   `num_vars - 1 - j`'s challenge, so the point is the reversed
///   challenge sequence. This is the order a resident-table prover folds
///   most cheaply (one contiguous write per round).
/// * `Lsb` — the "pair-split" order: each round binds the lowest-index
///   remaining variable, so the live table halves pair as adjacent
///   `(2i, 2i + 1)` entries. Coordinate `j` took round `j`'s challenge
///   and the point is the challenge sequence itself. A streaming prover
///   that reads the cube a contiguous chunk at a time prefers this order
///   (cf. the small-space Jolt prover, ePrint 2025/611): pair-split keeps
///   each round's reads contiguous.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Layout {
    /// Bind variables highest-to-lowest; halves split at the top bit.
    Msb,
    /// Bind variables lowest-to-highest; halves split at the low bit.
    Lsb,
}

impl Layout {
    /// The index, within a `num_vars`-variable summand, bound at `round`.
    ///
    /// `round` is zero-based. `Msb` walks `num_vars - 1, .., 0` and `Lsb`
    /// walks `0, 1, ..`.
    pub fn bound_index(&self, num_vars: usize, round: usize) -> usize {
        match self {
            Layout::Msb => num_vars - 1 - round,
            Layout::Lsb => round,
        }
    }

    /// The evaluation point a full run produces from the per-round
    /// challenges, in the member's natural variable order.
    ///
    /// `Msb` bound variable `num_vars - 1 - r` with round `r`'s challenge,
    /// so the point is the reversed sequence; `Lsb` bound variable `r`
    /// with round `r`'s challenge, so the point is the sequence itself.
    pub fn point(&self, challenges: &[F128]) -> Vec<F128> {
        match self {
            Layout::Msb => challenges.iter().rev().copied().collect(),
            Layout::Lsb => challenges.to_vec(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Layout;

    #[test]
    fn bound_indices_walk_opposite_directions() {
        let n = 4;
        let msb: Vec<usize> = (0..n).map(|r| Layout::Msb.bound_index(n, r)).collect();
        let lsb: Vec<usize> = (0..n).map(|r| Layout::Lsb.bound_index(n, r)).collect();
        assert_eq!(msb, vec![3, 2, 1, 0]);
        assert_eq!(lsb, vec![0, 1, 2, 3]);
    }
}
