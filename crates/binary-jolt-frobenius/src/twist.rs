//! BinaryTwist: the multilinear diagonal twist of the packed view.
//!
//! The twist of one challenge `β` over a cube of `vars` coordinates is the
//! multilinear function
//!
//! ```text
//!     tw_β(x) = Π_j (1 + x_j · (β^{2^j} + 1))
//! ```
//!
//! whose diagonal entries are the Frobenius orbit: on the Boolean cube,
//! `tw_β(x) = β^{idx(x)}` — the power of `β` at the index — because
//! `β^{2^j}` is the `j`-th Frobenius power of `β` and the product picks
//! exactly the orbit's cells the index's bits select. The extension is
//! multilinear, so [`twist_table`] builds it exactly as the equality table
//! of a point does, with the orbit in place of the point, and both sides
//! can evaluate it at any point of the cube.
//!
//! The twist is the fold's diagonal selector family: the fold of the dual
//! SIMD flavors keys its Frobenius powers through one challenge's orbit —
//! the diagonal the caller binds its word-level view's folded claims
//! against — and the shouted fold in [`crate::shout`] states the exact
//! account. The tests pin the orbit's exactness against direct power
//! computation on random indices.

use crate::frobenius::frobenius;
use crate::F128;

/// The twist table of `beta` over a cube of `vars` coordinates: the table
/// of `beta^{idx}`, least significant coordinate first, built by the
/// Frobenius orbit exactly as the equality table of a point is built — the
/// low branch of coordinate `j` carries the unit, the high branch the
/// orbit's `j`-th power.
#[must_use]
pub fn twist_table(beta: &F128, vars: usize) -> Vec<F128> {
    let one = F128::from_raw(1);
    let mut table = vec![one];
    for j in 0..vars {
        let power = frobenius(*beta, j);
        let mut next = Vec::with_capacity(2 * table.len());
        for t in &table {
            next.push(*t);
        }
        for t in &table {
            next.push(*t * power);
        }
        table = next;
    }
    table
}

/// The twist evaluated at one Boolean index: `beta^{idx}`.
#[must_use]
pub fn twist_at(beta: &F128, index: usize) -> F128 {
    let one = F128::from_raw(1);
    let mut value = one;
    for j in 0..u32::BITS as usize {
        if (index >> j) & 1 == 1 {
            value *= frobenius(*beta, j);
        }
    }
    value
}
