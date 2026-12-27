//! The public layout of the residual zero-check: the tables over the
//! flattened product pairs, the row weights, the residual cells and the
//! weights of the mask cells in `U`. Points are least-significant bit first,
//! and variable `j` of the text is coordinate `j − 1` here.

use crate::rows::{Counter, RowError};
use jolt_field::F128;
use jolt_zk::masking::{AffineRow, ProductRow};

/// The uniform individual degree `d` of the residual sum-check.
pub const DEGREE: usize = 4;

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a panic is how a test fails"
)]
mod tests;

const ONE: F128 = F128::from_raw(1);

/// `k = ceil(log2(max(4, n)))` for `n` pairs.
pub fn variables(pairs: usize) -> usize {
    ceil_log2(pairs.max(4))
}

/// The length `ceil(log2(max(1, N)))` of the row point `τ` for `N` rows.
pub fn row_variables(rows: usize) -> usize {
    ceil_log2(rows.max(1))
}

fn ceil_log2(n: usize) -> usize {
    n.saturating_sub(1).bit_width() as usize
}

/// The residual cells after the first `base` private coordinates: the mask
/// cells `σ_{i,e}` in increasing `i`, then `e`, then `ξ_A`, `ξ_B` and `π_C`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cells {
    pub base: usize,
    pub k: usize,
}

impl Cells {
    pub fn masks(self) -> usize {
        DEGREE * (self.k + 1)
    }

    pub fn mask(self, i: usize, e: usize) -> usize {
        self.base + i * DEGREE + e
    }

    pub fn cover_a(self) -> usize {
        self.base + self.masks()
    }

    pub fn cover_b(self) -> usize {
        self.cover_a() + 1
    }

    pub fn target(self) -> usize {
        self.cover_a() + 2
    }

    /// The residual cell count `R = d(k + 1) + 3`.
    pub fn count(self) -> usize {
        self.masks() + 3
    }
}

/// `eq(point, x)` for every `x` of the cube over `point`.
pub fn eq_table(point: &[F128]) -> Vec<F128> {
    point.iter().fold(vec![ONE], |table, &r| {
        let low = table.iter().map(|&w| w * (ONE + r));
        low.chain(table.iter().map(|&w| w * r)).collect()
    })
}

/// The tables `W`, `A`, `B`, `C` over the pairs of `rows`, in row order and
/// then pair order, zero-filled to `2^k`. `W` holds `eq(τ, i)` for every pair
/// of row `i`; `C` holds the row target at its first pair and zero elsewhere.
/// `τ` must have [`row_variables`] coordinates.
pub struct Tables<V> {
    pub w: Vec<F128>,
    pub a: Vec<V>,
    pub b: Vec<V>,
    pub c: Vec<V>,
}

impl<V: Clone> Tables<V> {
    pub fn new<E: From<RowError>>(
        rows: &[ProductRow<F128>],
        tau: &[F128],
        zero: V,
        mut value: impl FnMut(&AffineRow<F128>) -> Result<V, E>,
    ) -> Result<Self, E> {
        let planned = row_variables(rows.len());
        if tau.len() != planned {
            return Err(RowError::Count {
                counter: Counter::Point,
                planned,
                recorded: tau.len(),
            }
            .into());
        }
        let weights = eq_table(tau);
        let mut tables = Self {
            w: Vec::new(),
            a: Vec::new(),
            b: Vec::new(),
            c: Vec::new(),
        };
        for (row, weight) in rows.iter().zip(weights) {
            for (j, pair) in row.pairs().enumerate() {
                tables.w.push(weight);
                tables.a.push(value(&pair.x.form())?);
                tables.b.push(value(&pair.y)?);
                tables.c.push(match j {
                    0 => value(&row.z)?,
                    _ => zero.clone(),
                });
            }
        }
        let size = 1 << variables(tables.w.len());
        tables.w.resize(size, F128::default());
        for table in [&mut tables.a, &mut tables.b, &mut tables.c] {
            table.resize(size, zero.clone());
        }
        Ok(tables)
    }
}

/// The term of `σ_{i,e}` in `U` as a polynomial in coordinate `prefix.len()`,
/// with the earlier coordinates bound to `prefix` and the later ones summed
/// over `{0,1}`; with a full `prefix`, its value in coefficient zero.
pub fn mask_term(i: usize, e: usize, k: usize, prefix: &[F128]) -> [F128; DEGREE + 1] {
    let mut out = [F128::default(); DEGREE + 1];
    let peaks: Vec<Option<usize>> = match e {
        0 => vec![None],
        _ => (0..k).map(Some).collect(),
    };
    for peak in peaks {
        let exponent = |m: usize| usize::from(m >= i) + if peak == Some(m) { e } else { 0 };
        // In characteristic two `0^a + 1^a` is one for `a > 0` and zero for `a = 0`.
        if (prefix.len() + 1..k).any(|m| exponent(m) == 0) {
            continue;
        }
        let bound: F128 = prefix
            .iter()
            .enumerate()
            .map(|(m, &x)| (0..exponent(m)).map(|_| x).product::<F128>())
            .product();
        let degree = if prefix.len() < k {
            exponent(prefix.len())
        } else {
            0
        };
        if let Some(slot) = out.get_mut(degree) {
            *slot += bound;
        }
    }
    out
}
