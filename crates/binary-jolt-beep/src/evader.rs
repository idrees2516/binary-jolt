//! The multilinear evader of the BEEP round: `m` points, the two halves'
//! answers, and the eq tensors that carry them.

use crate::F128;

/// The eq tensor of a point over `{0,1}^log_len`, least significant
/// coordinate first: `eq(z)[q] = prod_j (z_j == q_j)`, the indicator of the
/// vertex `q` under the point `z`.
///
/// Built by the doubling recurrence `eq_k = eq_{k-1} ⊗ [1 + z_k, z_k]`
/// — one product per entry, `O(2^log_len)` in all — instead of one
/// product per entry per coordinate.
///
/// In characteristic two `(1 - z_j)` is `1 + z_j`, so the per-coordinate
/// factor of vertex bit `b` is `b ? z_j : 1 + z_j`.
#[must_use]
pub fn eq_table(point: &[F128], log_len: usize) -> Vec<F128> {
    let mut table = vec![one(); 1];
    for &z in point.iter().take(log_len) {
        let not_z = one() + z;
        let mut doubled = Vec::with_capacity(2 * table.len());
        for &w in &table {
            doubled.push(not_z * w);
        }
        for &w in &table {
            doubled.push(z * w);
        }
        table = doubled;
    }
    table
}

/// The eq weight of one vertex `q` under the point `z`.
#[must_use]
pub fn vertex_weight(point: &[F128], q: usize) -> F128 {
    let mut weight = one();
    for (j, &z) in point.iter().enumerate() {
        weight *= if (q >> j) & 1 == 1 { z } else { one() + z };
    }
    weight
}

/// The eq tensor of a point, in factored form: one `(z_j, 1 + z_j)` pair
/// per coordinate, the form the prover's single pass over the table
/// consumes lazily.
#[must_use]
pub fn eq_tensor(point: &[F128]) -> Vec<[F128; 2]> {
    point.iter().map(|&z| [z, one() + z]).collect()
}

/// The multilinear extension of a contiguous word slice at a point:
/// `<f, eq(z)>` with the coordinates least significant first.
#[must_use]
pub fn mle_at(f: &[F128], point: &[F128]) -> F128 {
    let eq = eq_table(point, f.len().trailing_zeros() as usize);
    f.iter().zip(eq).map(|(&x, w)| w * x).fold(zero(), |a, b| a + b)
}

/// The DEEP answers of one fold round: `b_{i,g} = <f_g, eq(z_i)>` for every
/// point and both halves, flattened `b_{1,0}, b_{1,1}, b_{2,0}, …`.
///
/// `f` is the round's whole table; the halves are its interleaved even and
/// odd lanes, `f_g[q] = f[2q + g]`, and the points index the halves'
/// coordinates.
#[must_use]
pub fn deep_answers(f: &[F128], points: &[Vec<F128>]) -> Vec<F128> {
    let mut answers = Vec::with_capacity(2 * points.len());
    for point in points {
        answers.push(lane_mle(f, 0, point));
        answers.push(lane_mle(f, 1, point));
    }
    answers
}

/// `<f_lane, eq(z)>`: the multilinear extension of one lane of the table.
fn lane_mle(f: &[F128], lane: usize, point: &[F128]) -> F128 {
    let half = f.len() / 2;
    let eq = eq_table(point, half.trailing_zeros() as usize);
    let mut acc = zero();
    for q in 0..half {
        acc += eq[q] * f[2 * q + lane];
    }
    acc
}

fn zero() -> F128 {
    F128::from_raw(0)
}

fn one() -> F128 {
    F128::from_raw(1)
}
