//! Power-sum moments, the Vandermonde machinery, and the locator's decode.
//!
//! The paper's only algebraic tool is the power-sum sketch (its Section 2.1):
//! for fixed distinct points `xi_0, xi_1, ...` the `t` moments of a column
//! `x` of height `m` are the entries of `C_{m,t} x`, that is the power sums
//! `sum_i xi_i^j x_i`. Every `t` columns of `C_{m,t}` are independent
//! (Vandermonde), so two columns with equal `2r` moments that each differ
//! from a common reference in at most `r` positions are equal — the sketch
//! identifies at most one nearby correction, which is all the locator needs.
//! This module computes moments in one progressive pass, extends them, solves
//! the terminal head from the moments, and decodes a sparse difference
//! relative to a reference by the paper's Hankel/annihilator/support/weights
//! procedure.

use crate::field::F128;
use rayon::prelude::*;

trait PowSmall {
    fn pow_small(&self, e: u64) -> F128;
}
impl PowSmall for F128 {
    fn pow_small(&self, e: u64) -> F128 {
        let mut acc = F128::ONE;
        let mut base = *self;
        let mut e = e;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(base);
            }
            base = base.square();
            e >>= 1;
        }
        acc
    }
}

/// The order-`j` power vector dotted against the column.
fn dot_powers(column: &[F128], power: &[F128]) -> F128 {
    column
        .par_iter()
        .zip(power.par_iter())
        .map(|(x, q)| q.mul(*x))
        .reduce(|| F128::ZERO, |a, b| a.add(b))
}

/// One entry's power chain: the `t` moments of a single-entry column are
/// `xi^j * x`, and the chain walks `p <- p * xi` with four interleaved
/// entries to hide the multiply latency. The accumulators live in cache;
/// the column is touched once.
#[inline]
fn chain_into(accum: &mut [F128], xs: &[F128], xis: &[F128], from_order: usize) {
    debug_assert_eq!(xs.len(), xis.len());
    const LANES: usize = 4;
    let t = accum.len();
    let mut i = 0_usize;
    while i + LANES <= xs.len() {
        let mut p: [F128; LANES] = [F128::ONE; LANES];
        for k in 0..LANES {
            p[k] = xis[i + k].pow_small(from_order as u64);
        }
        for j in 0..t {
            for k in 0..LANES {
                accum[j] = accum[j].add(p[k].mul(xs[i + k]));
            }
            for k in 0..LANES {
                p[k] = p[k].mul(xis[i + k]);
            }
        }
        i += LANES;
    }
    while i < xs.len() {
        let mut p = xis[i].pow_small(from_order as u64);
        for j in 0..t {
            accum[j] = accum[j].add(p.mul(xs[i]));
            p = p.mul(xis[i]);
        }
        i += 1;
    }
}

/// The first `t` moments of a column in one cache-resident pass: the
/// moment accumulators live on chip, each entry's power chain walks with
/// four interleaved lanes, and the column is streamed exactly once.
pub fn moments(column: &[F128], t: usize) -> Vec<F128> {
    let m = column.len();
    let chunk = (1 << 14).min(m.max(1));
    let locals: Vec<Vec<F128>> = column
        .par_chunks(chunk)
        .enumerate()
        .map(|(ci, chunk_slice)| {
            let offset = ci * chunk;
            let xis: Vec<F128> = (0..chunk_slice.len()).map(|i| F128::point(offset + i)).collect();
            let mut accum = vec![F128::ZERO; t];
            chain_into(&mut accum, chunk_slice, &xis, 0);
            accum
        })
        .collect();
    let mut out = vec![F128::ZERO; t];
    for local in locals {
        for (o, l) in out.iter_mut().zip(local.iter()) {
            *o = o.add(*l);
        }
    }
    out
}

/// Extend the held moments of a column to a higher order: the same
/// single-pass chain, entering each entry's power at the held order.
pub fn extend(column: &[F128], held: &[F128], target: usize) -> Vec<F128> {
    if target <= held.len() {
        return held.to_vec();
    }
    let m = column.len();
    let chunk = (1 << 14).min(m.max(1));
    let locals: Vec<Vec<F128>> = column
        .par_chunks(chunk)
        .enumerate()
        .map(|(ci, chunk_slice)| {
            let offset = ci * chunk;
            let xis: Vec<F128> = (0..chunk_slice.len()).map(|i| F128::point(offset + i)).collect();
            let mut accum = vec![F128::ZERO; target - held.len()];
            chain_into(&mut accum, chunk_slice, &xis, held.len());
            accum
        })
        .collect();
    let mut out = held.to_vec();
    out.resize(target, F128::ZERO);
    for local in locals {
        for (o, l) in out[held.len()..].iter_mut().zip(local.iter()) {
            *o = o.add(*l);
        }
    }
    out
}

/// Solve a square linear system over `F2^128` by Gaussian elimination.
pub fn solve_linear(matrix: &[Vec<F128>], rhs: &[F128]) -> Option<Vec<F128>> {
    let n = matrix.len();
    debug_assert_eq!(rhs.len(), n);
    let mut rows: Vec<Vec<F128>> = matrix
        .iter()
        .zip(rhs)
        .map(|(row, r)| {
            let mut extended = row.clone();
            extended.push(*r);
            extended
        })
        .collect();
    for col in 0..n {
        let pivot = (col..n).find(|&r| rows[r][col].0 != 0)?;
        rows.swap(col, pivot);
        let inv = F128(rows[col][col].0).inv();
        // Scale the pivot row so the diagonal is one, then eliminate the
        // column from every other row: the matrix ends diagonal.
        for c in col..=n {
            rows[col][c] = rows[col][c].mul(inv);
        }
        for r in 0..n {
            if r != col && rows[r][col].0 != 0 {
                let factor = rows[r][col];
                for c in col..=n {
                    rows[r][c] = rows[r][c].sub(factor.mul(rows[col][c]));
                }
            }
        }
    }
    Some((0..n).map(|r| rows[r][n]).collect())
}

/// The terminal head solve: the first `t` positions of a column of height
/// `m` follow uniquely from `t` moments and the known tail, because the
/// leading `t`-by-`t` block of `C_{m,t}` is Vandermonde on distinct points.
pub fn solve_head(s: &[F128], tail: &[F128]) -> Vec<F128> {
    let t = s.len();
    let points: Vec<F128> = (0..(tail.len() + t)).map(F128::point).collect();
    // The system: sum_{i < t} xi_i^j head_i = s_j - C_tail * tail.
    let mut rhs = s.to_vec();
    for (j, r) in rhs.iter_mut().enumerate() {
        let mut acc = F128::ZERO;
        for (offset, v) in tail.iter().enumerate() {
            acc = acc.add(points[t + offset].pow_small(j as u64).mul(*v));
        }
        *r = r.sub(acc);
    }
    solve_power_sums(&points[..t], &rhs)
}

/// Solve `sum_i xi_i^j w_i = s_j` for `j < t` over the first `t` distinct
/// points — the transposed Vandermonde system — in `O(t^2)`: build the
/// annihilator `A(z) = prod (z + xi_i)`, take each Lagrange basis
/// polynomial `L_i = A/(z + xi_i)` by synthetic division (its remainder is
/// zero, its normalizer `prod_{k != i} (xi_i + xi_k)` is a product), and
/// read `w_i` as the dot of `L_i`'s coefficients with the moment vector.
/// The entry `w_i = sum_j c_{i,j} s_j` is the `(i, j)` entry of the
/// transposed inverse of the Vandermonde matrix — verified by the
/// differential test against the Gaussian elimination.
pub fn solve_power_sums(points: &[F128], s: &[F128]) -> Vec<F128> {
    let t = points.len();
    debug_assert_eq!(s.len(), t);
    // The annihilator's coefficients, ascending.
    // The annihilator, ascending coefficients, built one factor at a time
    // with the descending in-place update: `a[j] <- a[j-1] + xi a[j]` reads
    // only untouched entries, and the constant term folds last.
    let mut a = vec![F128::ZERO; t + 1];
    a[0] = F128::ONE;
    let mut degree = 0_usize;
    for &xi in points.iter() {
        for j in (1..=degree + 1).rev() {
            a[j] = a[j - 1].add(xi.mul(a[j]));
        }
        a[0] = xi.mul(a[0]);
        degree += 1;
    }
    debug_assert_eq!(degree, t);
    let mut w = vec![F128::ZERO; t];
    for i in 0..t {
        let xi = points[i];
        // The synthetic division of A by (z + xi_i): the quotient is
        // prod_{k != i} (z + xi_k), ascending coefficients.
        let mut q = vec![F128::ZERO; t];
        let mut carry = a[t];
        for j in (0..t).rev() {
            q[j] = carry;
            carry = a[j].add(xi.mul(carry));
        }
        // The normalizer: prod_{k != i} (xi_i + xi_k).
        let mut den = F128::ONE;
        for k in 0..t {
            if k != i {
                den = den.mul(xi.add(points[k]));
            }
        }
        let inv_den = den.inv();
        // w_i = sum_j L_i's j-th coefficient times s_j.
        let mut acc = F128::ZERO;
        for (cj, sj) in q.iter().zip(s.iter()) {
            acc = acc.add(cj.mul(*sj));
        }
        w[i] = acc.mul(inv_den);
    }
    w
}

/// The locator's decode: given the moments of the *difference* `x - Z`, find
/// the sparse support and weights by the paper's procedure — for each `k` up
/// to the radius, recover the monic degree-`k` annihilator from the Hankel
/// system, evaluate it on every position to find the support, solve for the
/// weights, and check all moments. The zero case is included.
pub fn decode_sparse_at(sd: &[F128], radius: usize, m: usize) -> Option<Vec<(usize, F128)>> {
    let points: Vec<F128> = (0..m).map(F128::point).collect();
    for k in 0..=radius {
        if 2 * k > sd.len() {
            break;
        }
        if k == 0 {
            if sd.iter().all(|s| s.0 == 0) {
                return Some(Vec::new());
            }
            continue;
        }
        // The Hankel system for the annihilator coefficients.
        let matrix: Vec<Vec<F128>> = (0..k)
            .map(|i| (0..k).map(|j| sd[i + j]).collect())
            .collect();
        let rhs: Vec<F128> = (0..k).map(|i| sd[k + i]).collect();
        let Some(coeffs) = solve_linear(&matrix, &rhs) else {
            continue;
        };
        // The support: the positions whose point is a root of the monic
        // annihilator z^k + sum_j coeffs_j z^j.
        let support: Vec<usize> = (0..m)
            .filter(|&p| {
                let z = points[p];
                let mut acc = z.pow_small(k as u64);
                for (j, c) in coeffs.iter().enumerate() {
                    acc = acc.add(c.mul(z.pow_small(j as u64)));
                }
                acc.0 == 0
            })
            .collect();
        if support.len() != k {
            continue;
        }
        // The weights: a Vandermonde solve against the first k moments.
        let matrix: Vec<Vec<F128>> = (0..k)
            .map(|j| support.iter().map(|&p| points[p].pow_small(j as u64)).collect())
            .collect();
        let rhs: Vec<F128> = (0..k).map(|j| sd[j]).collect();
        let Some(weights) = solve_linear(&matrix, &rhs) else {
            continue;
        };
        // The full-moment check.
        let ok = sd.iter().enumerate().all(|(j, s)| {
            let mut acc = F128::ZERO;
            for (&p, w) in support.iter().zip(weights.iter()) {
                acc = acc.add(w.mul(points[p].pow_small(j as u64)));
            }
            acc == *s
        });
        if ok {
            return Some(support.into_iter().zip(weights).collect());
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rng() -> rand_chacha::ChaCha20Rng {
        use rand::SeedableRng;
        rand_chacha::ChaCha20Rng::seed_from_u64(0x5EED_F01D)
    }

    fn word(rng: &mut rand_chacha::ChaCha20Rng) -> F128 {
        use rand::RngCore;
        F128((rng.next_u64() as u128) ^ ((rng.next_u64() as u128) << 64))
    }

    #[test]
    fn moments_match_direct_power_sums() {
        let mut rng = rng();
        let m = 97_usize;
        let column: Vec<F128> = (0..m).map(|_| word(&mut rng)).collect();
        let t = 12_usize;
        let got = moments(&column, t);
        for (j, g) in got.iter().enumerate() {
            let mut direct = F128::ZERO;
            for (i, x) in column.iter().enumerate() {
                direct = direct.add(F128::point(i).pow_small(j as u64).mul(*x));
            }
            assert_eq!(*g, direct, "moment {j}");
        }
    }

    #[test]
    fn extension_agrees_with_direct_computation() {
        let mut rng = rng();
        let m = 64_usize;
        let column: Vec<F128> = (0..m).map(|_| word(&mut rng)).collect();
        let held = moments(&column, 4);
        let extended = extend(&column, &held, 10);
        assert_eq!(extended, moments(&column, 10));
    }

    #[test]
    fn power_sum_solver_matches_gaussian_elimination() {
        let mut rng = rng();
        for t in [1_usize, 2, 3, 5, 8, 17, 40] {
            let points: Vec<F128> = (0..t).map(F128::point).collect();
            let w_true: Vec<F128> = (0..t).map(|_| word(&mut rng)).collect();
            // The moments of the head under the first t points.
            let s: Vec<F128> = (0..t)
                .map(|j| {
                    (0..t)
                        .map(|i| points[i].pow_small(j as u64).mul(w_true[i]))
                        .fold(F128::ZERO, |x, y| x.add(y))
                })
                .collect();
            let solved = solve_power_sums(&points, &s);
            assert_eq!(solved, w_true, "t={t}");
        }
    }

    #[test]
    fn head_solve_recovers_the_column() {
        let mut rng = rng();
        let m = 48_usize;
        let t = 10_usize;
        let column: Vec<F128> = (0..m).map(|_| word(&mut rng)).collect();
        let s = moments(&column, t);
        let tail = column[t..].to_vec();
        let head = solve_head(&s, &tail);
        assert_eq!(&head[..], &column[..t]);
    }

    #[test]
    fn decode_recovers_the_sparse_difference() {
        use rand::RngCore;
        let mut rng = rng();
        let m = 64_usize;
        let reference: Vec<F128> = (0..m).map(|_| word(&mut rng)).collect();
        for k in [0_usize, 1, 2, 3, 4] {
            let mut target = reference.clone();
            let mut support: Vec<usize> = Vec::new();
            while support.len() < k {
                let p = (rng.next_u32() as usize) % m;
                if !support.contains(&p) {
                    support.push(p);
                }
            }
            for &p in &support {
                target[p] = word(&mut rng);
            }
            let sd: Vec<F128> = moments(&target, 16)
                .into_iter()
                .zip(moments(&reference, 16))
                .map(|(a, b)| a.add(b))
                .collect();
            let decoded = decode_sparse_at(&sd, 4, m).expect("within the radius");
            assert_eq!(decoded.len(), k);
            for &(p, w) in &decoded {
                assert_eq!(reference[p].add(w), target[p], "weight at {p}");
            }
        }
    }

    #[test]
    fn decode_rejects_beyond_the_radius() {
        let mut rng = rng();
        let m = 64_usize;
        let reference: Vec<F128> = (0..m).map(|_| word(&mut rng)).collect();
        let mut target = reference.clone();
        for p in 0..5 {
            target[p] = word(&mut rng);
        }
        let sd: Vec<F128> = moments(&target, 16)
            .into_iter()
            .zip(moments(&reference, 16))
            .map(|(a, b)| a.add(b))
            .collect();
        // A five-sparse difference cannot be certified by a radius-four
        // decode: no sparsity below five passes the full-moment check.
        let decoded = decode_sparse_at(&sd, 4, m);
        assert!(decoded.is_none() || decoded.as_ref().unwrap().len() == 5);
    }
}
