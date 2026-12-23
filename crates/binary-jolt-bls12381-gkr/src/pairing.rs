//! The ate pairing walk of the EIP-2537 pairing check: the G2 curve
//! `y² = x³ + 4(1 + u)` over `Fp2` untwisted into `E(Fp12)` through `w⁻²`/`w⁻³`, the
//! Miller loop over the parameter's bits, and the final exponentiation `(p¹² - 1)/r`
//! as a square-and-multiply over the walk's own field multiplications.
//!
//! Every field multiplication of the walk — tower level by tower level, the inversions
//! included, each an exponentiation — is a [`StepTrace`] record; the point arithmetic
//! and the line evaluations are wiring over the tower's additions and subtractions.

use super::fp::{StepTrace, field_add, field_inv, field_mul, field_neg, field_sqr};
use super::fp2::{self, Fp2};
use super::fp6::{self, Fp12, Fp6};

/// The BLS12-381 parameter `z = -0xd201000000010000`, the Miller loop's bit string in
/// `|z|`: `r = z⁴ - z² + 1`, so the loop runs `|z| - 1` doublings.
pub const Z_BITS: u64 = 0xd201_0000_0001_0000;

/// The `E(Fp)` curve's `B`, `y² = x³ + 4`.
pub const B: u32 = 4;

/// The G2 curve's `B'`, `y² = x³ + 4ξ` over `Fp2`.
pub const B2: Fp2 = {
    let mut b2: Fp2 = [[0; 12], [0; 12]];
    b2[0][0] = 4;
    b2[1][0] = 4;
    b2
};

/// One `E(Fp12)` point, affine: the coordinates are full `Fp12` elements.
#[derive(Clone, Copy, Debug)]
pub struct Point {
    /// The `x` coordinate.
    pub x: Fp12,
    /// The `y` coordinate.
    pub y: Fp12,
}

impl Point {
    /// The point's coordinates, for embedding and arithmetic.
    pub fn as_tuple(&self) -> (&Fp12, &Fp12) {
        (&self.x, &self.y)
    }
}

/// The untwist `ψ⁻¹(x, y) = (x·w⁻², y·w⁻³)` of a G2 point into `E(Fp12)`: with
/// `w⁻² = v²/ξ` and `w⁻³ = vw/ξ`, both scalings by the single `Fp2` inversion of `ξ`.
pub fn untwist(q: (&Fp2, &Fp2), records: &mut Vec<StepTrace>) -> Point {
    // ξ⁻¹, once: the Fp2 inversion through the norm.
    let xi_inv = fp2_invert(&fp2::XI, records);
    // x' = x·ξ⁻¹ on the monomial v²: c0 = [0, 0, x·ξ⁻¹].
    let x_scaled = fp2::mul(q.0, &xi_inv, records);
    let x = [[Fp2::default(), Fp2::default(), x_scaled], Fp6::default()];
    // y' = y·ξ⁻¹ on the monomial vw: c1 = [0, y·ξ⁻¹, 0].
    let y_scaled = fp2::mul(q.1, &xi_inv, records);
    let y = [Fp6::default(), [Fp2::default(), y_scaled, Fp2::default()]];
    Point { x, y }
}

/// The `E(Fp)` point `(x, y)` lifted into `E(Fp12)`: the base field's own embedding.
pub fn lift(p: (&super::fp::Field, &super::fp::Field)) -> Point {
    let mut x_sextic: Fp6 = [Fp2::default(), Fp2::default(), Fp2::default()];
    x_sextic[0][0] = *p.0;
    let mut y_sextic: Fp6 = [Fp2::default(), Fp2::default(), Fp2::default()];
    y_sextic[0][0] = *p.1;
    Point {
        x: [x_sextic, Fp6::default()],
        y: [y_sextic, Fp6::default()],
    }
}

/// The `Fp2` inversion `(a0 + a1u)⁻¹ = (a0 - a1u)/(a0² + a1²)`, the norm a base-field
/// inversion and two multiplications.
pub fn fp2_invert(a: &Fp2, records: &mut Vec<StepTrace>) -> Fp2 {
    // norm = a0² + a1², two base-field squarings.
    let (n0, record) = field_sqr(&a[0]);
    records.push(record);
    let (n1, record) = field_sqr(&a[1]);
    records.push(record);
    let norm = field_add(&n0, &n1);
    // 1/norm, the base-field inversion.
    let (inv, walk) = field_inv(&norm);
    records.extend(walk);
    // (a0 - a1u)·inv, two scalings.
    let conjugate = [a[0], field_neg(&a[1])];
    let (c0, record) = field_mul(&conjugate[0], &inv);
    records.push(record);
    let (c1, record) = field_mul(&conjugate[1], &inv);
    records.push(record);
    [c0, c1]
}

/// The `Fp6` inversion through the norm: `N = a0³ + ξa1³ + ξ²a2³ - 3ξ·a0a1a2` and
/// `a⁻¹ = ((a0² - ξa1a2) + (ξa2² - a0a1)v + (a1² - a0a2)v²) / N`.
pub fn fp6_invert(a: &Fp6, records: &mut Vec<StepTrace>) -> Fp6 {
    // The products of the terms, for the norm and the conjugate's coefficients.
    let mut terms = [[Fp2::default(); 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            terms[i][j] = fp2::mul(&a[i], &a[j], records);
        }
    }
    let a0_cube = fp2::mul(&a[0], &terms[0][0], records);
    let a1_cube = fp2::mul(&a[1], &terms[1][1], records);
    let a2_cube = fp2::mul(&a[2], &terms[2][2], records);
    // 3ξ·a0a1a2.
    let product = fp2::mul(&terms[0][1], &a[2], records);
    let triple = fp2::add(&product, &product);
    let triple_xi = fp2::mul_by_xi(&fp2::add(&triple, &product));
    // N = a0³ + ξ(a1³ + ξ·a2³) - 3ξ a0a1a2 — assembled with additions.
    let xi_a1_cube = fp2::mul_by_xi(&a1_cube);
    let xi_a2_cube = fp2::mul_by_xi(&fp2::mul_by_xi(&a2_cube));
    let norm = fp2::sub(
        &fp2::add(&fp2::add(&a0_cube, &xi_a1_cube), &xi_a2_cube),
        &triple_xi,
    );
    let inv = fp2_invert(&norm, records);
    // The conjugate's coefficients, scaled by the inverse norm.
    let c0 = fp2::sub(&terms[0][0], &fp2::mul_by_xi(&terms[1][2]));
    let c1 = fp2::sub(&fp2::mul_by_xi(&terms[2][2]), &terms[0][1]);
    let c2 = fp2::sub(&terms[1][1], &terms[0][2]);
    [
        fp2::mul(&c0, &inv, records),
        fp2::mul(&c1, &inv, records),
        fp2::mul(&c2, &inv, records),
    ]
}

/// The `Fp12` inversion through the norm: `(a0 + a1w)⁻¹ = (a0 - a1w)/(a0² - v·a1²)`.
pub fn fp12_invert(a: &Fp12, records: &mut Vec<StepTrace>) -> Fp12 {
    let a0_sq = fp6::fp6_mul(&a[0], &a[0], records);
    let a1_sq = fp6::fp6_mul(&a[1], &a[1], records);
    let norm = fp6::fp6_sub(&a0_sq, &fp6::fp6_mul_by_v(&a1_sq));
    let inv = fp6_invert(&norm, records);
    let c0 = fp6::fp6_mul(&a[0], &inv, records);
    let c1 = fp6::fp6_neg(&fp6::fp6_mul(&a[1], &inv, records));
    [c0, c1]
}

/// The `Fp12` division `a / b`.
pub fn fp12_div(a: &Fp12, b: &Fp12, records: &mut Vec<StepTrace>) -> Fp12 {
    let inv = fp12_invert(b, records);
    fp6::fp12_mul(a, &inv, records)
}

/// The point doubling on `E(Fp12)`: `y² = x³ + B` with `B = 4` lifted, the slope
/// `λ = 3x²/2y` one division, the doubled point and the slope returned for the line.
pub fn double(p: &Point, records: &mut Vec<StepTrace>) -> (Point, Fp12) {
    // x² and 3x².
    let x_sq = fp6::fp12_mul(&p.x, &p.x, records);
    let three_x_sq = {
        let doubled = fp6::fp12_add(&x_sq, &x_sq);
        fp6::fp12_add(&doubled, &x_sq)
    };
    // 2y.
    let two_y = fp6::fp12_add(&p.y, &p.y);
    let slope = fp12_div(&three_x_sq, &two_y, records);
    // x' = λ² - 2x.
    let slope_sq = fp6::fp12_mul(&slope, &slope, records);
    let two_x = fp6::fp12_add(&p.x, &p.x);
    let x = fp6::fp12_sub(&slope_sq, &two_x);
    // y' = λ(x - x') - y.
    let diff = fp6::fp12_sub(&p.x, &x);
    let y = fp6::fp12_sub(&fp6::fp12_mul(&slope, &diff, records), &p.y);
    (Point { x, y }, slope)
}

/// The point addition `p + q` on `E(Fp12)`: the slope `λ = (yq - yp)/(xq - xp)`, the
/// summed point and the slope returned for the line.
pub fn add(p: &Point, q: &Point, records: &mut Vec<StepTrace>) -> (Point, Fp12) {
    let dx = fp6::fp12_sub(&q.x, &p.x);
    let dy = fp6::fp12_sub(&q.y, &p.y);
    let slope = fp12_div(&dy, &dx, records);
    let slope_sq = fp6::fp12_mul(&slope, &slope, records);
    let x = fp6::fp12_sub(&fp6::fp12_sub(&slope_sq, &p.x), &q.x);
    let diff = fp6::fp12_sub(&p.x, &x);
    let y = fp6::fp12_sub(&fp6::fp12_mul(&slope, &diff, records), &p.y);
    (Point { x, y }, slope)
}

/// The line through `p` with `slope` evaluated at `q`:
/// `(yq - yp) - λ(xq - xp)`, the Miller loop's factor.
pub fn line(p: &Point, slope: &Fp12, q: &Point, records: &mut Vec<StepTrace>) -> Fp12 {
    let dx = fp6::fp12_sub(&q.x, &p.x);
    let lambda_dx = fp6::fp12_mul(slope, &dx, records);
    fp6::fp12_sub(&fp6::fp12_sub(&q.y, &p.y), &lambda_dx)
}

/// The Miller loop `f_{|z|, ψ(Q)}(P)` of the ate pairing: the bits of `|z|` walked
/// from the second highest, one doubling and one conditional addition per bit, every
/// line one factor. Returns the accumulator and the walk's records.
pub fn miller_loop(
    q: (&Fp2, &Fp2),
    p: (&super::fp::Field, &super::fp::Field),
) -> (Fp12, Vec<StepTrace>) {
    let mut records = Vec::new();
    let q_lifted = untwist(q, &mut records);
    let p_lifted = lift(p);
    // f = 1.
    let mut f = one();
    let mut t = q_lifted;
    let bits = 64 - Z_BITS.leading_zeros();
    for k in (0..bits - 1).rev() {
        let (doubled, slope) = double(&t, &mut records);
        let l = line(&t, &slope, &p_lifted, &mut records);
        let f_sq = fp6::fp12_mul(&f, &f, &mut records);
        f = fp6::fp12_mul(&f_sq, &l, &mut records);
        t = doubled;
        if (Z_BITS >> k) & 1 == 1 {
            let (summed, slope) = add(&t, &q_lifted, &mut records);
            let l = line(&t, &slope, &p_lifted, &mut records);
            f = fp6::fp12_mul(&f, &l, &mut records);
            t = summed;
        }
    }
    // The parameter's sign: `z < 0`, so the loop's `|z|`-fold accumulation conjugates.
    f = fp6::fp12_conjugate(&f);
    (f, records)
}

/// The final exponentiation `f^((p¹² - 1)/r)`: the square-and-multiply over the
/// exponent's bits, every squaring and every multiplication a record.
pub fn final_exp(f: &Fp12, exponent: &[u32]) -> (Fp12, Vec<StepTrace>) {
    let mut records = Vec::new();
    let top = exponent
        .iter()
        .rposition(|&w| w != 0)
        .map_or(0, |k| 32 * k + 32 - exponent[k].leading_zeros() as usize);
    let mut acc = one();
    for k in (0..top).rev() {
        let squared = fp6::fp12_mul(&acc, &acc, &mut records);
        acc = squared;
        let word = exponent.get(k / 32).copied().unwrap_or(0);
        if (word >> (k % 32)) & 1 == 1 {
            acc = fp6::fp12_mul(&acc, f, &mut records);
        }
    }
    (acc, records)
}

/// The multiplicative one of `Fp12`.
pub fn one() -> Fp12 {
    let mut one: Fp12 = [Fp6::default(), Fp6::default()];
    one[0][0][0][0] = 1;
    one
}
