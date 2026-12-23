//! The sextic extension `Fp6 = Fp2[v]/(v³ - ξ)` with `ξ = 1 + u`, and the duodecic
//! `Fp12 = Fp6[w]/(w² - v)`: the tower the ate pairing accumulates in.
//!
//! The sextic multiplication is schoolbook over six quadratic ones, the duodecic four
//! sextic ones plus the free scaling by `v`; every quadratic multiplication is three
//! [`StepTrace`] records, the additions and scalings are wiring.

use super::fp::StepTrace;
use super::fp2::{self, Fp2};

/// One `Fp6` element: `c0 + c1·v + c2·v²` with `v³ = ξ`.
pub type Fp6 = [Fp2; 3];

/// One `Fp12` element: `c0 + c1·w` with `w² = v`.
pub type Fp12 = [Fp6; 2];

/// The `Fp6` addition, componentwise.
pub fn fp6_add(a: &Fp6, b: &Fp6) -> Fp6 {
    [
        fp2::add(&a[0], &b[0]),
        fp2::add(&a[1], &b[1]),
        fp2::add(&a[2], &b[2]),
    ]
}

/// The `Fp6` negation, componentwise.
pub fn fp6_neg(a: &Fp6) -> Fp6 {
    [fp2::neg(&a[0]), fp2::neg(&a[1]), fp2::neg(&a[2])]
}

/// The `Fp6` subtraction `a - b`.
pub fn fp6_sub(a: &Fp6, b: &Fp6) -> Fp6 {
    fp6_add(a, &fp6_neg(b))
}

/// The `Fp6` multiplication, schoolbook over six quadratic ones:
/// `c0 = a0b0 + ξ(a1b2 + a2b1)`, `c1 = a0b1 + a1b0 + ξ(a2b2)`,
/// `c2 = a0b2 + a1b1 + a2b0`.
pub fn fp6_mul(a: &Fp6, b: &Fp6, records: &mut Vec<StepTrace>) -> Fp6 {
    let mut terms = [[Fp2::default(); 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            terms[i][j] = fp2::mul(&a[i], &b[j], records);
        }
    }
    [
        fp2::add(
            &terms[0][0],
            &fp2::mul_by_xi(&fp2::add(&terms[1][2], &terms[2][1])),
        ),
        fp2::add(
            &fp2::add(&terms[0][1], &terms[1][0]),
            &fp2::mul_by_xi(&terms[2][2]),
        ),
        fp2::add(&fp2::add(&terms[0][2], &terms[1][1]), &terms[2][0]),
    ]
}

/// The `Fp6` scaling by `v`: `(x0 + x1 v + x2 v²)·v = ξ·x2 + x0·v + x1·v²`.
pub fn fp6_mul_by_v(a: &Fp6) -> Fp6 {
    [fp2::mul_by_xi(&a[2]), a[0], a[1]]
}

/// The `Fp12` addition, componentwise.
pub fn fp12_add(a: &Fp12, b: &Fp12) -> Fp12 {
    [fp6_add(&a[0], &b[0]), fp6_add(&a[1], &b[1])]
}

/// The `Fp12` negation, componentwise.
pub fn fp12_neg(a: &Fp12) -> Fp12 {
    [fp6_neg(&a[0]), fp6_neg(&a[1])]
}

/// The `Fp12` subtraction `a - b`.
pub fn fp12_sub(a: &Fp12, b: &Fp12) -> Fp12 {
    fp12_add(a, &fp12_neg(b))
}

/// The `Fp12` multiplication `(a0 + a1 w)(b0 + b1 w) = a0b0 + a1b1·v + (a0b1 + a1b0) w`,
/// four sextic ones: the two products of the real part and the two of the `w` part.
pub fn fp12_mul(a: &Fp12, b: &Fp12, records: &mut Vec<StepTrace>) -> Fp12 {
    let t0 = fp6_mul(&a[0], &b[0], records);
    let t1 = fp6_mul(&a[1], &b[1], records);
    let c0 = fp6_add(&t0, &fp6_mul_by_v(&t1));
    let s0 = fp6_mul(&a[0], &b[1], records);
    let s1 = fp6_mul(&a[1], &b[0], records);
    [c0, fp6_add(&s0, &s1)]
}

/// The `Fp12` conjugation `c0 - c1·w` over the `w` coordinate, the Frobenius's seed.
pub fn fp12_conjugate(a: &Fp12) -> Fp12 {
    [a[0], fp6_neg(&a[1])]
}

#[cfg(test)]
mod tests {
    use super::*;

    // keep: (d) v³ = ξ and w² = v: the tower moduli bind
    #[test]
    fn the_tower_moduli_bind() {
        let mut v: Fp6 = [Fp2::default(), Fp2::default(), Fp2::default()];
        v[1][0][0] = 1;
        let mut records = Vec::new();
        let cube = fp6_mul(&fp6_mul(&v, &v, &mut records), &v, &mut records);
        assert_eq!(cube, [fp2::XI, Fp2::default(), Fp2::default()]);
        let mut w: Fp12 = [Fp6::default(), Fp6::default()];
        w[1][0][0][0] = 1;
        let square = fp12_mul(&w, &w, &mut records);
        // w² = v: the first sextic component's `v` coefficient is one, the rest zero.
        assert_eq!(square[0], v);
        assert_eq!(square[1], Fp6::default());
    }
}
