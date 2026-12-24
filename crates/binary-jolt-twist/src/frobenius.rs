//! The Frobenius folding algebra of `GF(2^128)`.
//!
//! The Frobenius automorphism `σ_k(x) = x^(2^k)` is a field automorphism
//! that fixes `GF(2)` pointwise. Over `GF(2^128)` the family
//! `(σ_k)_{0..128}` is the cyclic Galois group of the extension — `σ_1`
//! generates it, `σ_128` is the identity, `σ_j ∘ σ_k = σ_{(j+k) mod 128}` —
//! and every `σ_k` is GF(2)-linear *and* multiplicative:
//!
//! - `σ_k(a + b) = σ_k(a) + σ_k(b)` — the additive law is preserved, so
//!   `σ_k` is a 128×128 GF(2) matrix on the coordinate basis, and
//! - `σ_k(a·b) = σ_k(a)·σ_k(b)` — the multiplicative law is preserved, so
//!   a constraint folded through `σ_k` is the constraint of the folded
//!   witnesses.
//!
//! These are exact identities of the field, not assumptions; the module
//! tests each of them over deterministic pseudo-random elements. What the
//! identities give the folding schedules is the order fact: the automorphism
//! `σ_k` has order `128 / gcd(128, k)` in the group, so a lane placed on
//! the `σ_k`-orbit of a challenge stays on an orbit of that exact length,
//! and the packing lanes' powers never collide before the order says they
//! do.

use crate::F128;

/// `σ_k(x) = x^(2^k)`, by `k` squarings.
#[must_use]
pub fn twist_value(x: F128, k: u8) -> F128 {
    let mut acc = x;
    for _ in 0..k {
        acc = acc * acc;
    }
    acc
}

/// The exponent arithmetic of the automorphism family: `σ_j ∘ σ_k` is
/// `σ_{(j + k) mod 128}`.
#[must_use]
pub fn compose_exponents(j: u8, k: u8) -> u8 {
    (j.wrapping_add(k)) % crate::EXTENSION_DEGREE
}

/// The order of `σ_k` in the Galois group: `128 / gcd(128, k)`, and one
/// for the identity.
#[must_use]
pub fn order(k: u8) -> u32 {
    if k == 0 {
        return 1;
    }
    let g = gcd(u32::from(crate::EXTENSION_DEGREE), u32::from(k));
    u32::from(crate::EXTENSION_DEGREE) / g
}

/// The greatest common divisor, by Euclid's algorithm.
fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let rest = a % b;
        a = b;
        b = rest;
    }
    a
}

/// The GF(2)-linear matrix of one Frobenius map: the images of the 128
/// unit coordinates, as raw bit masks.
///
/// The matrix form is the folding schedule's cheap path — one application is
/// 128 conditional XORs, no field multiplications — and the constructor
/// pays the `k` squarings per unit coordinate once.
#[derive(Clone, Debug)]
pub struct FrobeniusMap {
    masks: [u128; crate::DEGREE],
}

impl FrobeniusMap {
    /// The matrix of `σ_k`.
    #[must_use]
    pub fn new(k: u8) -> Self {
        let mut masks = [0u128; crate::DEGREE];
        for bit in 0..crate::DEGREE {
            let unit = F128::from_raw(1u128 << bit);
            masks[bit] = twist_value(unit, k).to_raw();
        }
        Self { masks }
    }

    /// Apply the map: the XOR of the images of the set coordinates.
    #[must_use]
    pub fn apply(&self, x: F128) -> F128 {
        let raw = x.to_raw();
        let mut acc = 0u128;
        for (bit, mask) in self.masks.iter().enumerate() {
            if raw >> bit & 1 == 1 {
                acc ^= *mask;
            }
        }
        F128::from_raw(acc)
    }
}

#[cfg(test)]
mod tests {
    use super::{compose_exponents, order, twist_value, FrobeniusMap};
    use crate::F128;

    /// A deterministic u128 generator in the family's test style.
    struct Rng(u128);

    impl Rng {
        fn next(&mut self) -> u128 {
            self.0 = self
                .0
                .wrapping_mul(0x233b_8f5d_c2f_1a3e_9d4c_7b6a_5958_4711)
                .wrapping_add(0x0d9e_f1c3_7a4b_2855_6e17_c4b9_2a08_d3e6);
            self.0 ^ self.0 >> 57
        }

        fn element(&mut self) -> F128 {
            F128::from_raw(self.next())
        }
    }

    fn rng(seed: u64) -> Rng {
        Rng(u128::from(seed) | 1)
    }

    const KS: [u8; 6] = [1, 7, 8, 63, 64, 127];

    #[test]
    fn frobenius_is_additive() {
        let mut rng = rng(0x5eed_11);
        for k in KS {
            for _ in 0..16 {
                let a = rng.element();
                let b = rng.element();
                let lhs = twist_value(a + b, k);
                let rhs = twist_value(a, k) + twist_value(b, k);
                assert_eq!(lhs, rhs, "additivity fails at k = {k}");
            }
        }
    }

    #[test]
    fn frobenius_is_multiplicative() {
        let mut rng = rng(0x5eed_22);
        for k in KS {
            for _ in 0..16 {
                let a = F128::from_raw(rng.next() | 1);
                let b = F128::from_raw(rng.next() | 1);
                let lhs = twist_value(a * b, k);
                let rhs = twist_value(a, k) * twist_value(b, k);
                assert_eq!(lhs, rhs, "multiplicativity fails at k = {k}");
            }
        }
    }

    #[test]
    fn frobenius_composes_modulo_the_degree() {
        let mut rng = rng(0x5eed_33);
        for j in KS {
            for k in KS {
                let x = rng.element();
                let lhs = twist_value(twist_value(x, j), k);
                let rhs = twist_value(x, super::compose_exponents(j, k));
                assert_eq!(lhs, rhs, "composition fails at ({j}, {k})");
            }
        }
    }

    #[test]
    fn frobenius_composes_with_the_helper() {
        // The helper is the same law as the direct application.
        let mut rng = rng(0x5eed_3a);
        let j = 7u8;
        let k = 21u8;
        let x = rng.element();
        assert_eq!(
            twist_value(x, compose_exponents(j, k)),
            twist_value(twist_value(x, j), k)
        );
    }

    #[test]
    fn sigma_at_the_degree_is_the_identity() {
        let mut rng = rng(0x5eed_44);
        for _ in 0..16 {
            let x = rng.element();
            assert_eq!(twist_value(x, 128), x);
            assert_eq!(twist_value(x, 0), x);
        }
    }

    #[test]
    fn the_matrix_matches_the_power() {
        let mut rng = rng(0x5eed_55);
        for k in KS {
            let map = FrobeniusMap::new(k);
            for _ in 0..16 {
                let x = rng.element();
                assert_eq!(map.apply(x), twist_value(x, k), "matrix drift at k = {k}");
            }
        }
    }

    #[test]
    fn the_matrix_is_additive() {
        let mut rng = rng(0x5eed_66);
        let map = FrobeniusMap::new(9);
        for _ in 0..16 {
            let a = rng.element();
            let b = rng.element();
            assert_eq!(map.apply(a + b), map.apply(a) + map.apply(b));
        }
    }

    #[test]
    fn the_order_is_exact() {
        let mut rng = rng(0x5eed_77);
        let k = 8u8;
        // `σ_8` has order 16: sixteen applications return the identity.
        let x = rng.element();
        let round_trip = (0..order(k)).fold(x, |acc, _| twist_value(acc, k));
        assert_eq!(round_trip, x);
        // One application genuinely moves a witness element unless the
        // element sits in the fixed field, which generic ones do not.
        let mut moved = 0;
        for _ in 0..64 {
            let y = rng.element();
            if twist_value(y, k) != y {
                moved += 1;
            }
        }
        assert!(moved > 0, "sigma_8 fixes every tested element");
    }

    #[test]
    fn the_orders_divide_the_degree() {
        for k in 0..=127u8 {
            let ord = order(k);
            assert_eq!(128 % ord, 0, "the order of sigma_{k} must divide 128");
            // The order is the least exponent returning the identity.
            let x = F128::from_raw(0x9e37_79b9_7f4a_7c15_d1b5_4a32_d192_ed03);
            let at_order = (0..ord).fold(x, |acc, _| twist_value(acc, k));
            assert_eq!(at_order, x);
            if ord > 1 {
                let below = (0..ord - 1).fold(x, |acc, _| twist_value(acc, k));
                assert_ne!(below, x, "sigma_{k} returns early");
            }
        }
    }
}
