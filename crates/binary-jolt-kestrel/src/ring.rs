//! The Kestrel core ring `R_q = Z_q[Y]/(Y^128 + 1)` with `q = 2^64 − 59`, as a
//! plain coefficient array with exact negacyclic arithmetic.
//!
//! The outer layers of the paper's lane run over exactly this ring: flat Ajtai
//! commitments under `A ∈ R_q^{κ×r}`, digit decompositions in base `b_g`, and
//! the roots `u ∈ R_q^κ` of three-to-five KiB at the witnessing scales. The
//! arithmetic here is deliberately schoolbook — the lane's own NTT kernels live
//! in its Talon; this spike holds the exact semantics: one coefficient array,
//! additions and negacyclic multiplication modulo `Y^128 = −1`, with lazy
//! reduction under `q` small enough that `u128` accumulators never overflow.

use crate::seedstream::SeedStream;

/// The ring dimension: the degree of `Y^128 + 1`.
pub const RING_DIM: usize = 128;

/// One ring element: 128 little-endian coefficient words, each below `q`.
///
/// The invariant holds on every constructor and every operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingElt(pub(crate) [u64; RING_DIM]);

impl RingElt {
    /// The additive identity.
    #[must_use]
    pub fn zero() -> Self {
        Self([0; RING_DIM])
    }

    /// The multiplicative identity, `Y^0`.
    #[must_use]
    pub fn one() -> Self {
        let mut coefficients = [0; RING_DIM];
        coefficients[0] = 1;
        Self(coefficients)
    }

    /// The element `Y^power` for `power < 128`, or `−Y^(power − 128)`.
    #[must_use]
    pub fn monomial(power: usize) -> Self {
        let mut coefficients = [0; RING_DIM];
        if power < RING_DIM {
            coefficients[power] = 1;
        } else {
            coefficients[power - RING_DIM] = q() - 1;
        }
        Self(coefficients)
    }

    /// The constant polynomial `constant`, centered: negative constants map
    /// to `q + constant`.
    #[must_use]
    pub fn constant(constant: i64) -> Self {
        let mut coefficients = [0; RING_DIM];
        coefficients[0] = if constant < 0 {
            q() - (-constant) as u64
        } else {
            constant as u64
        };
        Self(coefficients)
    }

    /// The centered representative of the degree-zero coefficient, for the
    /// tests and the wire's sign checks.
    #[must_use]
    pub fn constant_centered(&self) -> i64 {
        let value = self.0[0];
        if value > q() / 2 {
            (i128::from(value) - i128::from(q())) as i64
        } else {
            value as i64
        }
    }

    /// The coefficient array, each below `q`.
    #[must_use]
    pub fn coefficients(&self) -> &[u64; RING_DIM] {
        &self.0
    }

    /// The element from a coefficient array, reduced below `q`.
    #[must_use]
    pub fn from_coefficients(mut coefficients: [u64; RING_DIM]) -> Self {
        for coefficient in coefficients.iter_mut() {
            *coefficient %= q();
        }
        Self(coefficients)
    }

    /// The element a seed stream expands: 128 little-endian 64-bit words,
    /// each reduced below `q`.
    #[must_use]
    pub fn from_stream(stream: &mut dyn SeedStream) -> Self {
        let mut bytes = [0_u8; RING_DIM * 8];
        stream.fill(&mut bytes);
        let mut coefficients = [0_u64; RING_DIM];
        for (coefficient, chunk) in coefficients.iter_mut().zip(bytes.chunks_exact(8)) {
            *coefficient = u64::from_le_bytes(chunk.try_into().expect("eight bytes")) % q();
        }
        Self(coefficients)
    }

    /// The element from little-endian bytes: `128 · 8` bytes.
    #[must_use]
    pub fn from_bytes(bytes: &[u8; RING_DIM * 8]) -> Self {
        let mut coefficients = [0_u64; RING_DIM];
        for (coefficient, chunk) in coefficients.iter_mut().zip(bytes.chunks_exact(8)) {
            *coefficient = u64::from_le_bytes(chunk.try_into().expect("eight bytes")) % q();
        }
        Self(coefficients)
    }

    /// Adds `scale · other` into `self`, coefficient-wise, for the digit
    /// decomposition's root accumulation.
    pub fn add_scaled(&mut self, other: &Self, scale: u64) {
        for (left, right) in self.0.iter_mut().zip(other.0.iter()) {
            let product = u128::from(right % q()) * u128::from(scale % q()) % u128::from(q());
            *left = ((u128::from(*left) + product) % u128::from(q())) as u64;
        }
    }

    /// The little-endian byte encoding: `128 · 8` bytes.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; RING_DIM * 8] {
        let mut bytes = [0_u8; RING_DIM * 8];
        for (coefficient, chunk) in self.0.iter().zip(bytes.chunks_exact_mut(8)) {
            chunk.copy_from_slice(&coefficient.to_le_bytes());
        }
        bytes
    }

    /// Adds `other` into `self`, coefficient-wise, modulo `q`.
    pub fn add_assign(&mut self, other: &Self) {
        for (left, right) in self.0.iter_mut().zip(other.0.iter()) {
            *left = ((u128::from(*left) + u128::from(*right)) % u128::from(q())) as u64;
        }
    }

    /// Subtracts `other` from `self`, coefficient-wise, modulo `q`.
    pub fn sub_assign(&mut self, other: &Self) {
        for (left, right) in self.0.iter_mut().zip(other.0.iter()) {
            *left = (*left + q() - right) % q();
        }
    }

    /// Negates `self`, coefficient-wise, modulo `q`.
    pub fn neg_assign(&mut self) {
        for coefficient in self.0.iter_mut() {
            *coefficient = (q() - *coefficient) % q();
        }
    }

    /// The negacyclic product `self · other` in `R_q`.
    ///
    /// Schoolbook with early reduction: each coefficient product is reduced
    /// modulo `q` before accumulation, so the `u128` accumulator holds at
    /// most `128 · q < 2^71` and never wraps.
    #[must_use]
    pub fn mul(&self, other: &Self) -> Self {
        let mut coefficients = [0_u128; RING_DIM];
        for (left_index, &left) in self.0.iter().enumerate() {
            if left == 0 {
                continue;
            }
            for (right_index, &right) in other.0.iter().enumerate() {
                if right == 0 {
                    continue;
                }
                let product = u128::from(left % q()) * u128::from(right % q());
                let wrapped = left_index + right_index;
                if wrapped < RING_DIM {
                    coefficients[wrapped] += product % u128::from(q());
                } else {
                    // Y^128 = −1: the wrapped product enters negated.
                    let negated = (u128::from(q()) - product % u128::from(q())) % u128::from(q());
                    coefficients[wrapped - RING_DIM] += negated;
                }
            }
        }
        let mut out = [0_u64; RING_DIM];
        for (out_coefficient, accumulator) in out.iter_mut().zip(coefficients.iter()) {
            *out_coefficient = (*accumulator % u128::from(q())) as u64;
        }
        Self(out)
    }

    /// The inner product `Σ_i self_i · other_i` over equal-length arrays.
    #[must_use]
    pub fn dot(left: &[Self], right: &[Self]) -> Self {
        let mut total = Self::zero();
        for (a, b) in left.iter().zip(right.iter()) {
            total.add_assign(&a.mul(b));
        }
        total
    }

    /// The squared Euclidean norm of the coefficient vector, exactly, as the
    /// [`num_bigint::BigUint`] the norm bounds of the lane require.
    #[must_use]
    pub fn squared_norm(&self) -> num_bigint::BigUint {
        self.0
            .iter()
            .map(|&coefficient| {
                let centered = if coefficient > q() / 2 {
                    num_bigint::BigUint::from(q() - coefficient)
                } else {
                    num_bigint::BigUint::from(coefficient)
                };
                &centered * &centered
            })
            .sum()
    }
}

/// The ring modulus, `2^64 − 59`.
const fn q() -> u64 {
    crate::RING_Q
}

#[cfg(test)]
mod tests {
    use super::RingElt;

    // keep: (a) negacyclic reduction Y^128 = −1 holds
    #[test]
    fn negacyclic_reduction_holds() {
        // Y^64 · Y^64 = Y^128 = −1.
        let product = RingElt::monomial(64).mul(&RingElt::monomial(64));
        assert_eq!(product.coefficients()[0], crate::RING_Q - 1);
        assert!(product.coefficients()[1..].iter().all(|&c| c == 0));
    }

    /// A deterministic sample element from a small integer seed.
    fn sample(seed: u64) -> RingElt {
        let mut coefficients = [0_u64; 128];
        let mut state = seed | 1;
        for coefficient in coefficients.iter_mut() {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            *coefficient = (state >> 33) % crate::RING_Q;
        }
        RingElt::from_coefficients(coefficients)
    }

    // keep: (c) the ring is a ring: identity, associativity on samples
    #[test]
    fn ring_identities_hold() {
        let a = sample(3);
        let one = RingElt::one();
        assert_eq!(a.mul(&one), a);
        let zero = RingElt::zero();
        assert_eq!(a.mul(&zero), zero);
        // (a·b)·c = a·(b·c)
        let b = sample(4);
        let c = sample(5);
        assert_eq!(a.mul(&b).mul(&c), a.mul(&b.mul(&c)), "associative");
        // a·(b + c) = a·b + a·c
        let mut b_plus_c = b.clone();
        b_plus_c.add_assign(&c);
        let mut left = a.mul(&b);
        left.add_assign(&a.mul(&c));
        assert_eq!(a.mul(&b_plus_c), left, "distributive");
    }

    // keep: (d) the centered constant roundtrips
    #[test]
    fn centered_constants_roundtrip() {
        assert_eq!(RingElt::constant(5).constant_centered(), 5);
        assert_eq!(RingElt::constant(-5).constant_centered(), -5);
        assert_eq!(RingElt::constant(0).constant_centered(), 0);
        // The wire's sign discipline: the constant word stays below q.
        assert!(RingElt::constant(-5).coefficients()[0] < crate::RING_Q);
    }

    // keep: (e) the squared norm is exact
    #[test]
    fn squared_norm_is_exact() {
        let element = RingElt::from_coefficients({
            let mut coefficients = [0_u64; 128];
            coefficients[0] = 3;
            coefficients[1] = 4;
            coefficients
        });
        let norm = element.squared_norm();
        assert_eq!(norm, num_bigint::BigUint::from(25_u32));
    }
}
