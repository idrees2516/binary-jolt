//! The word field `K = F2^128`.
//!
//! Omelette (IACR ePrint 2026/1102, *Omelette: Hash-Based Aggregate Signatures
//! without Polynomial Commitments*) fixes a binary field `K = F2^b` with a
//! fixed ordered bit basis; the lane takes `b = 128` in the polynomial basis
//! `x^128 + x^7 + x^2 + x + 1`. The performance-critical primitive is the
//! field multiply, which over a binary field is a carry-less multiply followed
//! by a modular reduction — exactly what `pclmulqdq` computes — so the fast
//! path is a two-instruction kernel, runtime-detected and differential-tested
//! against the shift-and-accumulate scalar reference below, the same
//! discipline the repo's IFMA butterflies and hardware AES cores follow.

use std::sync::OnceLock;

/// `x^7 + x^2 + x + 1`: the low half of the modulus, the term `x^128` is
/// implicit at the carry position.
const REDUCTION_POLY: u128 = 0x87;

/// An element of `F2^128` in polynomial basis.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
pub struct F128(pub u128);

impl F128 {
    /// The additive identity (and, in characteristic two, the negative).
    pub const ZERO: F128 = F128(0);
    /// The multiplicative identity.
    pub const ONE: F128 = F128(1);

    #[inline]
    pub fn add(self, other: F128) -> F128 {
        F128(self.0 ^ other.0)
    }

    #[inline]
    pub fn neg(self) -> F128 {
        self
    }

    #[inline]
    pub fn sub(self, other: F128) -> F128 {
        self.add(other)
    }

    /// The linear combination `alpha * self + beta * other`.
    #[inline]
    pub fn lin(self, alpha: F128, other: F128, beta: F128) -> F128 {
        self.mul(alpha).add(other.mul(beta))
    }

    /// The scalar reference multiply: for each set bit of `other`, fold the
    /// shifted multiplicand into the accumulator, reducing the degree back
    /// under 128 the moment bit 128 would appear. This is the kernel every
    /// fast path is differentially tested against.
    pub fn mul_scalar(self, other: F128) -> F128 {
        let mut cur = self.0;
        let mut acc = 0_u128;
        for i in 0..128 {
            if (other.0 >> i) & 1 == 1 {
                acc ^= cur;
            }
            if cur & (1_u128 << 127) != 0 {
                // Shifting out bit 127 grows the degree to 128, which the
                // modulus folds back onto the low terms.
                cur = (cur << 1) ^ REDUCTION_POLY;
            } else {
                cur <<= 1;
            }
        }
        F128(acc)
    }

    /// The multiply, on the fast path when the host carries `pclmulqdq`.
    /// The carry-less sequence is inline-always so the hot loops compose
    /// it without a call boundary.
    #[inline]
    pub fn mul(self, other: F128) -> F128 {
        if fast_mul_available() {
            F128(unsafe { clmul128(self.0, other.0) })
        } else {
            self.mul_scalar(other)
        }
    }

    #[inline]
    pub fn square(self) -> F128 {
        self.mul(self)
    }

    /// The multiplicative inverse via `x^(2^128 - 2) = (x^2)^(2^127 - 1)`:
    /// one square to enter the exponent range, then the product of the
    /// successive squarings, which accumulates the all-ones exponent in
    /// `2^127 - 1`. The caller guarantees `self` is nonzero.
    pub fn inv(self) -> F128 {
        debug_assert!(self.0 != 0, "inverse of zero");
        let base = self.square();
        let mut acc = F128::ONE;
        let mut cur = base;
        for _ in 0..127 {
            acc = acc.mul(cur);
            cur = cur.square();
        }
        acc
    }

    /// The exponentiation `self^e` by binary squaring: the accumulator
    /// folds the set bits of the exponent. Used by the projection's
    /// geometric form, where the exponent is a moment count.
    pub fn pow(self, exp: u64) -> F128 {
        let mut acc = F128::ONE;
        let mut base = self;
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(base);
            }
            base = base.square();
            e >>= 1;
        }
        acc
    }

    /// Interpret the next 16 little-endian bytes as a field element. Every
    /// 128-bit string is a field element in the polynomial basis, so the
    /// codec needs no rejection sampling.
    pub fn from_le(bytes: [u8; 16]) -> F128 {
        F128(u128::from_le_bytes(bytes))
    }

    pub fn to_le(self) -> [u8; 16] {
        self.0.to_le_bytes()
    }

    /// The canonical evaluation point at position `i`: the element with the
    /// integer value `i + 1`. Distinct integers are distinct elements, which
    /// is all the Vandermonde machinery requires.
    pub fn point(i: usize) -> F128 {
        F128(i as u128 + 1)
    }

    /// The inner product of two slices of equal length.
    pub fn dot(lhs: &[F128], rhs: &[F128]) -> F128 {
        debug_assert_eq!(lhs.len(), rhs.len());
        lhs.iter()
            .zip(rhs)
            .map(|(a, b)| a.mul(*b))
            .fold(F128::ZERO, F128::add)
    }
}

fn fast_mul_available() -> bool {
    static AVAILABLE: OnceLock<bool> = OnceLock::new();
    *AVAILABLE.get_or_init(|| {
        #[cfg(target_arch = "x86_64")]
        {
            std::arch::is_x86_feature_detected!("pclmulqdq")
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            false
        }
    })
}

/// The 128-by-128 carry-less multiply in Karatsuba form, computed in the
/// SIMD registers throughout — one load per operand, three `pclmulqdq`s,
/// the middle term from the lane-swapped exclusive or — then the 256-bit
/// reduction under `x^128 + x^7 + x^2 + x + 1`. No memory round-trip
/// inside the multiply.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
unsafe fn clmul128(a: u128, b: u128) -> u128 {
    use core::arch::x86_64::{
        __m128i, _mm_clmulepi64_si128, _mm_cvtsi128_si64, _mm_extract_epi64, _mm_loadu_si128,
        _mm_shuffle_epi32, _mm_slli_si128, _mm_srli_si128, _mm_xor_si128,
    };
    let av = _mm_loadu_si128(&a as *const u128 as *const __m128i);
    let bv = _mm_loadu_si128(&b as *const u128 as *const __m128i);
    // The low and high half products.
    let lo = _mm_clmulepi64_si128(av, bv, 0x00);
    let hi = _mm_clmulepi64_si128(av, bv, 0x11);
    // The Karatsuba middle: (a_lo ^ a_hi) * (b_lo ^ b_hi), both factors in
    // the low lanes after the self-xor of the lane-swapped values.
    let swap = |v: __m128i| _mm_shuffle_epi32(v, 0x4E);
    let a_mixed = _mm_xor_si128(av, swap(av));
    let b_mixed = _mm_xor_si128(bv, swap(bv));
    // The Karatsuba middle carries the raw cross product; the fold below
    // wants it xored with the two half products first.
    let mid = _mm_xor_si128(
        _mm_clmulepi64_si128(a_mixed, b_mixed, 0x00),
        _mm_xor_si128(lo, hi),
    );
    // c = lo ^ (mid << 64) ^ (hi << 128), as the two 128-bit halves.
    let c_lo = _mm_xor_si128(lo, _mm_slli_si128(mid, 8));
    let c_hi = _mm_xor_si128(hi, _mm_srli_si128(mid, 8));
    // Extract and reduce the 256-bit product.
    let lo64 = _mm_cvtsi128_si64(c_lo) as u64;
    let hi64 = _mm_extract_epi64(c_lo, 1) as u64;
    let c_lo_u = (lo64 as u128) | ((hi64 as u128) << 64);
    let lo64h = _mm_cvtsi128_si64(c_hi) as u64;
    let hi64h = _mm_extract_epi64(c_hi, 1) as u64;
    let c_hi_u = (lo64h as u128) | ((hi64h as u128) << 64);
    reduce_256(c_hi_u, c_lo_u)
}

/// Fold the high half of a 256-bit carry-less product back under the modulus:
/// `x^128 = x^7 + x^2 + x + 1`, so each fold trades the high half for a
/// degree-135 correction, whose own high part is at most seven bits and dies
/// in the second pass.
fn reduce_256(hi: u128, lo: u128) -> u128 {
    let mut h = hi;
    let mut l = lo;
    while h != 0 {
        // The correction `h * (x^7 + x^2 + x + 1)`, split at bit 128.
        let c_lo = h ^ (h << 1) ^ (h << 2) ^ (h << 7);
        let c_hi = (h >> 127) ^ (h >> 126) ^ (h >> 121);
        l ^= c_lo;
        h = c_hi;
    }
    l
}

/// Montgomery's batch inversion: one field inversion and three multiplies
/// per element beyond the first, instead of an inversion each. The zero
/// entries invert to `None` — the projection's `q = 1` positions arrive
/// exactly there and take their special-case value.
pub fn batch_inverse(values: &[F128]) -> Vec<Option<F128>> {
    let mut out = vec![None; values.len()];
    let idxs: Vec<usize> = (0..values.len())
        .filter(|&i| values[i].0 != 0)
        .collect();
    if idxs.is_empty() {
        return out;
    }
    // The prefix products of the nonzero values.
    let mut prefix = vec![F128::ONE; idxs.len() + 1];
    for (k, &i) in idxs.iter().enumerate() {
        prefix[k + 1] = prefix[k].mul(values[i]);
    }
    let inv_all = prefix[idxs.len()].inv();
    // Walk the prefix back: the running inverse trades for each element in
    // turn, leaving each element's inverse in place.
    let mut running = inv_all;
    for k in (0..idxs.len()).rev() {
        out[idxs[k]] = Some(running.mul(prefix[k]));
        running = running.mul(values[idxs[k]]);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rng() -> rand_chacha::ChaCha20Rng {
        use rand::SeedableRng;
        rand_chacha::ChaCha20Rng::seed_from_u64(0x0F1E_5EED)
    }

    /// The fast multiply against the scalar reference over random pairs, the
    /// same differential discipline as the IFMA and AES cores.
    #[test]
    fn clmul_matches_scalar() {
        let mut rng = rng();
        use rand::RngCore;
        for _ in 0..2048 {
            let a = F128((rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64));
            let b = F128((rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64));
            assert_eq!(a.mul(b), a.mul_scalar(b));
            assert_eq!(b.mul(a), a.mul_scalar(b), "commutativity");
        }
    }

    #[test]
    fn edges_multiply_correctly() {
        let cases = [0_u128, 1, 2, 3, u128::MAX, 0x87, 1 << 127, (1 << 127) | 1];
        for &a in &cases {
            for &b in &cases {
                let fast = F128(a).mul(F128(b));
                let slow = F128(a).mul_scalar(F128(b));
                assert_eq!(fast, slow, "a={a:#x} b={b:#x}");
            }
        }
        assert_eq!(F128(2).mul(F128(2)), F128(4));
        assert_eq!(F128(0x100).mul(F128(0x100)), F128(0x10000));
    }

    #[test]
    fn reduction_is_the_modulus() {
        // x^128 reduces to x^7 + x^2 + x + 1.
        let x128 = F128(1_u128 << 127).mul(F128(2));
        assert_eq!(x128, F128(0x87));
    }

    #[test]
    fn inverse_round_trips() {
        let mut rng = rng();
        use rand::RngCore;
        for _ in 0..64 {
            let a = F128((rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64) | 1);
            assert_eq!(a.mul(a.inv()), F128::ONE);
        }
    }

    #[test]
    fn power_sums_of_the_points() {
        // The first moment of the all-ones column is the power sum of the
        // evaluation points, computed independently.
        let m = 8_usize;
        let ones = vec![F128::ONE; m];
        let mut expected = F128::ZERO;
        for i in 0..m {
            expected = expected.add(F128::point(i));
        }
        let got: F128 = ones
            .iter()
            .zip((0..m).map(F128::point))
            .map(|(x, p)| p.mul(*x))
            .fold(F128::ZERO, |a, b| a.add(b));
        assert_eq!(got, expected);
    }
}
