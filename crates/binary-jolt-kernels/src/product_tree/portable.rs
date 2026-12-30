//! Portable bodies of the product-tree kernels that `aarch64.rs` implements
//! with NEON PMULL. Both modules expose the same items, and `mod.rs` selects
//! one of them as `kernels`.

use super::{
    mul_four,
    pattern::{lut_coefficients, HALF_PATTERNS},
    product_evals, Endpoint,
};
use crate::simd;
use jolt_field::F128;

/// A bind challenge, prepared once per round.
#[derive(Clone, Copy)]
pub(super) struct Scalar(F128);

impl Scalar {
    #[inline(always)]
    pub(super) fn new(r: F128) -> Self {
        Self(r)
    }

    /// `low + r (low + high)` per entry.
    #[inline(always)]
    pub(super) fn bind_row<const A: usize>(self, low: [F128; A], high: [F128; A]) -> [F128; A] {
        simd::bind(low, high, self.0)
    }
}

#[inline(always)]
pub(super) fn quadratic_nodes([a, b, c]: [F128; 3], endpoint: Endpoint) -> [F128; 4] {
    let delta = b + c;
    let at = match endpoint {
        Endpoint::Zero => a,
        Endpoint::One => a + delta,
    };
    let two = a + simd::double(b + simd::double(c));
    [at, c, two, two + delta]
}

/// Two factors whose elementwise product is `weight` times the pair's
/// [`product_evals`](super::product_evals).
#[inline(always)]
pub(super) fn weighted_pair_evals(
    weight: F128,
    low: [F128; 4],
    high: [F128; 4],
    endpoint: Endpoint,
) -> [[F128; 4]; 2] {
    #[cfg(all(target_arch = "x86_64", not(feature = "binary-mul-count")))]
    if let Some(factors) =
        simd::weighted_pair_evals(weight, low, high, matches!(endpoint, Endpoint::One))
    {
        return factors;
    }
    [
        product_evals(&low, &simd::xor(low, high), endpoint),
        [weight; 4],
    ]
}

/// Two factors whose elementwise product is `weight` times the pair's
/// evaluations read from the two pair lookup tables.
#[inline(always)]
pub(super) fn weighted_lut_nodes(
    weight: F128,
    left: &[F128; 256],
    right: &[F128; 256],
    bits: usize,
    patterns: [usize; 4],
    endpoint: Endpoint,
) -> [[F128; 4]; 2] {
    let [low, high] = lut_nodes(left, right, bits, patterns, endpoint);
    [mul_four(low, high), [weight; 4]]
}

/// Active pairs from which round 1 sums the pair weights into the joint
/// pattern table: once they outnumber its entries.
pub(super) const HALF_JOINT_MIN_PAIRS: usize = HALF_PATTERNS * HALF_PATTERNS;

/// No direct contraction: `half_bucket_evals` contracts the joint table
/// through its half buckets.
#[inline(always)]
pub(super) fn contract_half_joint(
    _joint: &[F128],
    _tables: &[F128],
    _endpoint: Endpoint,
) -> Option<[F128; 4]> {
    None
}

#[inline(always)]
fn lut_nodes(
    left: &[F128; 256],
    right: &[F128; 256],
    bits: usize,
    [a, b, c, d]: [usize; 4],
    endpoint: Endpoint,
) -> [[F128; 4]; 2] {
    let pairs = [
        lut_coefficients(left, bits, a, b),
        lut_coefficients(right, bits, c, d),
    ];
    #[cfg(all(target_arch = "x86_64", not(feature = "binary-mul-count")))]
    {
        let [[_, b, c], [_, e, f]] = pairs;
        let scaled = simd::mul_word([b, c, e, f], [2, 4, 2, 4]);
        std::array::from_fn(|i| {
            let [a, b, c] = pairs[i];
            let two = a + scaled[2 * i] + scaled[2 * i + 1];
            let delta = b + c;
            [endpoint.select(a, a + delta), c, two, two + delta]
        })
    }
    #[cfg(not(all(target_arch = "x86_64", not(feature = "binary-mul-count"))))]
    pairs.map(|p| quadratic_nodes(p, endpoint))
}
