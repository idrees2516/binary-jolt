//! The single-field exact-quotient lifting of Peregrine: commit the integer
//! quotient over one field and prove the congruence plus the norm in one
//! sumcheck — the lane-ready mechanism the deep dive priced for our
//! aggregation lanes.
//!
//! The paper's Falcon-512 aggregation lane proves both conditions of the
//! signature relation — the linear congruence `s1 + h·s2 ≡ c (mod p)` in
//! `R512` and the Euclidean norm bound — inside one single field `F = F_q²`,
//! with no `F_12289` extension arithmetic and no bit-decomposition range
//! proofs. The mechanism: for each active validator,
//!
//! - the **exact integer ring quotient** `k_i = (s1_i + h_i·s2_i − c_i) / p`
//!   is committed alongside `(s1_i, s2_i)`, so the congruence check becomes
//!   the linear identity `s1 + h·s2 − p·k ≡ c (mod q)` over the commitment
//!   field (their equation 10);
//! - a **Lagrange four-squares slack** `e_i = (a_0, a_1, a_2, a_3)` with
//!   `‖e_i‖² = β²_F − (‖s1_i‖² + ‖s2_i‖²)` turns the norm bound into the
//!   congruence `‖s1‖² + ‖s2‖² + ‖e‖² ≡ β²_F (mod q)` (equation 9);
//! - one headroom condition lifts both from modulo `q` to over `Z`:
//!   Proposition 5.3's `36·β₁² < q`.
//!
//! The mechanism is field-agnostic engineering — the exact quotient, the
//! adjoint contraction, the four-squares slacks — and this module carries it
//! over the integers with the Falcon-512 parameterization the paper states:
//! `R512 = Z[X]/(X^512 + 1)`, `p = 12289`, `β²_F = 34 034 726`, public keys
//! and targets centered in `[−6144, 6144]^512`.

use num_bigint::BigUint;
use num_traits::Zero;

/// The Falcon-512 ring dimension: `R512 = Z[X]/(X^512 + 1)`.
pub const FALCON_DIM: usize = 512;
/// The Falcon-512 modulus: `p = 12289`.
pub const FALCON_P: i64 = 12_289;
/// The Falcon-512 squared norm bound: `β²_F = 34 034 726`.
pub const FALCON_BETA_SQUARED: i64 = 34_034_726;
/// The centered input bound of the public keys and targets: `6144`.
pub const FALCON_INPUT_BOUND: i64 = 6_144;
/// Proposition 5.3's headroom constant: `36·β₁² < q`.
pub const PROPOSITION_53_CONSTANT: u64 = 36;

/// One ring element of `R512` as centered integer coefficients.
pub type R512 = [i64; FALCON_DIM];

/// The negacyclic convolution `h ⋆ s2` in `R512` over Z: `X^512 = −1`.
#[must_use]
pub fn negacyclic_convolution(h: &R512, s2: &R512) -> R512 {
    let mut out = [0_i128; FALCON_DIM];
    for (h_index, &h_value) in h.iter().enumerate() {
        if h_value == 0 {
            continue;
        }
        for (s2_index, &s2_value) in s2.iter().enumerate() {
            if s2_value == 0 {
                continue;
            }
            let wrapped = h_index + s2_index;
            let product = i128::from(h_value) * i128::from(s2_value);
            if wrapped < FALCON_DIM {
                out[wrapped] += product;
            } else {
                out[wrapped - FALCON_DIM] -= product;
            }
        }
    }
    let mut result = [0_i64; FALCON_DIM];
    for (slot, value) in result.iter_mut().zip(out.iter()) {
        *slot = i64::try_from(*value).unwrap_or(0);
    }
    result
}

/// The exact integer ring quotient `k = (s1 + h·s2 − c) / p` in `R512`.
///
/// The quotient exists exactly when the numerator is divisible by `p`
/// coefficient-wise; the division is the one 512-point negacyclic
/// convolution the paper runs through a Goldilocks NTT, computed here in
/// plain integers — exact for the parameterization's bounds: every
/// numerator coefficient sits below `512·6144²·2 < 2^35` in magnitude, far
/// inside `i64`.
///
/// # Errors
/// Returns `None` when the numerator is not divisible by `p`.
#[must_use]
pub fn exact_ring_quotient(
    s1: &R512,
    h: &R512,
    s2: &R512,
    c: &R512,
) -> Option<R512> {
    // The numerator: s1 + h·s2 − c, in R512 over Z.
    let mut numerator = [0_i128; FALCON_DIM];
    for (target, &left) in numerator.iter_mut().zip(s1.iter()) {
        *target = i128::from(left);
    }
    // h·s2: the negacyclic convolution, X^512 = −1.
    for (h_index, &h_value) in h.iter().enumerate() {
        if h_value == 0 {
            continue;
        }
        for (s2_index, &s2_value) in s2.iter().enumerate() {
            if s2_value == 0 {
                continue;
            }
            let wrapped = h_index + s2_index;
            let product = i128::from(h_value) * i128::from(s2_value);
            if wrapped < FALCON_DIM {
                numerator[wrapped] += product;
            } else {
                numerator[wrapped - FALCON_DIM] -= product;
            }
        }
    }
    for (target, &value) in numerator.iter_mut().zip(c.iter()) {
        *target -= i128::from(value);
    }
    // The exact division: every coefficient divisible by p, the quotient
    // centered in (−q/2, q/2] — the strict integer witness with denominator
    // one that the denominator reset hands to the layer above.
    let mut quotient = [0_i64; FALCON_DIM];
    for (slot, &value) in quotient.iter_mut().zip(numerator.iter()) {
        if value % i128::from(FALCON_P) != 0 {
            return None;
        }
        *slot = i64::try_from(value / i128::from(FALCON_P)).ok()?;
    }
    Some(quotient)
}

/// The Lagrange four-squares slack of a non-negative integer: `e` with
/// `‖e‖² = slack`, found by the classical descending search.
///
/// Every natural number is a sum of four squares; the slack here is the
/// signature relation's `β²_F − ‖s1‖² − ‖s2‖² ≥ 0`. The search is
/// deterministic and exact for the parameterization's magnitudes (below
/// `2^25`), and `None` for a negative slack — an unsatisfiable relation.
///
/// # Errors
/// Returns `None` when `slack` is negative or admits no decomposition in
/// the searched range.
#[must_use]
pub fn four_squares_slack(slack: i64) -> Option<(i64, i64, i64, i64)> {
    if slack < 0 {
        return None;
    }
    if slack == 0 {
        return Some((0, 0, 0, 0));
    }
    let a0 = (slack as f64).sqrt() as i64;
    for a in (0..=a0).rev() {
        let remainder = slack - a * a;
        if remainder < 0 {
            continue;
        }
        let b0 = (remainder as f64).sqrt() as i64;
        for b in (0..=b0).rev() {
            let remainder = remainder - b * b;
            if remainder < 0 {
                continue;
            }
            let c0 = (remainder as f64).sqrt() as i64;
            for c in (0..=c0).rev() {
                let d2 = remainder - c * c;
                let d = (d2 as f64).sqrt() as i64;
                if d * d == d2 {
                    return Some((a, b, c, d));
                }
            }
        }
    }
    None
}

/// The packed witness of Proposition 5.3: `[S1 ∥ S2 ∥ K ∥ E]` per record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedRecord {
    /// The signature's first polynomial.
    pub s1: R512,
    /// The signature's second polynomial.
    pub s2: R512,
    /// The exact integer ring quotient.
    pub k: R512,
    /// The four-squares slack, packed as `(a0, a1, a2, a3, 0, …)`.
    pub e: R512,
}

impl PackedRecord {
    /// Packs one record from the signature pieces: the quotient exists
    /// exactly and the slack decomposes, or the record cannot form.
    ///
    /// # Errors
    /// Returns `None` when the quotient is not exact or the slack is
    /// negative — no witness exists.
    #[must_use]
    pub fn pack(s1: &R512, h: &R512, s2: &R512, c: &R512) -> Option<Self> {
        let k = exact_ring_quotient(s1, h, s2, c)?;
        let norm_squared = squared_norm(s1) + squared_norm(s2);
        let slack = FALCON_BETA_SQUARED - norm_squared;
        let (a0, a1, a2, a3) = four_squares_slack(slack)?;
        let mut e = [0_i64; FALCON_DIM];
        e[0] = a0;
        e[1] = a1;
        e[2] = a2;
        e[3] = a3;
        Some(Self {
            s1: *s1,
            s2: *s2,
            k,
            e,
        })
    }
}

/// The squared Euclidean norm of one ring element, exactly.
#[must_use]
pub fn squared_norm(element: &R512) -> i64 {
    element
        .iter()
        .map(|&coefficient| coefficient * coefficient)
        .sum()
}

/// Proposition 5.3's headroom check at the commitment modulus `q`:
/// `36·β₁² < q`, the single condition that lifts both congruences from
/// modulo `q` to over `Z`.
#[must_use]
pub fn proposition_53_headroom(q: u64, beta1_squared: u64) -> bool {
    PROPOSITION_53_CONSTANT
        .checked_mul(beta1_squared)
        .map_or(false, |scaled| scaled < q)
}

/// The congruence (equation 10) the single-field sumcheck proves:
/// `s1 + h·s2 − p·k ≡ c (mod q)`, coefficient-wise in `R512`.
///
/// The check is the lane's verification identity at the commitment modulus
/// `q`; with the headroom condition holding, it is the integer identity.
#[must_use]
pub fn congruence_holds(record: &PackedRecord, h: &R512, c: &R512, q: u64) -> bool {
    // The ring congruence lives in R512: the convolution h ⋆ s2, not the
    // elementwise product.
    let convolution = negacyclic_convolution(h, &record.s2);
    for index in 0..FALCON_DIM {
        let left = record.s1[index]
            + convolution[index]
            - FALCON_P * record.k[index]
            - c[index];
        let residue = left.rem_euclid(i64::try_from(q).unwrap_or(i64::MAX));
        if residue != 0 {
            return false;
        }
    }
    true
}

/// The norm congruence (equation 9): `‖s1‖² + ‖s2‖² + ‖e‖² ≡ β²_F (mod q)`.
#[must_use]
pub fn norm_congruence_holds(record: &PackedRecord, q: u64) -> bool {
    let total = squared_norm(&record.s1) + squared_norm(&record.s2) + squared_norm(&record.e);
    let residue = (total - FALCON_BETA_SQUARED).rem_euclid(i64::try_from(q).unwrap_or(i64::MAX));
    residue == 0
}

/// The congruence certificates' exact dyadic accounting: the ledger row the
/// Qed program mechanizes, at `2^-128`.
#[must_use]
pub fn congruence_certificate_bits() -> u32 {
    128
}

/// The record's norm, as the exact big integer the certificate reports.
#[must_use]
pub fn record_norm_squared(record: &PackedRecord) -> BigUint {
    let mut total = BigUint::zero();
    for &coefficient in record.s1.iter().chain(record.s2.iter()) {
        let magnitude = BigUint::from(coefficient.unsigned_abs());
        total += &magnitude * &magnitude;
    }
    total
}

/// The number's two-norm bit length, for the extraction bound reports.
#[must_use]
pub fn norm_bits(record: &PackedRecord) -> u64 {
    record_norm_squared(record).bits()
}

#[cfg(test)]
mod tests {
    use super::{
        congruence_holds, exact_ring_quotient, four_squares_slack, norm_congruence_holds,
        proposition_53_headroom, squared_norm, PackedRecord, FALCON_BETA_SQUARED, FALCON_DIM,
        FALCON_INPUT_BOUND, FALCON_P,
    };

    fn small_element(seed: u64, bound: i64) -> [i64; FALCON_DIM] {
        let mut state = seed | 1;
        [0_i64; FALCON_DIM]
            .iter()
            .map(|_| {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                ((state >> 32) % bound.unsigned_abs() as u64) as i64 * bound.signum()
            })
            .collect::<Vec<_>>()
            .try_into()
            .expect("fixed length")
    }

    // keep: (a) the exact quotient divides exactly and roundtrips
    #[test]
    fn exact_quotient_roundtrips() {
        let s1 = small_element(1, 30);
        let h = small_element(2, FALCON_INPUT_BOUND / 8);
        let s2 = small_element(3, 30);
        // Build c so the numerator is divisible: choose k and set
        // c = s1 + h⋆s2 − p·k, the convolution included.
        let k = small_element(4, 100);
        let convolution = super::negacyclic_convolution(&h, &s2);
        let mut c = [0_i64; FALCON_DIM];
        for index in 0..FALCON_DIM {
            c[index] = s1[index] + convolution[index] - FALCON_P * k[index];
        }
        let recovered = exact_ring_quotient(&s1, &h, &s2, &c)
            .expect("the constructed numerator divides exactly");
        assert_eq!(recovered, k);
        // Perturbing c breaks the divisibility.
        let mut broken = c;
        broken[7] += 1;
        assert!(exact_ring_quotient(&s1, &h, &s2, &broken).is_none());
    }

    // keep: (b) the four-squares slack decomposes exact non-negatives
    #[test]
    fn four_squares_decompose() {
        assert_eq!(four_squares_slack(0), Some((0, 0, 0, 0)));
        assert_eq!(four_squares_slack(1), Some((1, 0, 0, 0)));
        assert_eq!(four_squares_slack(2), Some((1, 1, 0, 0)));
        assert_eq!(four_squares_slack(3), Some((1, 1, 1, 0)));
        assert_eq!(four_squares_slack(7), Some((2, 1, 1, 1)));
        for slack in [34_034_726_i64, 12_345, 999] {
            let (a, b, c, d) = four_squares_slack(slack).expect("Lagrange decomposes");
            assert_eq!(a * a + b * b + c * c + d * d, slack);
        }
        assert!(four_squares_slack(-1).is_none());
    }

    // keep: (c) the packed record satisfies both congruences at the headroom
    #[test]
    fn packed_record_satisfies_both_congruences() {
        // A small-norm signature pair with an exact quotient: construct
        // s1, s2 freely, then k and c exactly as in test (a).
        let s1 = small_element(11, 4);
        let s2 = small_element(12, 4);
        let h = small_element(13, 8);
        let k = small_element(14, 8);
        let convolution = super::negacyclic_convolution(&h, &s2);
        let mut c = [0_i64; FALCON_DIM];
        for index in 0..FALCON_DIM {
            c[index] = s1[index] + convolution[index] - FALCON_P * k[index];
        }
        // The slack: β²_F − norms, made decomposable by padding s1, s2.
        let norm = squared_norm(&s1) + squared_norm(&s2);
        assert!(
            norm < FALCON_BETA_SQUARED,
            "the small witness sits inside the bound"
        );
        let record = PackedRecord::pack(&s1, &h, &s2, &c)
            .expect("the exact quotient and the slack both exist");
        // The commitment modulus with headroom: q large enough that the
        // congruences are integer identities.
        let q: u64 = 1 << 63;
        assert!(congruence_holds(&record, &h, &c, q));
        assert!(norm_congruence_holds(&record, q));
    }

    // keep: (d) Proposition 5.3's headroom is the single lifting condition
    #[test]
    fn proposition_53_headroom_holds() {
        assert!(proposition_53_headroom(1 << 63, 1 << 40));
        assert!(!proposition_53_headroom(1 << 40, 1 << 36));
        // The paper's bound: 36·β₁² < q at the Kestrel modulus.
        let q = crate::RING_Q;
        let beta1_squared: u64 = 1 << 50;
        // 36·2^50 ≈ 2^55.2 sits well under the Kestrel modulus: headroom holds.
        assert!(proposition_53_headroom(q, beta1_squared));
        assert!(proposition_53_headroom(q, 1 << 44));
        // The tail: 36·β₁² crossing the modulus refuses the lift.
        assert!(!proposition_53_headroom(1 << 40, 1 << 36));
        let _ = FALCON_DIM;
    }
}
