//! The Frobenius powers on GF(2^128).
//!
//! The map `x ↦ x^{2^k}` — the `k`-th Frobenius power — is a field
//! automorphism of GF(2^128): it is additive, because the characteristic is
//! two, and multiplicative, because it fixes every element of GF(2):
//!
//! ```text
//!     (x + y)^{2^k} = x^{2^k} + y^{2^k}        (additive)
//!     (x · y)^{2^k} = x^{2^k} · y^{2^k}        (multiplicative)
//! ```
//!
//! Both identities are exact, with no error term, and they are the whole
//! soundness basis of the fold: [`frobenius`] computes the power by `k`
//! squarings — squaring is the F_2-linear spread on the field's polynomial
//! basis — and the tests check both identities on random pairs. The
//! [`crate::twist`] diagonal is the Frobenius orbit of one challenge, and
//! the [`crate::shout`] fold combines the word level's residual table with
//! its Frobenius images through these exact identities.

use crate::F128;

/// The Frobenius power `σ_k(x) = x^{2^k}`, by `k` squarings.
#[must_use]
pub fn frobenius(x: F128, k: usize) -> F128 {
    let mut acc = x;
    for _ in 0..k {
        acc = acc * acc;
    }
    acc
}

/// The Frobenius orbit of one challenge: `σ_0(β), σ_1(β), …, σ_{k-1}(β)`.
#[must_use]
pub fn orbit(beta: &F128, k: usize) -> Vec<F128> {
    (0..k).map(|j| frobenius(*beta, j)).collect()
}
