//! The Frobenius fold of the dual SIMD flavors: BinaryTwist and BinaryShout.
//!
//! This crate holds Magnetar's folding on the fixed SHA-256 compression
//! netlist: the Frobenius powers on GF(2^128) ([`frobenius`]), the twist
//! diagonal built from one challenge's orbit ([`twist`]), and the shouted
//! fold — the Frobenius-folded zero-check of the dual flavors' word level
//! ([`shout`]).
//!
//! # Model
//!
//! The word level of the dual SIMD model packs one `u16` word with the same
//! coordinate's residual bit for the sixteen instances of a segment, and its
//! residual table — the packed residual — is the exact packing of the
//! sixteen bit residuals: the projection of the packed product through the
//! RMFE kernel, XOR the packed affine-output column. The shouted fold runs
//! the word level's zero-check on a cube sixteen times smaller than the bit
//! level's, with the residual's Frobenius images challenge-weighted into one
//! folded table; the `σ_0 = id` term anchors the fold, so the folded check
//! certifies the packed residual vanishes on the whole cube through the
//! Frobenius identities alone — with no packing error analysis. The packed
//! residual vanishes exactly when the sixteen bit residuals do, so the
//! fold's statement is the bit level's statement on the word level's cube.
//!
//! # Security
//!
//! The fold is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`shout::Challenger`] contract is the caller's,
//! as in the Keccak and SHA-256 GKR crates. The fold's soundness rests on
//! the Frobenius identities — `(x + y)^{2^k} = x^{2^k} + y^{2^k}` and
//! `(x · y)^{2^k} = x^{2^k} · y^{2^k}`, both exact, both tested — and the
//! `σ_0` anchor's Schwartz-Zippel bound of `2^{-128}` over the fold's
//! challenges. The sum-check leaves the folded value and the packed
//! columns' evaluations at the bound point; the caller authenticates them
//! against its word-level view before accepting — the README records the
//! account and the open items. No PCS is supplied.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

mod error;
pub mod frobenius;
pub mod shout;
pub mod twist;

pub use error::{ProveError, VerifierError};
pub use jolt_field::F128;
#[cfg(feature = "test-utils")]
pub use shout::test_challenger::TestChallenger;
pub use shout::{
    prove, prove_timed, verify, Challenger, Opening, Proof, Timings, FOLD_POWERS, FROBENIUS_DOMAIN,
};

pub use binary_jolt_sha256_gkr::witness::{
    generate_honest, Boundary, CompressInput, HonestWitness,
};

/// Largest supported batch dimension, in powers of two.
pub const MAX_LOG_INSTANCES: usize = 26;
