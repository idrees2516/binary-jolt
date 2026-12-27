//! The Frobenius folding algebra and the BinaryTwist/BinaryShout batched
//! checks over GF(2^128).
//!
//! This crate holds the Part 1D pieces of the Magnetar packing family:
//!
//! - [`crate::frobenius`] is the folding algebra: the Frobenius
//!   automorphisms `σ_k(x) = x^(2^k)` of `GF(2^128)` as GF(2)-linear maps,
//!   with the composition table and the order facts the folding schedules
//!   read. The automorphisms are exact — linearity, multiplicativity and
//!   the composition law hold as identities of the field — and the module
//!   tests each of them directly.
//! - [`crate::shout`] is **BinaryShout**: the batched vanishing check. `m`
//!   residual tables over one cube are placed on the aligned subcubes of
//!   one combined cube — selector block first, member block after — and a
//!   single degree-2 sum-check proves every table vanishes, leaving one
//!   opening of the placed table instead of `m` walks with `m` openings.
//! - [`crate::twist`] is **BinaryTwist**: the batched evaluation check. `m`
//!   multilinear evaluation claims — tables at *distinct* points, the shape
//!   the aggregate lane's leftover openings have — ride one degree-2
//!   sum-check that moves every claim to the walk's common bound point, and
//!   the second-stage fold gathers the moved claims into one opening of the
//!   challenge-weighted member combination.
//!
//! The checks are the reduction layer's own: the summands are
//! `eq(τ, ·)`-weighted products of multilinear tables, the round messages
//! are the `[c0, c1, c2]` coefficients the family's verifiers balance, and
//! the transcripts ride the caller's challenger.
//!
//! # Security
//!
//! The checks are completeness- and soundness-critical protocols without a
//! Fiat-Shamir analysis: the [`twist::Challenger`] and
//! [`shout::Challenger`] contracts are the caller's, as in the Keccak and
//! SHA-256 GKR crates. The openings the checks leave are ordinary
//! multilinear evaluations of the caller's tables — the placed table for
//! the shout, the challenge-weighted member combination for the twist — and
//! the caller authenticates them against its commitment before accepting.
//! No PCS is supplied.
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

/// Largest supported member count of one batch, in powers of two.
pub const MAX_LOG_MEMBERS: usize = 20;
/// The field's extension degree: `σ_128` is the identity.
pub const EXTENSION_DEGREE: u8 = 128;

/// The extension degree as a plain index width.
const DEGREE: usize = EXTENSION_DEGREE as usize;
