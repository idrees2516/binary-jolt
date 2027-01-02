//! The RIPEMD-160 compression netlist and its layered GKR reduction over
//! GF(2^128) — the circuit for the EVM's `0x03` precompile.
//!
//! This crate is the third item of the precompile family on the shared kernel
//! (`binary-jolt-precompile-gkr`), after the SHA-256 crate that carries its own
//! specialized reduction: the fixed RIPEMD-160 compression netlist, its honest
//! reference and witness generation, and the reduction over batches of calls. The
//! record commits the two parallel lines' eighty step sums each (160 words, 5,120
//! advice bits); every register at every step entry is a composition of
//! `ROTL^10`s of older sums and the chaining value, so every checked sum reads only
//! committed words and constants through affine forms, and the netlist checks all
//! 160 steps side by side at depth 4 (the netlist test's own pinned depth; this header previously said 3).
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`sumcheck::Challenger`] contract is the caller's, as
//! in the Keccak GKR. The returned [`sumcheck::Opening`] is an ordinary multilinear
//! evaluation of `Q`; authenticate it before accepting. No PCS is supplied. The
//! netlist soundness argument — an assignment passing every check equals the honest
//! compression — follows the SHA-256 development's form and is the Lean
//! development's to carry.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

pub mod ripemd160;
pub mod sumcheck;
pub mod witness;

pub use binary_jolt_precompile_gkr::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
#[cfg(feature = "test-utils")]
pub use sumcheck::test_challenger::TestChallenger;
pub use sumcheck::{prove, prove_timed, verify, Challenger, Opening, Proof};
pub use binary_jolt_precompile_gkr::Timings;
pub use witness::{generate_honest, CompressInput};

/// The transcript domain label.
pub const RIPEMD160_GKR_DOMAIN: &[u8] = b"binary-jolt-ripemd160-gkr-v1";

/// The record's word count, one instance's row of the boundary table.
pub use ripemd160::BOUNDARY_WORDS;
pub use ripemd160::{T_LEFT, T_RIGHT, W_LEFT, W_RIGHT};
