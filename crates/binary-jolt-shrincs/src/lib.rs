//! The SHRINCS/SHA-256 signature-aggregation benchmark: hash-based
//! one-time signatures and their quasi-aggregation through the
//! compression proofs.
//!
//! [`crate::ots`] is the signature layer — the classic Winternitz
//! structure over the one-compression SHA-256, every chain link exactly
//! one instance of the fixed compression netlist — and
//! [`crate::aggregate`] is the aggregation lane: one Virtual Spartan
//! proof over the whole batch of links, one BinaryRouter routing check
//! of the chaining — continuation blocks routed from predecessor
//! outputs, chain heads and ends the public signature and key chunks'
//! extension constants — and the digest relation public. The aggregate
//! verification replaces `≈ 510·N` recomputed links with the two
//! sum-check walks plus the caller's authentications; the trade is
//! measured, not promised, and the benchmark reports the crossover.
//!
//! # Security
//!
//! The reductions are completeness- and soundness-critical protocols
//! without a Fiat-Shamir analysis: the [`aggregate::Challenger`]
//! contract is the caller's, as in the Keccak and SHA-256 GKR crates.
//! The openings are ordinary multilinear evaluations the caller
//! authenticates against its commitment; the tests and the benchmark
//! stand the flat boundary table in for the commitment oracle. The
//! scheme layer rides the ROM with the classic W-OTS structure — no
//! W-OTS+ address-keyed tweaks — and the one-time discipline is the
//! caller's. No PCS is supplied.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

mod error;
pub mod aggregate;
pub mod ots;

pub use error::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
pub use ots::{
    chain, chunk_values, digest, h1, h1_input, h1_words, pad_block, verify, verify_batch,
    PrivateKey, PublicKey, Signature, CHUNKS, CHUNK_BYTES, STEPS, W,
};
pub use aggregate::{
    chain_links, prove_aggregate, verify_aggregate, Aggregate, AggregateClaims, AggregateProof,
    Item, Link, Challenger,
};
#[cfg(feature = "test-utils")]
pub use aggregate::test_challenger::TestChallenger;

/// Largest supported aggregate batch dimension, in powers of two.
pub const MAX_LOG_INSTANCES: usize = 26;
