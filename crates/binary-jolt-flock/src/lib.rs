//! Flock zero-check kernels and the flat reduction of the fixed netlists
//! over GF(2^128).
//!
//! This crate holds the flat-constraint path of the book's precompile
//! chapter: [`crate::zerocheck`] is the reusable kernel that proves a
//! residual table vanishes on its Boolean cube — the claimed sum zero, the
//! weight the public equality table `eq(τ, ·)`, the round-zero products
//! through the RMFE-packed kernel — and [`crate::flock`] is the flat
//! reduction of the netlist families built from it: five independent
//! zero-checks, one per layer, every claim decomposed onto the flat table of
//! boundary and wire bits, and one final batching sum-check that leaves a
//! single opening for the caller's commitment scheme to authenticate.
//! [`crate::keccak`] is the Keccak-f[1600] Boolean netlist family;
//! [`crate::queue`] is the batch-Boolean proving backend behind the
//! SHA-256, Keccak-f[1600] and Merkle-step port-call queues, so repeated
//! compressions, permutations and updates amortize the per-run costs; and
//! `crate::stream` (the `stream-sumcheck` feature) is the memory-bounded
//! batch schedule that keeps large queues' residency inside a byte budget.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`zerocheck::Challenger`] contract is the
//! caller's, as in the Keccak and SHA-256 GKR crates. The flat table the
//! protocol opens contains the wire bits, about four times the layered GKR's
//! boundary; that is this design's own cost and the report states it. No PCS
//! is supplied.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

mod error;
pub mod flock;
pub mod keccak;
pub mod queue;
#[cfg(feature = "stream-sumcheck")]
pub mod stream;
pub mod zerocheck;

pub use binary_jolt_sha256_gkr::witness::{
    generate_honest, Boundary, CompressInput, HonestWitness,
};
pub use error::{ProveError, ShapeError, VerifierError};
#[cfg(feature = "test-utils")]
pub use flock::test_challenger::TestChallenger;
pub use flock::{prove, prove_timed, verify, FinalProof, LayerProof, Opening, Proof, Timings};
pub use jolt_field::F128;
pub use queue::{generate_queue_witness, PortCall, PortCallQueue, QueueProof, QueueWitness};
pub use zerocheck::{prove_zerocheck, verify_zerocheck, Challenger, ZerocheckProof};

/// Largest supported batch dimension, in powers of two.
pub const MAX_LOG_INSTANCES: usize = 26;
