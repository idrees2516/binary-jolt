//! The BinaryRouter's sparse routing tensor and the routed flat reduction.
//!
//! This crate holds Magnetar's router on the fixed SHA-256 compression
//! netlist: the netlist's wiring as a sparse routing tensor ([`tensor`]) and
//! the routed reduction ([`routed`]) that folds the flat statement to one
//! opening on the boundary table alone. The wire bits the flat paths commit
//! become routed columns — virtual, defined through the tensor's two
//! families — so the caller's commitment covers exactly the boundary bits
//! the layered GKR commits.
//!
//! # Model
//!
//! See [`tensor`] for the routing tensor's two families — `R_sh`, the
//! shift-extension entries routing the wire terms, and `R_st`, the
//! subword-storage entries routing the boundary terms by their low-order
//! address, keyed by `Inc` in the packed view. The routed reduction proves
//! the check gates' residuals vanish over the padded batch, then walks the
//! layer stages deepest-first: each stage's claims decompose through the
//! tensor onto the sources — the boundary bits — and onto the shallower
//! routed columns, and the next stage certifies those. The final batching
//! sum-check over the boundary table absorbs every source claim and ends in
//! one ordinary multilinear opening.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`routed::Challenger`] contract is the
//! caller's, as in the Keccak and SHA-256 GKR crates. The returned
//! [`routed::Opening`] is an ordinary multilinear evaluation of the boundary
//! table; authenticate it before accepting. No PCS is supplied.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

mod error;
pub mod routed;
pub mod tensor;

pub use error::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
#[cfg(feature = "test-utils")]
pub use routed::test_challenger::TestChallenger;
pub use routed::{prove, prove_timed, verify, Challenger, Opening, Proof, Timings};
pub use tensor::{Entry, Family, RoutingTensor, Stage, SubwordWalk, SEGMENT};

pub use binary_jolt_sha256_gkr::witness::{
    generate_honest, Boundary, CompressInput, HonestWitness,
};

/// Largest supported batch dimension, in powers of two.
pub const MAX_LOG_INSTANCES: usize = 26;
