//! The BinaryRouter: the sparse routing tensors and their routing checks
//! over GF(2^128).
//!
//! This crate holds the Magnetar paper's router piece for the fixed
//! netlists: [`crate::tensor`] is the sparse routing tensor itself — every
//! target bit's single read, from a source bit or a public extension
//! constant — with the two families as constructors: the shift extension
//! `R_sh`, the word rotations and shifts the SHA-256 netlist's σ and Σ
//! forms ride, and the sub-word store `R_st`, the addressed word's stored
//! span reading the store's data bits with the low-address `Inc` marks
//! keying the store order. [`crate::routing`] is the routing check: one
//! degree-2 zero-check over the target cube — the claimed total zero, the
//! public equality weight, the summand `eq(τ, ·)·(T ⊕ V)` with the routed
//! table `V` the prover materializes — followed by the degree-2 source
//! fold that discharges the routed claim and ends in the ordinary
//! multilinear opening of the source table, the caller's to authenticate.
//! The `Inc` marks advance one one-hot row at a time; the timeline's
//! increment check is one more degree-2 zero-check of the residual
/// `marks' ⊕ marks ⊕ hit_row`.
//!
//! The routing checks' round-zero paths are exact without field
//! multiplications — the summands' non-`eq` factors are bits, so their
//! products with the weight are conditional adds in characteristic two —
//! and the deeper rounds run the clear table-folding arithmetic.
//!
//! # Model
//!
//! Both sides construct the same routing from the public word shape, the
//! public store plan or the public endpoint constants; the prover then
//! proves its target table is the routing of its source table, and the
//! verifier walks the same transcript. The target and source tables are
//! powers of two long, least significant bit first.
//!
//! # Security
//!
//! The checks are completeness- and soundness-critical protocols without a
//! Fiat-Shamir analysis: the [`routing::Challenger`] contract is the
//! caller's, as in the Keccak and SHA-256 GKR crates. The returned
//! [`routing::RoutingClaims`] are ordinary multilinear evaluations of the
//! caller's tables — the target at the outer point, the source at the fold
//! point — and the increment residual's claim is zero; authenticate them
//! before accepting. No PCS is supplied.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

mod error;
pub mod routing;
pub mod tensor;

pub use error::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
#[cfg(feature = "test-utils")]
pub use routing::test_challenger::TestChallenger;
pub use routing::{
    prove_inc, prove_routing, verify_inc, verify_routing, Challenger, IncClaims, IncProof,
    RoutingClaims, RoutingProof,
};
pub use tensor::{IncTimeline, RoutingTable, ShiftKind};
