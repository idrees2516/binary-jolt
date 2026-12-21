//! The polynomial-side kernel of the EVM's KZG point-evaluation precompile
//! (EIP-4844) and its layered GKR reduction over GF(2^128).
//!
//! The precompile's pairing check is the guest's; this crate proves the
//! polynomial arithmetic the proof's witness side consumes: the evaluation of
//! the committed polynomial at the challenge point over the BLS12-381 base
//! field, and the division relation the KZG quotient satisfies. Both run as
//! limb arithmetic over the family's checked modular multiplication — the
//! kernel's big-multiplication netlist at twelve 32-bit limbs, the field
//! modulus a boundary operand: the record commits the operands, the product,
//! the quotient and the remainder, `7·limbs` words, and the netlist checks the
//! two integer identities at the bit level.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`sumcheck::Challenger`] contract is the caller's, as
//! in the Keccak GKR. The returned [`sumcheck::Opening`] is an ordinary multilinear
//! evaluation of `Q`; authenticate it before accepting. No PCS is supplied.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

pub mod kzg;
pub mod sumcheck;
pub mod witness;

pub use binary_jolt_precompile_gkr::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
#[cfg(feature = "test-utils")]
pub use sumcheck::test_challenger::TestChallenger;
pub use sumcheck::{prove, prove_timed, verify, Challenger, Opening, Proof};
pub use witness::generate_honest;

/// The transcript domain label.
pub const KZG_GKR_DOMAIN: &[u8] = b"binary-jolt-kzg-gkr-v1";

/// The field-kernel circuit's word count, one instance's row of the boundary table.
pub use kzg::BOUNDARY_WORDS;
