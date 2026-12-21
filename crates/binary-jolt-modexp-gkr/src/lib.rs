//! The modular-multiplication step of the EVM's ModExp precompile (EIP-198) and
//! its layered GKR reduction over GF(2^128).
//!
//! The honest reference carries the EIP-198 semantics — the three sizes, the
//! big-endian operands, the edge rules — and the square-and-multiply walk over
//! 32-bit limbs. The GKR circuit proves the walk's core step, one modular
//! multiplication `R = A·B mod M` at 256 bits, through the kernel's
//! big-multiplication netlist: the record commits the operands, the product
//! `P = A·B`, the quotient `Q = P div M` and the remainder — `7·limbs` words,
//! nothing else — and the netlist checks the two integer identities
//! `P = A·B` and `P = Q·M + R` at the bit level, every operand bit pair one AND
//! gate and every sum a checked carry chain. The exponentiation chains the
//! steps through the port-call ABI; each square and each multiply is one record.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`sumcheck::Challenger`] contract is the caller's, as
//! in the Keccak GKR. The returned [`sumcheck::Opening`] is an ordinary multilinear
//! evaluation of `Q`; authenticate it before accepting. No PCS is supplied.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

pub mod modexp;
pub mod sumcheck;
pub mod witness;

pub use binary_jolt_precompile_gkr::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
#[cfg(feature = "test-utils")]
pub use sumcheck::test_challenger::TestChallenger;
pub use sumcheck::{prove, prove_timed, verify, Challenger, Opening, Proof};
pub use witness::generate_honest;

/// The transcript domain label.
pub const MODEXP_GKR_DOMAIN: &[u8] = b"binary-jolt-modexp-gkr-v1";

/// The step circuit's word count, one instance's row of the boundary table.
pub use modexp::BOUNDARY_WORDS;
