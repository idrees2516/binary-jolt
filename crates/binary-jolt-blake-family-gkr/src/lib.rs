//! The BLAKE family's carry-hint compression netlists and their layered GKR
//! reduction over GF(2^128).
//!
//! This crate carries the BLAKE family the book's `More precompiles` chapter
//! designs: BLAKE2s, BLAKE3 and BLAKE2b/BLAKE2F — the EIP-152 precompile at
//! 0x09 — over one shared, parameterized netlist and reduction. The family
//! shares one G mixing function at word level; the members differ in the word
//! width (32 or 64), the round count (10, 7 or EIP-152's variable), the
//! rotations, the message schedule and the initialisation and finalization,
//! which [`params::FamilyParams`] records and [`build`] reads.
//!
//! # Model
//!
//! Every sum is checked, never computed — the carry-hint zerocheck the book
//! recommends over the ripple-carry GKR layer: a two-addend sum
//! `s = x + y mod 2^w` is checked by the linear carry vector
//! `c_i = s_i ⊕ x_i ⊕ y_i` with `c_0 = 0` and one AND per bit below the top;
//! a three-addend sum by one carry-save adder and the same check. The record
//! commits the four sums of every G call (`s1..s4`): 320 words per BLAKE2s
//! compression, 224 per BLAKE3, 32 per BLAKE2F round row. The XORs and
//! rotations are affine forms over the committed bits — they fold into the
//! lincheck — so the netlist has depth two for every member.
//!
//! The reduction is [`binary-jolt-word-gkr`]'s layered GKR, generalized to
//! both word widths: per layer one cubic sumcheck over the (instance, gate)
//! space and one final quadratic sumcheck that collapses the boundary claims
//! into a single point opening on the table `Q`.
//!
//! # The BLAKE2F row and the 512-word bound
//!
//! EIP-152's variable round count gets the single-round row design: one
//! netlist per round variant (twelve, one per `σ` row) whose boundary carries
//! the state entering and leaving, so a call of `rounds` rounds chains
//! `rounds` rows through the port-call ABI — the cost is linear in the count.
//! The compression boundaries of BLAKE2s (356 words) and BLAKE3 (260) and the
//! round row (80) all stay under the port table's 512-word bound.
//!
//! # References
//!
//! [`blake2s`] and [`blake3`] hold the honest references and the multi-block
//! digest and chunk-tree hash; [`blake2b`] holds EIP-152's `F`, its 213-byte
//! wire form and the round chaining. The tests verify the references against
//! the `blake2` and `blake3` crates and EIP-152's own vectors, and the
//! netlists against the book's counts.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`word_gkr::Challenger`] contract is the
//! caller's, as in the Keccak and SHA-256 GKR crates. The netlist soundness
//! argument — an assignment passing every check equals the honest compression
//! — is the Lean development's composition theorem.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

pub mod params;

pub mod blake2b;
pub mod blake2s;
pub mod blake3;
pub mod build;
/// The family's error type.
pub mod error;
pub mod witness;

pub use error::FamilyError;

/// The transcript domain labels of the family's batches.
pub mod domains {
    /// The BLAKE2s compression batch.
    pub const BLAKE2S: &[u8] = b"binary-jolt-blake2s-gkr-v1";
    /// The BLAKE3 compression batch.
    pub const BLAKE3: &[u8] = b"binary-jolt-blake3-gkr-v1";
    /// The BLAKE2F round batch, one per `σ` variant.
    pub const BLAKE2F_ROUND: &[u8] = b"binary-jolt-blake2f-round-gkr-v1";
}
