//! Fixed SHA-256 compression netlist and its layered GKR reduction over GF(2^128).
//!
//! This crate holds the first item the book's precompile design owes
//! (`docs/book/src/future/precompiles.md`): the fixed SHA-256 compression netlist. The record
//! commits `a_1..a_64`, `e_1..e_64` and the schedule words `W_16..W_63` (176 words, 5,632
//! advice bits), every sum is checked by carry relations instead of computed, and the circuit
//! checks all 64 rounds side by side at depth 5 with 24,552 ANDs: the trim drops the ANDs
//! whose product constrains a dropped carry-out, and the two carry-save gates per round
//! whose shifted inputs leave bit zero constant fold away entirely. The count matches the
//! design's own 24,552 exactly.
//!
//! # Model
//!
//! The netlist follows the model of [`binary-jolt-keccak-gkr`]: a batch of `2^n`
//! compressions, one committed boundary table `Q(instance, word, bit)` (LSB-first) per
//! witness, an instance point sampled after commitment, and a reduction whose returned
//! claims the caller authenticates with its commitment scheme. The circuit itself is a
//! layered netlist of AND gates between GF(2)-affine maps, generalising the Keccak GKR's
//! alternating linear/nonlinear layers: [`Netlist`] holds the boundary words and, per
//! layer, gates `o = a·b ⊕ c` where `a`, `b` and `c` are affine forms over the boundary
//! bits and the wires of shallower layers.
//!
//! # Reduction
//!
//! [`sumcheck`] reduces "the committed boundary follows the SHA-256 compression" to one
//! opening on `Q`: per layer one cubic sumcheck over (instance, gate) indices with a
//! weight table that mixes the residual zero-tests of the layer's check gates with the
//! claims absorbed from the layers above, and one final sumcheck that collapses the
//! boundary claims into a single point opening. The round computation is the
//! straightforward table-folding version, deliberately clear over fast;
//! [`rmfe`] and [`packed`] port the Keccak GKR's reverse multiplication-friendly
//! embedding so the AND products of the heaviest round and of witness evaluation ride
//! sixteen gates per field multiplication, the model for making wide layers
//! (2^16 instance-gate cells) competitive.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a Fiat-Shamir
//! analysis: the [`sumcheck::Challenger`] contract is the caller's, as in the Keccak
//! GKR. The returned [`sumcheck::Opening`] is an ordinary multilinear evaluation of `Q`;
//! authenticate it before accepting. No PCS is supplied. The netlist soundness argument
//! (an assignment passing every check equals the honest compression) is recorded in this
//! crate's README and left to the Lean development for proof.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

mod error;
pub mod netlist;
pub mod packed;
pub mod rmfe;
pub mod sha256;
pub mod sumcheck;
pub mod witness;

pub use error::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
#[cfg(feature = "test-utils")]
pub use sumcheck::test_challenger::TestChallenger;
pub use sumcheck::{verify, Challenger, Opening, Proof, SHA256_GKR_DOMAIN};
pub use witness::{generate_honest, Boundary, CompressInput, HonestWitness};

/// Words one compression commits and reads: 8 chaining words, 16 block words, 176 advice
/// words and 8 output words, 208 in all.
pub const BOUNDARY_WORDS: usize = sha256::BOUNDARY_WORDS;

/// Bits one boundary holds: `BOUNDARY_WORDS * 32`, the width of the table `Q`.
pub const BOUNDARY_BITS: usize = BOUNDARY_WORDS * 32;

/// Advice words the record commits: `a_1..a_64`, `e_1..e_64`, `W_16..W_63`.
pub const ADVICE_WORDS: usize = 176;

/// Advice bits the record commits.
pub const ADVICE_BITS: usize = ADVICE_WORDS * 32;

/// Largest supported batch dimension, in powers of two.
pub const MAX_LOG_INSTANCES: usize = 26;
