//! The shared GKR kernel of the precompile family: a fixed netlist and its layered
//! reduction over GF(2^128).
//!
//! This crate holds the machinery every precompile circuit of the family shares
//! (the book's design: `docs/book/src/future/precompiles.md`): the layered netlist
//! model — AND gates between GF(2)-affine maps over one boundary of words — and the
//! layered GKR reduction that proves a committed boundary follows the netlist. Each
//! circuit crate (`binary-jolt-ripemd160-gkr` for the EIP-152 compression,
//! `binary-jolt-modexp-gkr` for the EIP-198 modular multiplication step,
//! `binary-jolt-kzg-gkr` for the EIP-4844 polynomial-side kernel) supplies its own
//! honest reference, fixed netlist, boundary layout and witness generation, and
//! calls this kernel's [`sumcheck`] with them.
//!
//! # Model
//!
//! A netlist has one boundary of words and `depth` layers of gates. A gate computes
//! `o = a·b ⊕ c` where `a`, `b` and `c` are affine forms over the boundary bits and
//! the wires of shallower layers; a gate with `out = Some` contributes a wire to its
//! layer's bus, a gate with `out = None` is a check gate whose value the protocol
//! constrains to zero. The first SHA-256 crate
//! (`crates/binary-jolt-sha256-gkr`) carries its own specialized copy of the same
//! reduction, the model this kernel generalizes.
//!
//! # Reduction
//!
//! [`sumcheck`] reduces "the committed boundary follows the netlist" to one opening
//! on `Q`: per layer one cubic sumcheck over (instance, gate) indices with a weight
//! table that mixes the residual zero-tests of the layer's check gates with the
//! claims absorbed from the layers above, and one final sumcheck that collapses the
//! boundary claims into a single point opening. The round computation is the
//! straightforward table-folding version, deliberately clear over fast;
//! [`packed`] and [`rmfe`] port the Keccak GKR's reverse multiplication-friendly
//! embedding so the AND products of the heaviest round ride sixteen gates per field
//! multiplication.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`sumcheck::Challenger`] contract is the caller's, as
//! in the Keccak GKR. The returned [`sumcheck::Opening`] is an ordinary multilinear
//! evaluation of `Q`; authenticate it before accepting. No PCS is supplied. The
//! netlist soundness argument — an assignment passing every check equals the
//! honest computation — is each circuit's Lean development (`BinaryJoltQed/Piop`).
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

mod error;
pub mod netlist;
pub mod packed;
pub mod rmfe;
pub mod sumcheck;
pub mod mul_netlist;
pub mod witness;

pub use error::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
#[cfg(feature = "test-utils")]
pub use sumcheck::test_challenger::TestChallenger;
pub use sumcheck::{prove, prove_timed, verify, Challenger, Opening, Proof, Timings};
pub use mul_netlist::{mod_mul_netlist, ModMulLayout};
pub use netlist::Netlist;
pub use witness::{Boundary, HonestWitness};

/// Largest supported batch dimension, in powers of two.
pub const MAX_LOG_INSTANCES: usize = 26;

/// The padded word width of the boundary table `Q`, shared by every circuit of
/// the family: each instance's words zero-pad to this width so the table has
/// exactly `log_instances + 13` coordinates whatever the circuit's own word
/// count.
pub const BOUNDARY_TABLE_WORDS: usize = 512;

/// The bits of one padded boundary row, the width of the table `Q`.
pub const BOUNDARY_TABLE_BITS: usize = BOUNDARY_TABLE_WORDS * 32;

/// The coordinates of the padded boundary table: `log2(BOUNDARY_TABLE_BITS)`.
pub const BOUNDARY_COORDS: usize = 14;
