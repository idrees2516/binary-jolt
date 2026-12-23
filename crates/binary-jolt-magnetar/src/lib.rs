//! The dual SIMD R1CS of the fixed netlists and its Virtual Spartan reduction
//! over GF(2^128).
//!
//! This crate holds the Magnetar-shaped flat view of the fixed SHA-256
//! compression netlist: the netlist's gates as the rows of one R1CS over the
//! shared bit-value witness ([`crate::r1cs`]), and the Spartan-shaped protocol
//! that folds it ([`crate::virtual`]). The outer sum-check is the book's
//! `spartan.outer` batch on this netlist — one zero-check of degree 3 over the
//! (instance, row) cube, the row variables binding first, the instance
//! challenges drawn last — and it leaves the claims on virtual columns, forms
//! over the flat witness that nothing commits. The single inner sum-check
//! over the flat witness table absorbs them and ends in one opening.
//!
//! The word level of the dual model is the packing: one `u16` word holds the
//! same coordinate's bit for sixteen consecutive instances — one power-of-two
//! subcube of the instance cube — and the prover's round-zero products ride
//! the RMFE-packed kernel the SHA-256 crate ships, sixteen cells per field
//! multiplication, exactly where the packing is exact. A sound word-level
//! outer of its own needs the embedding's error analysis and stays a recorded
//! open item; the README has the account.
//!
//! # Model
//!
//! The witness is the flat bit table `W(instance, coordinate)`: the boundary
//! bits, the wire bits of every layer's bus, and the constant, in that order.
//! A row of the R1CS is one netlist gate: `a·b ⊕ c ⊕ o = 0` with `a`, `b` and
//! `c` the gate's affine forms over the coordinates and `o` the output wire's
//! bit — the gate's own coordinate in the `C` row. A gate with a constant `b`
//! form rides the constant coordinate as its `B` row, so wire and check
//! gates are rows of one shape. The statement proved is: every row holds for
//! every instance of the padded batch.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`virtual::Challenger`] contract is the caller's,
//! as in the Keccak and SHA-256 GKR crates. The returned
//! [`virtual::Opening`] is an ordinary multilinear evaluation of the flat
//! witness table `W`; authenticate it before accepting. No PCS is supplied.
//! The flat table includes the wire bits, so the caller commits about four
//! times the bits the layered GKR's boundary does; that is this design's own
//! cost and the report states it.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

mod error;
pub mod r1cs;
pub mod virtual_spartan;

pub use binary_jolt_sha256_gkr::witness::{
    generate_honest, Boundary, CompressInput, HonestWitness,
};
pub use error::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
pub use r1cs::{DualR1cs, SEGMENT};
#[cfg(feature = "test-utils")]
pub use virtual_spartan::test_challenger::TestChallenger;
pub use virtual_spartan::{
    prove, prove_timed, verify, Challenger, InnerProof, Opening, OuterProof, Proof, Timings,
};

/// Largest supported batch dimension, in powers of two.
pub const MAX_LOG_INSTANCES: usize = 26;
