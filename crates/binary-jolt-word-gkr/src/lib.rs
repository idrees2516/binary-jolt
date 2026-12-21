//! Word-oriented carry-hint netlists and their layered GKR reduction over GF(2^128).
//!
//! This crate generalises the fixed netlist and reduction of
//! [`binary-jolt-sha256-gkr`] from the SHA-256 compression's shape to the word
//! width and boundary of every precompile family the book's `More precompiles`
//! chapter designs: BLAKE2s, BLAKE3 and BLAKE2b/BLAKE2F at sixty-four bits,
//! RIPEMD-160 at thirty-two, and the big-integer families' limb checks.
//!
//! # Model
//!
//! [`netlist`] holds the family's circuit: a boundary of `word_bits`-wide
//! words and layers of gates `o = a·b ⊕ c` over GF(2)-affine forms in the
//! boundary bits and shallower wires, the same model as the SHA-256 and Keccak
//! GKR crates with the word width free. A family commits one boundary row per
//! call as the bit table `Q(instance, word, bit)`, least significant bits
//! first, the words zero-padded to a power of two.
//!
//! # Reduction
//!
//! [`sumcheck`] reduces "the committed boundary follows the netlist" to one
//! opening on `Q`: per layer one cubic sumcheck over the (instance, gate)
//! indices with a weight table that gamma-mixes the residual zero-tests of the
//! layer's check gates with the claims absorbed from the layers above, and one
//! final quadratic sumcheck that collapses the boundary claims into a single
//! point opening. The protocol, challenger contract and proof shapes are
//! `binary-jolt-sha256-gkr`'s; the family supplies its netlist and its
//! transcript domain label.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`sumcheck::Challenger`] contract is the caller's,
//! as in the Keccak and SHA-256 GKR crates. The returned [`sumcheck::Opening`]
//! is an ordinary multilinear evaluation of `Q`; authenticate it before
//! accepting. No PCS is supplied.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

mod error;
pub mod netlist;
pub mod sumcheck;

pub use error::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
#[cfg(feature = "test-utils")]
pub use sumcheck::test_challenger::TestChallenger;
pub use sumcheck::{prove, verify, Challenger, Opening, Proof};

/// One boundary row of a batch: the words every instance commits, each below
/// the family's word width.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Boundary {
    /// `words[instance]` is that instance's boundary row.
    pub words: Vec<Vec<u64>>,
}

impl Boundary {
    /// The bit table `Q(instance, word, bit)` as field elements, each
    /// instance's bits with the least significant bit of each word first and
    /// the word row zero-padded to a power-of-two word count.
    #[must_use]
    pub fn bit_table(&self, word_bits: usize) -> Vec<F128> {
        let padded_bits = self
            .words
            .first()
            .map_or(0, |row| row.len())
            .next_power_of_two()
            * word_bits;
        let mut table = vec![F128::from_raw(0); self.words.len() * padded_bits];
        for (i, row) in self.words.iter().enumerate() {
            for (word, value) in row.iter().enumerate() {
                for bit in 0..word_bits {
                    table[i * padded_bits + word * word_bits + bit] =
                        F128::from_raw(u128::from((value >> bit) & 1));
                }
            }
        }
        table
    }
}

/// Largest supported batch dimension, in powers of two.
pub const MAX_LOG_INSTANCES: usize = 26;
