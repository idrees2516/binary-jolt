//! Honest witnesses: the boundary table of a batch of precompile calls.
//!
//! One instance contributes its own row of words — the width each circuit's record
//! commits, not a fixed size — and the caller commits them as the bit table
//! `Q(instance, word, bit)` with least-significant bits first, zero-padded to 256
//! words per instance so the table has `log_instances + 13` coordinates whatever the
//! circuit's word count.

use crate::error::ProveError;
use crate::{BOUNDARY_TABLE_BITS, F128};

/// The boundary words of a batch, one row per instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Boundary {
    /// `words[instance]` is that instance's row; all rows share the circuit's
    /// word count.
    pub words: Vec<Vec<u32>>,
}

/// An honest boundary: every row is a call's committed record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HonestWitness {
    /// The batch's boundary words.
    pub boundary: Boundary,
}

impl Boundary {
    /// The bit table `Q(instance, word, bit)` as field elements, each instance's
    /// words with the least significant bit of each word first and the row
    /// zero-padded to 256 words.
    #[must_use]
    pub fn bit_table(&self, log_instances: usize) -> Vec<F128> {
        let n = 1usize << log_instances;
        let padded_bits = BOUNDARY_TABLE_BITS;
        let mut table = vec![F128::from_raw(0); n * padded_bits];
        for (i, row) in self.words.iter().enumerate() {
            for (word, value) in row.iter().enumerate() {
                for bit in 0..32 {
                    table[i * padded_bits + word * 32 + bit] =
                        F128::from_raw(u128::from((value >> bit) & 1));
                }
            }
        }
        table
    }
}

impl HonestWitness {
    /// The circuit's word count, the width every row shares.
    ///
    /// # Errors
    /// Returns [`ProveError::InputLength`] when the rows disagree or the batch is
    /// empty; a batch always commits at least one row (the padding instance).
    pub fn word_count(&self) -> Result<usize, ProveError> {
        let Some(first) = self.boundary.words.first() else {
            return Err(ProveError::InputLength);
        };
        let width = first.len();
        if self.boundary.words.iter().any(|row| row.len() != width) {
            return Err(ProveError::InputLength);
        }
        Ok(width)
    }
}
