//! Honest witnesses: the boundary table of a batch of compressions.
//!
//! One instance contributes 208 words: the chaining value at words 0..8, the block at
//! words 8..24, the advice `a_1..a_64`, `e_1..e_64`, `W_16..W_63` at words 24..200 and
//! the outputs at words 200..208. The caller commits these words as the bit table
//! `Q(instance, word, bit)` with least-significant bits first, zero-padded to 256 words
//! so the table has `log_instances + 13` coordinates.

use crate::error::ProveError;
use crate::sha256::{compress, IV};
use crate::{BOUNDARY_WORDS, F128};

/// One compression call: a chaining value and a block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressInput {
    /// The input chaining value.
    pub cv: [u32; 8],
    /// The message block, big-endian words.
    pub block: [u32; 16],
}

/// The boundary words of a batch, one row of 208 words per instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Boundary {
    /// `words[instance]` is that instance's 208 words.
    pub words: Vec<[u32; BOUNDARY_WORDS]>,
}

/// An honest boundary: every row is a compression's committed sequences.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HonestWitness {
    /// The batch's boundary words.
    pub boundary: Boundary,
}

impl Boundary {
    /// The bit table `Q(instance, word, bit)` as field elements, each instance's
    /// `BOUNDARY_BITS` bits with the least significant bit of each word first and the
    /// word row zero-padded to 256 words.
    #[must_use]
    pub fn bit_table(&self, log_instances: usize) -> Vec<F128> {
        let n = 1usize << log_instances;
        let padded_bits = 256 * 32;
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

/// Generate the honest boundary for a batch of `2^log_instances` compressions.
///
/// Instances beyond the input list compress the initial chaining value under a zero
/// block, the padding the protocol treats like any honest call.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more inputs than instances are supplied.
pub fn generate_honest(
    log_instances: usize,
    inputs: &[CompressInput],
) -> Result<HonestWitness, ProveError> {
    let n = 1usize << log_instances;
    if inputs.len() > n {
        return Err(ProveError::InputLength);
    }
    let mut rows = Vec::new();
    rows.try_reserve_exact(n).map_err(|_| ProveError::Memory)?;
    for i in 0..n {
        let input = inputs.get(i).cloned().unwrap_or(CompressInput {
            cv: IV,
            block: [0; 16],
        });
        let trace = compress(&input.cv, &input.block);
        let mut row = [0u32; BOUNDARY_WORDS];
        row[..8].copy_from_slice(&input.cv);
        row[8..24].copy_from_slice(&input.block);
        row[24..88].copy_from_slice(&trace.a);
        row[88..152].copy_from_slice(&trace.e);
        row[152..200].copy_from_slice(&trace.w[16..64]);
        row[200..208].copy_from_slice(&trace.out);
        rows.push(row);
    }
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}
