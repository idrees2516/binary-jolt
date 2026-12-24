//! Honest witnesses: the boundary table of a batch of compressions.
//!
//! One SHA-256 instance contributes 208 words: the chaining value at words 0..8,
//! the block at words 8..24, the advice `a_1..a_64`, `e_1..e_64`, `W_16..W_63`
//! at words 24..200 and the outputs at words 200..208. The rows are family
//! shaped — the BLAKE2s crate fills the same [`Boundary`] with its 355-word
//! rows through its own `generate_honest` — and the caller commits them as the
//! bit table `Q(instance, word, bit)` with least-significant bits first, each
//! row zero-padded to the netlist's padded word count so the table has a whole
//! number of word coordinates: `log_instances + 13` for SHA-256, fourteen for
//! BLAKE2s.

use crate::error::ProveError;
use crate::sha256::{compress, IV};
use crate::{BOUNDARY_WORDS, F128};

/// One SHA-256 compression call: a chaining value and a block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressInput {
    /// The input chaining value.
    pub cv: [u32; 8],
    /// The message block, big-endian words.
    pub block: [u32; 16],
}

/// The boundary words of a batch, one row per instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Boundary {
    /// `words[instance]` is that instance's row, the family's word count long.
    pub words: Vec<Vec<u32>>,
}

/// An honest boundary: every row is a compression's committed sequences.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HonestWitness {
    /// The batch's boundary words.
    pub boundary: Boundary,
}

impl Boundary {
    /// The bit table `Q(instance, word, bit)` as field elements: each instance's
    /// bits with the least significant bit of each word first, the row
    /// zero-padded to `boundary_pad` words so the word coordinate stays a whole
    /// number of variables. The caller authenticates the reduction's opening
    /// against this table.
    #[must_use]
    pub fn bit_table(&self, log_instances: usize, boundary_pad: usize) -> Vec<F128> {
        let n = 1usize << log_instances;
        let padded_bits = boundary_pad * 32;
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
/// Instances beyond the input list compress the initial chaining value under a
/// zero block, the padding the protocol treats like any honest call.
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
        let mut row = vec![0u32; BOUNDARY_WORDS];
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

/// Generate the honest carry-hint boundary for a batch of `2^log_instances`
/// compressions, the depth-1 netlist's rows: the record's 208 words plus the
/// 544 carry-hint words, 752 in all, zero-padded to the 1024-word table.
///
/// The padding instances are the same honest calls [`generate_honest`] uses.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more inputs than instances are supplied.
pub fn generate_honest_carry_hint(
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
        let hinted = crate::sha256::compress_with_hints(&input.cv, &input.block);
        let trace = &hinted.trace;
        let mut row = vec![0u32; crate::sha256::HINT_BOUNDARY_WORDS];
        row[..8].copy_from_slice(&input.cv);
        row[8..24].copy_from_slice(&input.block);
        row[24..88].copy_from_slice(&trace.a);
        row[88..152].copy_from_slice(&trace.e);
        row[152..200].copy_from_slice(&trace.w[16..64]);
        row[200..208].copy_from_slice(&trace.out);
        for (t, hints) in hinted.round_hints.iter().enumerate() {
            row[crate::sha256::HINTS + t * crate::sha256::ROUND_HINTS..][..7]
                .copy_from_slice(hints);
        }
        for (k, hints) in hinted.schedule_hints.iter().enumerate() {
            row[crate::sha256::HINTS + crate::sha256::ROUNDS_HINTS + k * 2..][..2]
                .copy_from_slice(hints);
        }
        rows.push(row);
    }
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}

/// Generate the honest Merkle-step boundary for a batch of `2^log_instances`
/// steps, the family's 384-word rows: the two children, the mid digest, both
/// compressions' advice and the parent.
///
/// The padding instances are the step of two zero child digests, the padding
/// the protocol treats like any honest step.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more steps than instances are
/// supplied.
pub fn generate_honest_merkle(
    log_instances: usize,
    steps: &[crate::merkle::MerkleStep],
) -> Result<HonestWitness, ProveError> {
    let n = 1usize << log_instances;
    if steps.len() > n {
        return Err(ProveError::InputLength);
    }
    let mut rows = Vec::new();
    rows.try_reserve_exact(n).map_err(|_| ProveError::Memory)?;
    for i in 0..n {
        let step = steps.get(i).cloned().unwrap_or(crate::merkle::MerkleStep {
            left: [0; 8],
            right: [0; 8],
        });
        let [first, second] = crate::merkle::merkle_step_trace(&step);
        let mut row = vec![0u32; crate::merkle::MERKLE_BOUNDARY_WORDS];
        row[crate::merkle::LEFT..crate::merkle::LEFT + 8].copy_from_slice(&step.left);
        row[crate::merkle::RIGHT..crate::merkle::RIGHT + 8].copy_from_slice(&step.right);
        row[crate::merkle::MID..crate::merkle::MID + 8].copy_from_slice(&first.out);
        row[24..88].copy_from_slice(&first.a);
        row[88..152].copy_from_slice(&first.e);
        row[152..200].copy_from_slice(&first.w[16..64]);
        row[200..264].copy_from_slice(&second.a);
        row[264..328].copy_from_slice(&second.e);
        row[328..376].copy_from_slice(&second.w[16..64]);
        row[crate::merkle::PARENT..crate::merkle::PARENT + 8].copy_from_slice(&second.out);
        rows.push(row);
    }
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}
