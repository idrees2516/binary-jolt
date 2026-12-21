//! Honest witnesses: the boundary table of a batch of BLAKE2s compressions.
//!
//! One instance contributes 355 words: the chaining value at words 0..8, the
//! block at words 8..24, the counter's two halves at 24 and 25, the final-block
//! flag word at 26 (zero or `0xFFFF_FFFF`), the four sums of every G call — the
//! 320 advice words, 10,240 bits — at words 27..347 and the outputs at
//! 347..355. The caller commits these words as the bit table `Q(instance, word,
//! bit)` with least-significant bits first, zero-padded to 512 words per
//! instance, so the table has `log_instances + 14` coordinates.

use crate::blake2s::{compress, BOUNDARY_WORDS, IV};
use crate::blake2s::{ADVICE, BLOCK, F, OUT, T0, T1};
use binary_jolt_sha256_gkr::witness::Boundary;
use binary_jolt_sha256_gkr::ProveError;

/// One BLAKE2s compression call: a chaining value, a block, the counter and the
/// final-block flag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressInput {
    /// The input chaining value.
    pub cv: [u32; 8],
    /// The message block, little-endian words.
    pub block: [u32; 16],
    /// The byte offset of the block's end, the counter BLAKE2s mixes in.
    pub t: u64,
    /// Whether this block is the message's last.
    pub last: bool,
}

/// An honest boundary: every row is a compression's committed sequences.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HonestWitness {
    /// The batch's boundary words, rows of 355.
    pub boundary: Boundary,
}

/// Generate the honest boundary for a batch of `2^log_instances` compressions.
///
/// Instances beyond the input list compress the initial chaining value under a
/// zero block with a zero counter as the last block, the padding the protocol
/// treats like any honest call.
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
            t: 0,
            last: true,
        });
        let trace = compress(&input.cv, &input.block, input.t, input.last);
        let mut row = vec![0u32; BOUNDARY_WORDS];
        row[..8].copy_from_slice(&input.cv);
        row[BLOCK..BLOCK + 16].copy_from_slice(&input.block);
        row[T0] = u32::try_from(input.t & u64::from(u32::MAX)).unwrap_or(0);
        row[T1] = u32::try_from(input.t >> 32).unwrap_or(0);
        row[F] = if input.last { u32::MAX } else { 0 };
        for (call, sums) in trace.sums.iter().enumerate() {
            for (j, sum) in sums.iter().enumerate() {
                row[ADVICE + call * 4 + j] = *sum;
            }
        }
        row[OUT..OUT + 8].copy_from_slice(&trace.out);
        rows.push(row);
    }
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}
