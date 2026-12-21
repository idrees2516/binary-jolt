//! Honest witnesses: the boundary rows of batches of BLAKE family calls.
//!
//! One compression instance commits the chaining value, the block, the
//! parameter words, the four sums of every G call and the outputs — the
//! caller commits these words as the bit table `Q(instance, word, bit)`. A
//! BLAKE2F round row commits the state entering the round, the block, the
//! round's G sums and the state leaving it.

use crate::blake2b::{round_traced, RoundInput};
use crate::blake2s::{compress_traced, CompressInput};
use crate::blake3::compress_traced as blake3_compress_traced;
use crate::build::Layout;
use binary_jolt_word_gkr::Boundary;

/// Generate the honest boundary rows of a batch of BLAKE2s compressions.
///
/// Instances beyond the input list compress the initial chaining value under
/// a zero block with counter zero and the final-block flag set, the padding
/// the protocol treats like any honest call.
///
/// # Errors
/// Returns [`crate::error::FamilyError::InputLength`] when more inputs than
/// instances are supplied.
pub fn blake2s_boundary(
    log_instances: usize,
    inputs: &[CompressInput],
) -> Result<Boundary, crate::error::FamilyError> {
    let n = 1usize << log_instances;
    if inputs.len() > n {
        return Err(crate::error::FamilyError::InputLength);
    }
    let mut rows = Vec::with_capacity(n);
    for i in 0..n {
        let input = inputs.get(i).cloned().unwrap_or(CompressInput {
            cv: crate::params::IV32,
            block: [0; 16],
            t: 0,
            last: true,
        });
        let trace = compress_traced(&input.cv, &input.block, input.t, input.last);
        let mut row = vec![0u64; 356];
        for (j, word) in input.cv.iter().enumerate() {
            row[j] = u64::from(*word);
        }
        for (j, word) in input.block.iter().enumerate() {
            row[8 + j] = u64::from(*word);
        }
        row[24] = u64::from(input.t as u32);
        row[25] = u64::from(u32::try_from(input.t >> 32).unwrap_or(0));
        row[26] = u64::from(u32::from(input.last));
        for (g, gt) in trace.gs.iter().enumerate() {
            row[28 + 4 * g] = u64::from(gt.s1);
            row[28 + 4 * g + 1] = u64::from(gt.s2);
            row[28 + 4 * g + 2] = u64::from(gt.s3);
            row[28 + 4 * g + 3] = u64::from(gt.s4);
        }
        for (j, word) in trace.out.iter().enumerate() {
            row[348 + j] = u64::from(*word);
        }
        rows.push(row);
    }
    Ok(Boundary { words: rows })
}

/// Generate the honest boundary rows of a batch of BLAKE3 compressions.
///
/// # Errors
/// Returns [`crate::error::FamilyError::InputLength`] when more inputs than
/// instances are supplied.
pub fn blake3_boundary(
    log_instances: usize,
    inputs: &[crate::blake3::CompressInput],
) -> Result<Boundary, crate::error::FamilyError> {
    let n = 1usize << log_instances;
    if inputs.len() > n {
        return Err(crate::error::FamilyError::InputLength);
    }
    let mut rows = Vec::with_capacity(n);
    for i in 0..n {
        let input = inputs
            .get(i)
            .cloned()
            .unwrap_or(crate::blake3::CompressInput {
                cv: crate::params::IV32,
                block: [0; 16],
                block_len: 64,
                counter: 0,
                flags: 0,
            });
        let trace = blake3_compress_traced(
            &input.cv,
            &input.block,
            input.block_len,
            input.counter,
            input.flags,
        );
        let mut row = vec![0u64; 260];
        for (j, word) in input.cv.iter().enumerate() {
            row[j] = u64::from(*word);
        }
        for (j, word) in input.block.iter().enumerate() {
            row[8 + j] = u64::from(*word);
        }
        row[24] = u64::from(input.block_len);
        row[25] = u64::from(input.counter as u32);
        row[26] = u64::from(u32::try_from(input.counter >> 32).unwrap_or(0));
        row[27] = u64::from(input.flags);
        for (g, gt) in trace.gs.iter().enumerate() {
            row[28 + 4 * g] = u64::from(gt.s1);
            row[28 + 4 * g + 1] = u64::from(gt.s2);
            row[28 + 4 * g + 2] = u64::from(gt.s3);
            row[28 + 4 * g + 3] = u64::from(gt.s4);
        }
        for j in 0..8 {
            row[252 + j] = u64::from(trace.out[j]);
        }
        rows.push(row);
    }
    Ok(Boundary { words: rows })
}

/// Generate the honest boundary rows of a batch of BLAKE2F round rows.
///
/// The row count is the caller's: a call of `rounds` rounds supplies `rounds`
/// rows, each with the state entering that round; the state leaving row `k`
/// is the state entering row `k + 1`, the chain the port-call ABI links.
///
/// # Errors
/// Returns [`crate::error::FamilyError::InputLength`] when more inputs than
/// instances are supplied.
pub fn blake2f_round_boundary(
    log_instances: usize,
    inputs: &[RoundInput],
) -> Result<Boundary, crate::error::FamilyError> {
    let n = 1usize << log_instances;
    if inputs.len() > n {
        return Err(crate::error::FamilyError::InputLength);
    }
    let mut rows = Vec::with_capacity(n);
    for i in 0..n {
        let input = inputs.get(i).cloned().unwrap_or(RoundInput {
            v_in: [0u64; 16],
            block: [0u64; 16],
            round: 0,
        });
        let trace = round_traced(&input.v_in, &input.block, input.round);
        let mut row = vec![0u64; 80];
        for (j, word) in input.v_in.iter().enumerate() {
            row[j] = *word;
        }
        for (j, word) in input.block.iter().enumerate() {
            row[16 + j] = *word;
        }
        for (g, gt) in trace.gs.iter().enumerate() {
            row[32 + 4 * g] = gt.s1;
            row[32 + 4 * g + 1] = gt.s2;
            row[32 + 4 * g + 2] = gt.s3;
            row[32 + 4 * g + 3] = gt.s4;
        }
        for (j, word) in trace.v_out.iter().enumerate() {
            row[64 + j] = *word;
        }
        rows.push(row);
    }
    Ok(Boundary { words: rows })
}

/// The BLAKE2s compression boundary's word count, pinned for the witness.
pub const BLAKE2S_WORDS: usize = 356;
/// The BLAKE3 compression boundary's word count.
pub const BLAKE3_WORDS: usize = 260;
/// The BLAKE2F round row boundary's word count.
pub const BLAKE2F_ROW_WORDS: usize = 80;

/// The advice word count of one boundary, for the layout cross-check.
#[must_use]
pub fn advice_words(layout: &Layout) -> usize {
    layout.boundary_words - layout.advice
}
