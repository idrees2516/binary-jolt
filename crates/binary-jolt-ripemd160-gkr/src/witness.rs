//! Honest witnesses: the boundary table of a batch of RIPEMD-160 compressions.
//!
//! One instance contributes 346 words: the chaining value at words 0..5, the block
//! at words 5..21, the left line's pre-rotation sums at words 21..101, the right
//! line's at words 101..181, the left line's step results at words 181..261, the
//! right line's at words 261..341 and the outputs at words 341..346. The caller
//! commits these words as the bit table `Q(instance, word, bit)` through the
//! kernel's padded table.

use binary_jolt_precompile_gkr::{Boundary, HonestWitness};
use binary_jolt_precompile_gkr::ProveError;
use crate::ripemd160::{
    compress, IV, BOUNDARY_WORDS, BLOCK, CV, OUT, T_LEFT, T_RIGHT, W_LEFT, W_RIGHT,
};

/// One compression call: a chaining value and a block of little-endian words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressInput {
    /// The input chaining value.
    pub cv: [u32; 5],
    /// The message block, little-endian words.
    pub block: [u32; 16],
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
        let mut row = vec![0u32; BOUNDARY_WORDS];
        row[CV..CV + 5].copy_from_slice(&input.cv);
        row[BLOCK..BLOCK + 16].copy_from_slice(&input.block);
        row[W_LEFT..W_LEFT + 80].copy_from_slice(&trace.w_left);
        row[W_RIGHT..W_RIGHT + 80].copy_from_slice(&trace.w_right);
        row[T_LEFT..T_LEFT + 80].copy_from_slice(&trace.t_left);
        row[T_RIGHT..T_RIGHT + 80].copy_from_slice(&trace.t_right);
        row[OUT..OUT + 5].copy_from_slice(&trace.out);
        rows.push(row);
    }
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}
