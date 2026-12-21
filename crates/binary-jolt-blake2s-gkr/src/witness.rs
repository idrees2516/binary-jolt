//! Honest witnesses: the boundary tables of the family's batches.
//!
//! One BLAKE2s instance contributes 355 words: the chaining value at words
//! 0..8, the block at words 8..24, the counter's two halves at 24 and 25, the
//! final-block flag word at 26 (zero or `0xFFFF_FFFF`), the four sums of every
//! G call — the 320 advice words, 10,240 bits — at words 27..347 and the
//! outputs at 347..355. The BLAKE3 chunk rows and the carry-hint rows follow
//! the same layout through the family parameterization: BLAKE3's fold words
//! are the counter's halves, the block length and the flags at words 24..28,
//! its 224 advice words at 28..252 and its outputs at 252..260; the
//! carry-hint rows append two hint words per G call after the outputs. The
//! caller commits these words as the bit table `Q(instance, word, bit)` with
//! least-significant bits first, zero-padded to the family's power-of-two
//! boundary — 512 words for BLAKE2s and BLAKE3, 1,024 for BLAKE2s' carry-hint
//! variant — so the table has a whole number of word coordinates.

use crate::blake2s::{compress, BLOCK, IV};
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

/// One family-generic compression call: a chaining value, a block and the
/// fold words in family order.
#[derive(Clone, Debug)]
struct FamilyCall {
    cv: [u32; 8],
    block: [u32; 16],
    fold_words: Vec<u32>,
}

impl CompressInput {
    fn family_call(&self) -> FamilyCall {
        FamilyCall {
            cv: self.cv,
            block: self.block,
            fold_words: vec![
                u32::try_from(self.t & u64::from(u32::MAX)).unwrap_or(0),
                u32::try_from(self.t >> 32).unwrap_or(0),
                if self.last { u32::MAX } else { 0 },
            ],
        }
    }
}

impl crate::blake3::CompressInput {
    fn family_call(&self) -> FamilyCall {
        FamilyCall {
            cv: self.cv,
            block: self.block,
            fold_words: vec![self.t as u32, (self.t >> 32) as u32, self.len, self.flags],
        }
    }
}

/// The padding call of a batch: the BLAKE2s initialization vector under a zero
/// block with a zero counter as the last block; BLAKE3's with zero length and
/// flags. The protocol treats the padding like any honest call.
fn blake2s_padding() -> CompressInput {
    CompressInput {
        cv: IV,
        block: [0; 16],
        t: 0,
        last: true,
    }
}

fn blake3_padding() -> crate::blake3::CompressInput {
    crate::blake3::CompressInput {
        cv: IV,
        block: [0; 16],
        t: 0,
        len: 0,
        flags: 0,
    }
}

/// An honest boundary: every row is a compression's committed sequences.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HonestWitness {
    /// The batch's boundary words, rows of the family's word count.
    pub boundary: Boundary,
}

/// The rows of a family's batch: one row per call, the record's layout, with
/// the carry-hint words appended after the outputs when hinted.
fn family_rows(
    fam: &crate::blake2s::Family,
    log_instances: usize,
    calls: &[FamilyCall],
    padding: FamilyCall,
    hinted: bool,
) -> Result<Vec<Vec<u32>>, ProveError> {
    let n = 1usize << log_instances;
    if calls.len() > n {
        return Err(ProveError::InputLength);
    }
    let mut rows = Vec::new();
    rows.try_reserve_exact(n).map_err(|_| ProveError::Memory)?;
    for i in 0..n {
        let call = calls.get(i).unwrap_or(&padding);
        let trace = crate::blake2s::compress_family_with_hints(
            fam,
            &call.cv,
            &call.block,
            &call.fold_words,
        );
        let advice = fam.advice();
        let out = fam.out();
        let boundary = fam.boundary_words() + if hinted { 2 * fam.g_calls() } else { 0 };
        let mut row = vec![0u32; boundary];
        row[..8].copy_from_slice(&call.cv);
        row[BLOCK..BLOCK + 16].copy_from_slice(&call.block);
        row[24..24 + fam.folds.len()].copy_from_slice(&call.fold_words);
        for (j, sums) in trace.trace.sums.iter().enumerate() {
            row[advice + j * 4..advice + j * 4 + 4].copy_from_slice(sums);
        }
        row[out..out + 8].copy_from_slice(&trace.trace.out);
        if hinted {
            let hints = fam.boundary_words();
            for (j, hint) in trace.hints.iter().enumerate() {
                row[hints + 2 * j..hints + 2 * j + 2].copy_from_slice(hint);
            }
        }
        rows.push(row);
    }
    Ok(rows)
}

/// Generate the honest boundary for a batch of `2^log_instances` BLAKE2s
/// compressions.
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
    let calls: Vec<FamilyCall> = inputs.iter().map(CompressInput::family_call).collect();
    let rows = family_rows(
        &crate::blake2s::Family::BLAKE2S,
        log_instances,
        &calls,
        blake2s_padding().family_call(),
        false,
    )?;
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}

/// Generate the honest carry-hint boundary for a batch of `2^log_instances`
/// BLAKE2s compressions, the depth-1 netlist's rows: the record's 355 words
/// plus the 160 carry-hint words, 515 in all, zero-padded to the 1,024-word
/// table.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more inputs than instances are supplied.
pub fn generate_honest_carry_hint(
    log_instances: usize,
    inputs: &[CompressInput],
) -> Result<HonestWitness, ProveError> {
    let calls: Vec<FamilyCall> = inputs.iter().map(CompressInput::family_call).collect();
    let rows = family_rows(
        &crate::blake2s::Family::BLAKE2S,
        log_instances,
        &calls,
        blake2s_padding().family_call(),
        true,
    )?;
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}

/// Generate the honest boundary for a batch of `2^log_instances` BLAKE3 chunk
/// compressions, the 260-word rows of the chunk family.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more inputs than instances are supplied.
pub fn generate_honest_blake3_chunk(
    log_instances: usize,
    inputs: &[crate::blake3::CompressInput],
) -> Result<HonestWitness, ProveError> {
    let calls: Vec<FamilyCall> = inputs
        .iter()
        .map(crate::blake3::CompressInput::family_call)
        .collect();
    let rows = family_rows(
        &crate::blake3::CHUNK,
        log_instances,
        &calls,
        blake3_padding().family_call(),
        false,
    )?;
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}

/// Generate the honest carry-hint boundary for a batch of `2^log_instances`
/// BLAKE3 chunk compressions, the depth-1 netlist's rows: the record's 260
/// words plus the 112 carry-hint words, 372 in all, still inside the 512-word
/// table.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more inputs than instances are supplied.
pub fn generate_honest_blake3_chunk_carry_hint(
    log_instances: usize,
    inputs: &[crate::blake3::CompressInput],
) -> Result<HonestWitness, ProveError> {
    let calls: Vec<FamilyCall> = inputs
        .iter()
        .map(crate::blake3::CompressInput::family_call)
        .collect();
    let rows = family_rows(
        &crate::blake3::CHUNK,
        log_instances,
        &calls,
        blake3_padding().family_call(),
        true,
    )?;
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}

/// Generate the honest boundary of a batch of `2^log_instances` chained
/// multi-block calls: one row per block of every chain, in chain order, with
/// every chain's interior chaining values riding consecutive rows — row `j +
/// 1` of a chain carries the previous row's outputs as its chaining value,
/// the multi-block ABI's link.
///
/// The chains' blocks fill the batch in order; the padding instances are the
/// same single-block padding as [`generate_honest`]'s.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when the chains' blocks outnumber the batch.
pub fn generate_honest_chain(
    log_instances: usize,
    chains: &[crate::chain::ChainInput],
) -> Result<HonestWitness, ProveError> {
    let mut calls: Vec<FamilyCall> = Vec::new();
    for chain in chains {
        let mut cv = chain.cv;
        for (j, block) in chain.blocks.iter().enumerate() {
            let t = chain.t(j);
            let last = chain.is_last(j);
            calls.push(FamilyCall {
                cv,
                block: *block,
                fold_words: vec![
                    u32::try_from(t & u64::from(u32::MAX)).unwrap_or(0),
                    u32::try_from(t >> 32).unwrap_or(0),
                    if last { u32::MAX } else { 0 },
                ],
            });
            cv = compress(&cv, block, t, last).out;
        }
    }
    let rows = family_rows(
        &crate::blake2s::Family::BLAKE2S,
        log_instances,
        &calls,
        blake2s_padding().family_call(),
        false,
    )?;
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}

// The wide family: BLAKE2b and EIP-152's BLAKE2F over u64 words: one call
// is [`crate::wide::CompressInput`].

/// The wide family's honest witness: the u64 rows and their paired 32-bit
/// table words.
///
/// The rows are the natural u64 view — the device layout's input — and the
/// boundary carries the same rows as paired 32-bit table words (low half
/// at `2w`, high at `2w + 1`) the shared reduction's boundary table
/// commits: the two views are the same witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WideWitness {
    /// The rows in u64 words, one per instance: 419 for the record's rows,
    /// 611 for the carry-hint rows.
    pub rows: Vec<Vec<u64>>,
    /// The same rows as paired 32-bit table words, the shared reduction's
    /// boundary.
    pub boundary: Boundary,
}

/// The rows of a wide family's batch: one row per call, the record's layout,
/// with the carry-hint words appended after the outputs when hinted.
fn wide_family_rows(
    fam: &crate::wide::WideFamily,
    log_instances: usize,
    calls: &[crate::wide::CompressInput],
    padding: &crate::wide::CompressInput,
    hinted: bool,
) -> Result<Vec<Vec<u64>>, ProveError> {
    let n = 1usize << log_instances;
    if calls.len() > n {
        return Err(ProveError::InputLength);
    }
    let mut rows = Vec::new();
    rows.try_reserve_exact(n).map_err(|_| ProveError::Memory)?;
    for i in 0..n {
        let call = calls.get(i).unwrap_or(padding);
        let trace = crate::wide::compress_wide_family_with_hints(
            fam,
            &call.cv,
            &call.block,
            &call.fold_words(),
        );
        let advice = fam.advice();
        let out = fam.out();
        let boundary = fam.boundary_words() + if hinted { 2 * fam.g_calls() } else { 0 };
        let mut row = vec![0u64; boundary];
        row[..8].copy_from_slice(&call.cv);
        row[8..24].copy_from_slice(&call.block);
        row[24..24 + fam.folds.len()].copy_from_slice(&call.fold_words());
        for (j, sums) in trace.trace.sums.iter().enumerate() {
            row[advice + j * 4..advice + j * 4 + 4].copy_from_slice(sums);
        }
        row[out..out + 8].copy_from_slice(&trace.trace.out);
        if hinted {
            let hints = fam.boundary_words();
            for (j, hint) in trace.hints.iter().enumerate() {
                row[hints + 2 * j..hints + 2 * j + 2].copy_from_slice(hint);
            }
        }
        rows.push(row);
    }
    Ok(rows)
}

/// Generate the honest boundary for a batch of `2^log_instances` BLAKE2b
/// compressions: 419-u64-word rows, paired into 838 table words padding to
/// the 1,024-word table.
///
/// Instances beyond the input list compress the initial chaining value under
/// a zero block with a zero counter as the last block, the padding the
/// protocol treats like any honest call.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more inputs than instances are supplied.
pub fn generate_honest_wide(
    log_instances: usize,
    inputs: &[crate::wide::CompressInput],
) -> Result<WideWitness, ProveError> {
    generate_honest_wide_family(
        &crate::wide::WideFamily::BLAKE2B,
        log_instances,
        inputs,
        false,
    )
}

/// Generate the honest boundary for a batch of `2^log_instances`
/// compressions under an arbitrary wide family, the record's rows: the
/// 24-round BLAKE2F variant's witness, 803 u64 words per row.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more inputs than instances are supplied.
pub fn generate_honest_wide_family(
    fam: &crate::wide::WideFamily,
    log_instances: usize,
    inputs: &[crate::wide::CompressInput],
    hinted: bool,
) -> Result<WideWitness, ProveError> {
    let rows = wide_family_rows(fam, log_instances, inputs, &wide_padding(), hinted)?;
    Ok(pair_witness(rows))
}

/// Generate the honest carry-hint boundary for a batch of `2^log_instances`
/// BLAKE2b compressions, the depth-1 netlist's rows: the record's 419 u64
/// words plus the 192 carry-hint words, 611 in all — 1,222 table words
/// padding to the 2,048-word table.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more inputs than instances are supplied.
pub fn generate_honest_wide_carry_hint(
    log_instances: usize,
    inputs: &[crate::wide::CompressInput],
) -> Result<WideWitness, ProveError> {
    generate_honest_wide_family(
        &crate::wide::WideFamily::BLAKE2B,
        log_instances,
        inputs,
        true,
    )
}

/// The padding call of a wide batch: the BLAKE2b initialization vector under
/// a zero block with a zero counter as the last block.
fn wide_padding() -> crate::wide::CompressInput {
    crate::wide::CompressInput {
        cv: crate::wide::IV,
        block: [0; 16],
        t: 0,
        last: true,
    }
}

/// Pair the wide family's u64 rows into the 32-bit table-word boundary.
fn pair_witness(rows: Vec<Vec<u64>>) -> WideWitness {
    let words = rows.iter().map(|row| crate::wide::pack_row(row)).collect();
    WideWitness {
        rows,
        boundary: Boundary { words },
    }
}
