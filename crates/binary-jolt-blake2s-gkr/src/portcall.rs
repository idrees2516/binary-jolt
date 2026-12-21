//! The one-cycle vectorized memory port: the BLAKE family's port-call ABI.
//!
//! A naive zkVM guest hashes by looping over input words in RV64I — every
//! load, every store, every mixing op a guest cycle. The port call instead
//! packs the whole compression into one contiguous RAM span and performs it
//! in **one cycle** ([`PORT_CYCLES`]): the chaining value `h`, the message
//! block `m`, the fold words — the counter's halves and the final-block flag
//! for BLAKE2s, the counter's halves, block length and flags for BLAKE3 —
//! and the output words sit in consecutive words, the port reads them
//! through its vectorized memory ports in one traversal, and only the output
//! words are written back. The interior sums the record commits never exist
//! in guest RAM at all.
//!
//! The span layout, family-generic over [`Family`](crate::blake2s::Family):
//!
//! ```text
//!     [ cv ×8 | block ×16 | folds ×F | out ×8 ]
//! ```
//!
//! with `F` the family's fold count (three for BLAKE2s, four for BLAKE3's
//! chunk compression). The multi-block ABI extends the same span over a whole
//! message — [`port_call_chain`] — under [`ChainInput`](crate::chain)'s
//! contract: only the first chaining value is read from RAM, only the last
//! output written back, the interior chaining values stay inside the
//! committed table, one cycle for the whole call.
//!
//! The module also carries the software baseline the port replaces —
//! [`software_cycles`] — a single-issue RV64I model of the loop the port
//! removes, the number the book's families chapter records as the cycle
//! bloat vectorized memory ports eliminate.

// The span-length assert at each port call's head pins the lengths the
// slice conversions check; a failed expect is this module's own bug.
#![expect(clippy::expect_used, reason = "the span's own length assert pins the conversion")]

use crate::blake2s::{compress_family, Family};
use crate::chain::{chained_compress, ChainInput};

/// The number of cycles one port call burns: the ABI's own invariant, one
/// compression per cycle through the vectorized memory ports.
pub const PORT_CYCLES: u64 = 1;

/// The word offset of the chaining value in the span.
pub const CV: usize = 0;

/// The word offset of the message block in the span.
pub const BLOCK: usize = 8;

/// The word offset of the fold words in the span.
pub const FOLDS: usize = 24;

/// The words one single-block port call spans: chaining value, block, fold
/// words and output.
#[must_use]
pub fn span_words(fam: &Family) -> usize {
    24 + fam.folds.len() + 8
}

/// The word offset of the first output word in the span.
#[must_use]
pub fn out(fam: &Family) -> usize {
    24 + fam.folds.len()
}

/// One single-block compression through the vectorized memory port.
///
/// The span holds the family's layout — [`CV`], [`BLOCK`], [`FOLDS`] words
/// and the output words at [`out`] — and one call reads the input words,
/// performs the compression and writes the eight output words back into the
/// span, all in [`PORT_CYCLES`] cycles. The fold words pass through as the
/// record reads them: BLAKE2s' counter halves and final-block flag word,
/// BLAKE3's counter halves, block length and flags.
///
/// # Panics
/// Panics when the span's length is not [`span_words`].
pub fn port_call(fam: &Family, span: &mut [u32]) -> [u32; 8] {
    assert_eq!(
        span.len(),
        span_words(fam),
        "the port span is {} words",
        span_words(fam)
    );
    let cv: [u32; 8] = span[CV..CV + 8].try_into().expect("eight chaining words");
    let block: [u32; 16] = span[BLOCK..BLOCK + 16]
        .try_into()
        .expect("sixteen block words");
    let fold_words: Vec<u32> = span[FOLDS..FOLDS + fam.folds.len()].to_vec();
    let trace = compress_family(fam, &cv, &block, &fold_words);
    let out_at = out(fam);
    span[out_at..out_at + 8].copy_from_slice(&trace.out);
    trace.out
}

/// The software baseline one port call replaces: a single-issue RV64I model
/// of the guest loop.
///
/// The model counts the memory traffic and the mixing arithmetic the loop
/// must issue: the input words moved two at a time by RV64's double-word
/// loads, the output words two at a time by its stores, and the G calls'
/// additions, rotations and XORs — twelve per call over the family's round
/// count. It is a floor, not an estimate of any compiler's output: the real
/// loop adds address arithmetic, the round schedule and the loads of `x` and
/// `y` per G call on top.
#[must_use]
pub fn software_cycles(fam: &Family) -> u64 {
    let loads = (24 + fam.folds.len()).div_ceil(2) as u64;
    let stores = 8u64.div_ceil(2);
    let alu = fam.g_calls() as u64 * 12;
    loads + stores + alu
}

/// The words a chain's port span holds: chaining value, the `K` blocks, the
/// chain's counter words and final-block flag, and the output.
#[must_use]
pub fn chain_span_words(blocks: usize) -> usize {
    BLOCK + 16 * blocks + 5 + 8
}

/// One multi-block compression through the vectorized memory port: the
/// chained ABI of [`crate::chain`] as one call.
///
/// The span holds `[cv ×8 | blocks ×16K | first_t0, first_t1, last_t0,
/// last_t1, f | out ×8]` — the chain's initial chaining value, its message
/// blocks, the first and final counter words, the final-block flag word and
/// the output words — and one call performs every compression of the chain,
/// reading only the first chaining value from RAM and writing only the last
/// output back, in [`PORT_CYCLES`] cycles for the whole call. The interior
/// chaining values stay inside the committed table; the port never moves
/// them through guest RAM.
///
/// # Panics
/// Panics when the span's length is not [`chain_span_words`] for the span's
/// own block count.
pub fn port_call_chain(span: &mut [u32]) -> [u32; 8] {
    let blocks = {
        // The block count is implied by the span's own length.
        let tail = BLOCK + 5 + 8;
        assert!(span.len() >= tail, "the chain span holds at least the tail");
        (span.len() - tail) / 16
    };
    assert_eq!(
        span.len(),
        chain_span_words(blocks),
        "the chain span is {} words for {} blocks",
        chain_span_words(blocks),
        blocks
    );
    let cv: [u32; 8] = span[CV..CV + 8].try_into().expect("eight chaining words");
    let mut block_words = Vec::with_capacity(16 * blocks);
    for b in 0..blocks {
        block_words.extend_from_slice(&span[BLOCK + 16 * b..BLOCK + 16 * (b + 1)]);
    }
    let folds = BLOCK + 16 * blocks;
    let first_t = u64::from(span[folds]) | u64::from(span[folds + 1]) << 32;
    let last_t = u64::from(span[folds + 2]) | u64::from(span[folds + 3]) << 32;
    let last = span[folds + 4] != 0;
    let chain = ChainInput {
        cv,
        blocks: block_words.chunks(16).map(|c| c.try_into().expect("sixteen words")).collect(),
        first_t,
        last_t,
        last,
    };
    let out = chained_compress(&chain);
    let out_at = folds + 5;
    span[out_at..out_at + 8].copy_from_slice(&out);
    out
}

/// The software baseline a chain's port call replaces: the single-block
/// loop's cost once per block plus the chaining traffic the chained ABI
/// removes — two port traversals of eight words per interior block.
///
/// The chained software loop bounces `h[0..7]` through RV64I RAM `K − 1`
/// times — `2(K − 1)` traversals of eight words, four double-word loads and
/// four stores each — on top of the per-block compression cost of
/// [`software_cycles`].
#[must_use]
pub fn software_cycles_chain(fam: &Family, blocks: usize) -> u64 {
    let per_block = software_cycles(fam);
    let chaining = 2u64 * blocks.saturating_sub(1) as u64 * 8;
    per_block * blocks as u64 + chaining
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]
    use super::*;
    use crate::blake2s::Family;
    use crate::blake3;

    fn blake2s_span(cv: [u32; 8], block: &[u32], t: u64, last: bool) -> Vec<u32> {
        let mut span = Vec::new();
        span.extend_from_slice(&cv);
        span.extend_from_slice(block);
        span.push(t as u32);
        span.push((t >> 32) as u32);
        span.push(u32::from(last) * 0xFFFF_FFFF);
        span.extend_from_slice(&[0u32; 8]);
        span
    }

    fn blake3_span(cv: [u32; 8], block: &[u32], t: u64, block_len: u32, flags: u32) -> Vec<u32> {
        let mut span = Vec::new();
        span.extend_from_slice(&cv);
        span.extend_from_slice(block);
        span.push(t as u32);
        span.push((t >> 32) as u32);
        span.push(block_len);
        span.push(flags);
        span.extend_from_slice(&[0u32; 8]);
        span
    }

    /// (a) The port call matches the family reference and writes the output
    /// words back into the span.
    #[test]
    fn port_call_matches_the_family_reference() {
        let cv = [0x0B0C_0D0Eu32, 1, 2, 3, 4, 5, 6, 7];
        let block: [u32; 16] =
            std::array::from_fn(|i| 0xA000_0000u32 + u32::try_from(i).unwrap_or(0) * 0x0101);
        for fam in [&Family::BLAKE2S, &blake3::CHUNK] {
            let mut span = match fam.folds.len() {
                3 => blake2s_span(cv, &block, 64, true),
                _ => blake3_span(cv, &block, 64, 64, blake3::CHUNK_END | blake3::ROOT),
            };
            let port_out = port_call(fam, &mut span);
            let expected =
                compress_family(fam, &cv, &block, &span[FOLDS..FOLDS + fam.folds.len()]).out;
            assert_eq!(port_out, expected);
            assert_eq!(&span[out(fam)..out(fam) + 8], &expected);
        }
    }

    /// (c) The span layout is the contract: the lengths and offsets follow
    /// the family's fold count.
    #[test]
    fn span_layout_follows_the_family() {
        assert_eq!(span_words(&Family::BLAKE2S), 35);
        assert_eq!(span_words(&blake3::CHUNK), 36);
        assert_eq!(out(&Family::BLAKE2S), 27);
        assert_eq!(out(&blake3::CHUNK), 28);
    }

    /// (a) One cycle per port call, and the software baseline is the bloat
    /// the port removes.
    #[test]
    fn port_calls_cost_one_cycle() {
        assert_eq!(PORT_CYCLES, 1);
        for fam in [&Family::BLAKE2S, &blake3::CHUNK] {
            assert!(software_cycles(fam) > 100 * PORT_CYCLES);
        }
    }

    /// (c) The chained port call matches the chained reference over a
    /// multi-block message and the span length contract holds.
    #[test]
    fn chained_port_call_matches_the_chain_reference() {
        let cv = [7u32, 6, 5, 4, 3, 2, 1, 0];
        let blocks: Vec<Vec<u32>> = (0..4u32)
            .map(|b| {
                std::array::from_fn::<u32, 16, _>(|i| {
                    0xB000u32 + b * 0x100 + u32::try_from(i).unwrap_or(0)
                })
                .to_vec()
            })
            .collect();
        let mut span = Vec::new();
        span.extend_from_slice(&cv);
        for b in &blocks {
            span.extend_from_slice(b);
        }
        span.extend_from_slice(&[64u32, 0, 256, 0, 0xFFFF_FFFF]);
        span.extend_from_slice(&[0u32; 8]);
        let expected = {
            let chain = ChainInput {
                cv,
                blocks: blocks.iter().map(|b| b.clone().try_into().unwrap()).collect(),
                first_t: 64,
                last_t: 256,
                last: true,
            };
            chained_compress(&chain)
        };
        let out = port_call_chain(&mut span);
        assert_eq!(out, expected);
        assert_eq!(chain_span_words(4), span.len());
    }
}
