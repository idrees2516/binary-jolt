//! The Merkle-step family: the parent digest of two child digests as two
//! chained SHA-256 compressions with the fixed words folded.
//!
//! The step is SHA-256's digest of the 64-byte message `left ‖ right`: the
//! first compression absorbs the children as its block under the initial
//! chaining value — a constant, so its forms fold — and the second absorbs
//! the fixed padding block `0x80 ‖ 0 ‖ len(512)` under the first's output,
//! committed as the step's mid words. The boundary holds the two children
//! (16 words), the mid digest (8), both compressions' advice (352) and the
//! parent (8): 384 words, zero-padded to the 512-word table.
//!
//! Folding the initial chaining value and the padding block into the forms
//! is what makes the step's statement the step's own: a boundary row can no
//! longer choose them, so a proof over this netlist is about the children
//! alone — the queue's caller commits those and the two digest words.

use crate::builder::{constant_word, word_form, Builder};
use crate::netlist::Netlist;
use crate::sha256::{compress, Compression, Trace, IV};

/// Boundary word index of the left child digest.
pub const LEFT: usize = 0;

/// Boundary word index of the right child digest.
pub const RIGHT: usize = 8;

/// Boundary word index of the mid digest, the first compression's output.
pub const MID: usize = 16;

/// Boundary word index of the first compression's advice `a_1`.
pub const ADVICE0: usize = 24;

/// Boundary word index of the second compression's advice `a_1`.
pub const ADVICE1: usize = 200;

/// Boundary word index of the parent digest, the second compression's output.
pub const PARENT: usize = 376;

/// Words one Merkle step commits and reads: two child digests, the mid
/// digest, both compressions' advice and the parent, 384 in all.
pub const MERKLE_BOUNDARY_WORDS: usize = 384;

/// The padding block of a 64-byte message: `0x80`, nineteen zero bytes and
/// the bit length 512, as big-endian words.
#[rustfmt::skip]
pub const PAD_BLOCK: [u32; 16] = [
    0x8000_0000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x0000_0200,
];

/// One Merkle update: the two child digests whose parent the step computes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerkleStep {
    /// The left child digest.
    pub left: [u32; 8],
    /// The right child digest.
    pub right: [u32; 8],
}

/// Build the fixed Merkle-step netlist.
///
/// Both compressions check all 64 rounds side by side through the same
/// carry-checked machinery as the compression netlist; the first's chaining
/// value is the constant initial value and the second's block the constant
/// padding block, so those words never appear in the boundary and a
/// boundary row cannot vary them. The second compression's inputs are the
/// first's output words, the step's mid digest, so the two are chained.
#[must_use]
pub fn netlist_merkle_step() -> Netlist {
    let first = Compression {
        cv: std::array::from_fn(|j| constant_word(IV[j])),
        block: std::array::from_fn(|k| word_form(LEFT + k)),
        a: ADVICE0,
        e: ADVICE0 + 64,
        w16: ADVICE0 + 128,
        out: MID,
    };
    let second = Compression {
        cv: std::array::from_fn(|j| word_form(MID + j)),
        block: std::array::from_fn(|k| constant_word(PAD_BLOCK[k])),
        a: ADVICE1,
        e: ADVICE1 + 64,
        w16: ADVICE1 + 128,
        out: PARENT,
    };
    let mut builder = Builder::new();
    for s in 1..=64 {
        crate::sha256::round_gates(&mut builder, s, &first);
    }
    for k in 16..64 {
        crate::sha256::schedule_gates(&mut builder, k, &first);
    }
    crate::sha256::feedforward_gates(&mut builder, &first);
    for s in 1..=64 {
        crate::sha256::round_gates(&mut builder, s, &second);
    }
    for k in 16..64 {
        crate::sha256::schedule_gates(&mut builder, k, &second);
    }
    crate::sha256::feedforward_gates(&mut builder, &second);
    crate::builder::finish(MERKLE_BOUNDARY_WORDS, builder)
}

/// Both compressions of one Merkle step, recorded as traces: the first over
/// the children under the initial chaining value, the second over the
/// padding block under the first's output.
#[must_use]
pub fn merkle_step_trace(step: &MerkleStep) -> [Trace; 2] {
    let mut block = [0u32; 16];
    block[..8].copy_from_slice(&step.left);
    block[8..].copy_from_slice(&step.right);
    let first = compress(&IV, &block);
    let second = compress(&first.out, &PAD_BLOCK);
    [first, second]
}

#[cfg(test)]
mod tests {
    use super::*;

    // keep: (a) The Merkle netlist's shape: the family's 384-word boundary and
    // the two compressions' gates — both chained through the mid words, so
    // both ride the same five layers side by side.
    #[test]
    fn merkle_netlist_shape() {
        let net = netlist_merkle_step();
        assert_eq!(net.boundary_words, MERKLE_BOUNDARY_WORDS);
        assert_eq!(
            net.depth(),
            5,
            "the mid words chain the compressions through the boundary, not wires"
        );
        let wires: usize = net.layers.iter().map(|layer| layer.wires).sum();
        let ands = net.and_count();
        assert!(
            ands < 2 * 24_552,
            "the folded constants drop ANDs: {ands} for two compressions, {wires} wires"
        );
    }

    // keep: (a) The honest step's rows satisfy the netlist's checks.
    #[test]
    fn merkle_step_evaluates_cleanly() {
        let net = netlist_merkle_step();
        let step = MerkleStep {
            left: [0x0102_0304; 8],
            right: [0x0a0b_0c0d; 8],
        };
        let [first, second] = merkle_step_trace(&step);
        let mut boundary = vec![false; MERKLE_BOUNDARY_WORDS * 32];
        let mut words: Vec<u32> = Vec::new();
        words.extend_from_slice(&step.left);
        words.extend_from_slice(&step.right);
        words.extend_from_slice(&first.out);
        words.extend_from_slice(&first.a);
        words.extend_from_slice(&first.e);
        words.extend_from_slice(&first.w[16..64]);
        words.extend_from_slice(&second.a);
        words.extend_from_slice(&second.e);
        words.extend_from_slice(&second.w[16..64]);
        words.extend_from_slice(&second.out);
        assert_eq!(words.len(), MERKLE_BOUNDARY_WORDS);
        for (word, value) in words.iter().enumerate() {
            for bit in 0..32 {
                boundary[word * 32 + bit] = (value >> bit) & 1 == 1;
            }
        }
        let (buses, checks) = net.evaluate(&boundary);
        assert_eq!(buses.len(), net.depth(), "the two compressions' layers");
        assert!(
            checks.iter().flat_map(|c| c.iter()).all(|value| !*value),
            "the honest step passes every check, mid and parent included"
        );
    }
}
