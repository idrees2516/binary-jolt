//! The oracle layer: the Fiat-Shamir challenge stream, the message digest,
//! and the tagged compression function on words.
//!
//! The paper fixes a challenge oracle `O` sampled independently of the
//! relation parameters, with the verifier's coins drawn at the address of
//! the round over the canonically encoded statement and the transcript so
//! far (its Section 2.1). This lane instantiates the oracle as SHAKE256 over
//! the running transcript: the stream holds the absorbing state, and every
//! squeeze finalizes a clone of the state under a refill counter — the
//! standard XOF-as-stream construction. Every 128-bit draw is exactly one
//! field element in the polynomial basis, so plain draws need no rejection
//! sampling, and the bounded draws the protocol needs (the fold
//! permutations, the terminal sample) reject to stay uniform.
//!
//! The signature layer's `H_msg` is the same SHAKE256 under a
//! domain-separation label, and the tagged compression `H_t` on words is the
//! lane's "modified compression function": a multiplication in `F2^128`
//! under per-tag constants as the nonlinear core — the same design point the
//! paper marks when it reports its benchmark configuration — with the
//! constants drawn from the seed stream so distinct tags never collide.

use crate::field::F128;
use shake::digest::{ExtendableOutput, Update, XofReader};

/// A SHAKE256 absorb helper over a label and parts.
fn absorb(label: &[u8], parts: &[&[u8]]) -> shake::Shake256 {
    let mut sponge = shake::Shake256::default();
    sponge.update(label);
    for part in parts {
        sponge.update(part);
    }
    sponge
}

/// The Fiat-Shamir challenge stream: SHAKE256 over the running transcript.
pub struct ChallengeStream {
    /// The absorbing transcript state: the canonical statement prefix plus
    /// every prover message so far.
    sponge: shake::Shake256,
    /// The squeezed material not yet consumed.
    pending: Vec<u8>,
    /// The refill counter separating consecutive squeezes of the same state.
    refill: u64,
}

impl ChallengeStream {
    /// Open the stream over the canonically encoded statement.
    pub fn new(statement: &[u8]) -> Self {
        ChallengeStream {
            sponge: absorb(b"omelette/fs-v1", &[statement]),
            pending: Vec::new(),
            refill: 0,
        }
    }

    /// Record a prover message into the transcript; the pending material is
    /// discarded so later draws depend on the message.
    pub fn absorb_message(&mut self, bytes: &[u8]) {
        self.sponge.update(bytes);
        self.pending.clear();
    }

    fn ensure(&mut self, count: usize) {
        while self.pending.len() < count {
            self.squeeze_more();
        }
    }

    fn squeeze_more(&mut self) {
        // XOF-as-stream: finalize a clone of the state under the refill
        // counter, so consecutive squeezes of one transcript state never
        // repeat material.
        let mut clone = self.sponge.clone();
        clone.update(&self.refill.to_le_bytes());
        let mut reader = clone.finalize_xof();
        let mut material = [0_u8; 64];
        reader.read(&mut material);
        self.refill += 1;
        self.pending.extend_from_slice(&material);
    }

    /// Draw the next field element.
    pub fn next_f128(&mut self) -> F128 {
        self.ensure(16);
        let mut bytes = [0_u8; 16];
        bytes.copy_from_slice(&self.pending[..16]);
        self.pending.drain(..16);
        F128::from_le(bytes)
    }

    /// Draw a uniform integer below `bound` by rejection sampling.
    pub fn next_below(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        let limit = (u128::MAX / bound as u128) * bound as u128;
        loop {
            self.ensure(16);
            let mut bytes = [0_u8; 16];
            bytes.copy_from_slice(&self.pending[..16]);
            self.pending.drain(..16);
            let value = u128::from_le_bytes(bytes);
            if value < limit {
                return (value % bound as u128) as usize;
            }
        }
    }

    /// Draw a uniform permutation of `n` positions (Fisher-Yates in the
    /// swap form — no quadratic removals), returned as `perm[p]` = the old
    /// index landing at `p`.
    pub fn next_permutation(&mut self, n: usize) -> Vec<usize> {
        let mut perm: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            let j = self.next_below(i + 1);
            perm.swap(i, j);
        }
        perm
    }

    /// Draw `q` distinct positions below `m` uniformly.
    pub fn next_sample(&mut self, q: usize, m: usize) -> Vec<usize> {
        // A partial Fisher-Yates: the first `q` swapped slots, then the
        // prefix holds the sample.
        let mut source: Vec<usize> = (0..m).collect();
        let k = q.min(m);
        for i in 0..k {
            let j = i + self.next_below(m - i);
            source.swap(i, j);
        }
        source.truncate(k);
        source
    }
}

/// The message digest `H_msg`: 32 bytes of SHAKE256 under the signing label.
pub fn message_digest(message: &[u8]) -> [u8; 32] {
    let mut sponge = absorb(b"omelette/hmsg-v1", &[message]);
    let mut reader = sponge.finalize_xof();
    let mut out = [0_u8; 32];
    reader.read(&mut out);
    out
}

/// The domain-separated selection stream: the digest is fixed, the subset
/// selection pulls more material as rejection demands.
pub struct SelectionStream {
    reader: shake::Shake256Reader,
}

impl SelectionStream {
    /// The selection material: the digest alone, so the same message
    /// selects the same locations wherever it appears.
    pub fn over(digest: &[u8; 32]) -> Self {
        let mut sponge = absorb(b"omelette/select-v1", &[digest]);
        SelectionStream {
            reader: sponge.finalize_xof(),
        }
    }

    pub fn next_below(&mut self, bound: usize) -> usize {
        loop {
            let mut bytes = [0_u8; 16];
            self.reader.read(&mut bytes);
            let value = u128::from_le_bytes(bytes);
            let limit = (u128::MAX / bound as u128) * bound as u128;
            if value < limit {
                return (value % bound as u128) as usize;
            }
        }
    }
}

/// The role a compression row plays; distinct tags carry distinct constants.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tag {
    /// A location leaf of a slot tree at the given level.
    LocationLeaf(u8),
    /// An internal node of a slot tree at the given level.
    SlotNode(u8),
    /// An internal node of the public-key tree at the given level.
    PkNode(u8),
    /// A leaf of the counter tree: the pair index with the slot index.
    CounterLeaf,
    /// An internal node of the counter tree at the given level.
    CounterNode(u8),
}

impl Tag {
    fn label(&self) -> Vec<u8> {
        let mut out = b"omelette/hcmp-v1:".to_vec();
        out.extend_from_slice(&format!("{:?}", self).into_bytes());
        out
    }

    /// The compression constants `(c0, c1, c2)` for this tag.
    pub fn constants(&self) -> (F128, F128, F128) {
        let mut sponge = absorb(&self.label(), &[]);
        let mut reader = sponge.finalize_xof();
        let mut bytes = [0_u8; 48];
        reader.read(&mut bytes);
        let mut c0 = [0_u8; 16];
        c0.copy_from_slice(&bytes[..16]);
        let mut c1 = [0_u8; 16];
        c1.copy_from_slice(&bytes[16..32]);
        let mut c2 = [0_u8; 16];
        c2.copy_from_slice(&bytes[32..48]);
        (F128::from_le(c0), F128::from_le(c1), F128::from_le(c2))
    }
}

/// The tagged compression on two words: `(x0 + c0)(x1 + c1) + c2`.
pub fn compress(tag: &Tag, x0: F128, x1: F128) -> F128 {
    let (c0, c1, c2) = tag.constants();
    x0.add(c0).mul(x1.add(c1)).add(c2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn challenges_are_deterministic_and_separated() {
        let x = ChallengeStream::new(b"statement-a").next_f128();
        let y = ChallengeStream::new(b"statement-a").next_f128();
        assert_eq!(x, y, "the same statement draws the same challenge");
        assert_ne!(x, ChallengeStream::new(b"statement-b").next_f128());
        // Messages into the transcript change the stream.
        let mut c = ChallengeStream::new(b"statement-a");
        c.absorb_message(&[1, 2, 3]);
        assert_ne!(c.next_f128(), x);
    }

    #[test]
    fn consecutive_draws_stay_distinct() {
        let mut stream = ChallengeStream::new(b"multi");
        let a = stream.next_f128();
        let b = stream.next_f128();
        let c = stream.next_f128();
        assert_ne!(a, b);
        assert_ne!(b, c);
        assert_ne!(a, c);
    }

    #[test]
    fn bounded_draws_stay_in_range() {
        let mut stream = ChallengeStream::new(b"range");
        for bound in [2_usize, 7, 64, 1000, 1 << 20] {
            for _ in 0..64 {
                assert!(stream.next_below(bound) < bound);
            }
        }
    }

    #[test]
    fn permutations_cover_the_domain() {
        let mut stream = ChallengeStream::new(b"perm");
        let perm = stream.next_permutation(256);
        let mut seen = vec![false; 256];
        for p in perm {
            assert!(!seen[p], "position {p} repeats");
            seen[p] = true;
        }
    }

    #[test]
    fn compression_is_deterministic_and_tag_separated() {
        let x0 = F128(0x1234_5678_9abc_def0);
        let x1 = F128(0x0fed_cba9_8765_4321);
        let a = compress(&Tag::SlotNode(1), x0, x1);
        assert_eq!(a, compress(&Tag::SlotNode(1), x0, x1));
        assert_ne!(a, compress(&Tag::SlotNode(2), x0, x1));
        assert_ne!(a, compress(&Tag::PkNode(1), x0, x1));
        // The explicit differential against the constants.
        let (c0, c1, c2) = Tag::SlotNode(1).constants();
        assert_eq!(a, x0.add(c0).mul(x1.add(c1)).add(c2));
    }
}
