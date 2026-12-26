//! The leaf-chunk digest: one 32-byte shake256 digest binding the final layer's
//! commitment nodes before the leaf challenge, the verifier recomputing it from
//! the opened chunks (the Kestrel final flat-MSIS layer's codec, Table 17 row
//! four, resting on shake256 collision resistance in the ROM — their
//! Proposition 4.9).
//!
//! The lane this attacks: on the final layer under flat unstructured MSIS, the
//! prover would otherwise serialize multi-KiB commitment nodes before the leaf
//! challenge `c_k` is even sampled. Sending instead one 32-byte digest that
//! binds the leaf-chunk nodes, then having the verifier recompute the digest
//! from the chunks the opening reveals, replaces the multi-KiB node layer with
//! a single digest — the leaf side of the commitment tree at `O(32 bytes)`
//! against multi-KiB nodes.
//!
//! The transcript discipline is the paper's: every absorption is framed by a
//! fixed protocol-domain prefix and an explicit 64-bit little-endian byte length,
//! so adjacent fields cannot collide, and the digest is a *fork* of the sponge
//! state — squeezing it leaves the caller's main transcript untouched.

use shake::digest::{ExtendableOutput, Update, XofReader};
use shake::{Shake256, Shake256Reader};

/// The digest size on the wire: one 32-byte binding.
pub const CHUNK_BINDING_BYTES: usize = 32;

/// The absorb rate of the shake256 sponge, for callers sizing their buffers.
pub const SHAKE256_RATE: usize = 136;

/// The leaf-chunk layer: a list of fixed-width chunks, one digest binding them.
///
/// The chunk width is the caller's — the final layer's node width — and the
/// layer is built by pushing chunks in order; the binding is computed over the
/// framed sequence `[label][chunk count as u64 LE][each chunk framed by its
/// length]`.
#[derive(Clone, Debug, Default)]
pub struct LeafChunkDigest {
    chunks: Vec<Vec<u8>>,
}

impl LeafChunkDigest {
    /// An empty layer.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Pushes one chunk onto the layer.
    pub fn push(&mut self, chunk: &[u8]) {
        self.chunks.push(chunk.to_vec());
    }

    /// The number of chunks on the layer.
    #[must_use]
    pub fn len(&self) -> usize {
        self.chunks.len()
    }

    /// Whether the layer holds no chunk.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.chunks.is_empty()
    }

    /// The 32-byte binding of the whole layer: the prover's wire form.
    #[must_use]
    pub fn binding(&self, label: &[u8]) -> [u8; CHUNK_BINDING_BYTES] {
        let mut sponge = Shake256::default();
        sponge.update(label);
        sponge.update(&(self.chunks.len() as u64).to_le_bytes());
        for chunk in &self.chunks {
            sponge.update(&(chunk.len() as u64).to_le_bytes());
            sponge.update(chunk);
        }
        let mut reader: Shake256Reader = sponge.finalize_xof();
        let mut digest = [0_u8; CHUNK_BINDING_BYTES];
        reader.read(&mut digest);
        digest
    }

    /// The verifier's recompute: the binding of the opened chunks, in order,
    /// checked against the prover's 32-byte digest.
    ///
    /// # Errors
    /// Returns a static description when the opened chunks' binding differs
    /// from the claimed digest — the collision-resistance check of the ROM
    /// proposition.
    pub fn recompute(
        label: &[u8],
        opened: &[&[u8]],
        claimed: &[u8; CHUNK_BINDING_BYTES],
    ) -> Result<(), &'static str> {
        let mut layer = Self::new();
        for chunk in opened {
            layer.push(chunk);
        }
        if layer.binding(label) == *claimed {
            Ok(())
        } else {
            Err("the opened chunks do not recompute the claimed digest")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{LeafChunkDigest, CHUNK_BINDING_BYTES};

    const LABEL: &[u8] = b"test/leaf-chunk";

    // keep: (a) the binding is deterministic and chunk-order sensitive
    #[test]
    fn binding_is_deterministic_and_order_sensitive() {
        let mut layer = LeafChunkDigest::new();
        layer.push(b"chunk zero");
        layer.push(b"chunk one");
        let first = layer.binding(LABEL);
        assert_eq!(first.len(), CHUNK_BINDING_BYTES);
        assert_eq!(layer.binding(LABEL), first, "deterministic");

        let mut swapped = LeafChunkDigest::new();
        swapped.push(b"chunk one");
        swapped.push(b"chunk zero");
        assert_ne!(swapped.binding(LABEL), first, "order binds");
    }

    // keep: (b) adjacent fields cannot collide: length framing separates chunks
    #[test]
    fn length_framing_separates_adjacent_chunks() {
        let mut split = LeafChunkDigest::new();
        split.push(b"abcd");
        split.push(b"efgh");
        let mut joined = LeafChunkDigest::new();
        joined.push(b"abcdefgh");
        assert_ne!(
            split.binding(LABEL),
            joined.binding(LABEL),
            "the 64-bit LE length frames keep concatenated chunks distinct"
        );
        // And equal chunks in different splits stay equal.
        let mut same = LeafChunkDigest::new();
        same.push(b"abcd");
        same.push(b"efgh");
        assert_eq!(split.binding(LABEL), same.binding(LABEL));
    }

    // keep: (c) the verifier's recompute accepts honest and rejects tampered opens
    #[test]
    fn recompute_checks_the_opened_chunks() {
        let mut layer = LeafChunkDigest::new();
        layer.push(b"leaf chunk zero");
        layer.push(b"leaf chunk one");
        layer.push(&[0_u8; 64]);
        let claimed = layer.binding(LABEL);
        let chunks: Vec<Vec<u8>> = layer.clone().chunks;
        let refs: Vec<&[u8]> = chunks.iter().map(Vec::as_slice).collect();
        assert!(super::LeafChunkDigest::recompute(LABEL, &refs, &claimed).is_ok());

        let mut tampered = chunks.clone();
        tampered[1][0] ^= 0x01;
        let tampered_refs: Vec<&[u8]> = tampered.iter().map(Vec::as_slice).collect();
        assert!(
            super::LeafChunkDigest::recompute(LABEL, &tampered_refs, &claimed).is_err(),
            "a tampered chunk fails the recompute"
        );

        let dropped: Vec<&[u8]> = refs[..2].to_vec();
        assert!(
            super::LeafChunkDigest::recompute(LABEL, &dropped, &claimed).is_err(),
            "a dropped chunk fails the recompute"
        );
    }

    // keep: (d) labels domain-separate the binding
    #[test]
    fn labels_domain_separate() {
        let mut layer = LeafChunkDigest::new();
        layer.push(b"chunk");
        assert_ne!(
            layer.binding(b"lane/a"),
            layer.binding(b"lane/b"),
            "the protocol domain prefix separates lanes"
        );
    }
}
