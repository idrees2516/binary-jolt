//! The chained multi-block port call: consecutive compressions inside the
//! precompile table.
//!
//! A single-block port call reads the chaining value from a read port and
//! writes the new one through a write port, so hashing a `K`-block message
//! bounces `h[0..7]` through RV64I RAM `K − 1` times: `2(K − 1)` port
//! traversals of eight words each. The multi-block ABI the BLAKE2s port-call
//! spec proposes (`specs/blake2s-port-calls.md`, the multi-block section)
//! covers the whole chain with one call: only the first block's chaining value
//! is read from RAM and only the last block's output written back, and the
//! interior chaining values stay inside the committed table — consecutive rows
//! of the boundary, one per compression, with the link
//!
//! ```text
//! cv^{j+1}_i ⊕ out^j_i = 0    (j = 0..K−2, i = 0..8),
//! ```
//!
//! a linear constraint the memory-port reduction folds into its linear
//! checks, at the same 512-word-per-row bound as the single-block record.
//!
//! [`ChainInput`] is the ABI's guest-side shape and
//! [`chained_compress`](crate::blake2s::compress) runs the reference;
//! [`generate_honest_chain`](crate::witness::generate_honest_chain) lays the
//! chain's `K` rows into one boundary whose consecutive rows satisfy the link,
//! the property this crate's tests pin.

/// A chained sequence of compressions: the multi-block ABI's guest-side shape.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainInput {
    /// The initial chaining value, the only one read from RAM.
    pub cv: [u32; 8],
    /// The message blocks, little-endian words.
    pub blocks: Vec<[u32; 16]>,
    /// The counter of the chain's first block, its byte offset.
    pub first_t: u64,
    /// The counter of the chain's final block, its byte offset.
    pub last_t: u64,
    /// The final-block flag on the last block.
    pub last: bool,
}

impl ChainInput {
    /// The chain's length, its block count.
    #[must_use]
    pub fn blocks(&self) -> usize {
        self.blocks.len()
    }

    /// The counter of block `j`: the interior blocks advance by the block
    /// size from `first_t`, the final block carries `last_t` — a partial final
    /// block's byte count closes below its full-block offset.
    #[must_use]
    pub fn t(&self, j: usize) -> u64 {
        if j + 1 == self.blocks.len() {
            self.last_t
        } else {
            self.first_t + u64::try_from(64 * j).unwrap_or(0)
        }
    }

    /// Whether block `j` is the chain's last.
    #[must_use]
    pub fn is_last(&self, j: usize) -> bool {
        self.last && j + 1 == self.blocks.len()
    }
}

/// The multi-block compression of a chain: `K` consecutive BLAKE2s
/// compressions with each output feeding the next chaining value, RFC 7693's
/// message digest without the parameterized initialization and padding.
///
/// Only the returned final chaining value leaves the chain; the interior ones
/// never exist outside the compression.
#[must_use]
pub fn chained_compress(chain: &ChainInput) -> [u32; 8] {
    let mut cv = chain.cv;
    for (j, block) in chain.blocks.iter().enumerate() {
        cv = crate::blake2s::compress(&cv, block, chain.t(j), chain.is_last(j)).out;
    }
    cv
}

/// The chains of a multi-block message under a parameterized chaining value,
/// RFC 7693's lazy buffering: `K` blocks with the last zero-padded to 64 bytes,
/// the first counter at 64 and the last at the message's byte length.
#[must_use]
pub fn message_chain(h0: [u32; 8], message: &[u8]) -> ChainInput {
    let non_last = message.len().div_ceil(64).saturating_sub(1);
    let mut blocks = Vec::with_capacity(non_last + 1);
    for i in 0..non_last {
        blocks.push(crate::blake2s::block_words(&message[64 * i..64 * (i + 1)]));
    }
    let start = 64 * non_last;
    let mut buf = [0u8; 64];
    buf[..message.len() - start].copy_from_slice(&message[start..]);
    blocks.push(crate::blake2s::block_words(&buf));
    ChainInput {
        cv: h0,
        blocks,
        first_t: 64,
        last_t: u64::try_from(message.len()).unwrap_or(0),
        last: true,
    }
}
