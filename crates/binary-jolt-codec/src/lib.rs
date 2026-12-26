//! The Kestrel wire-codec lane: the canonical encodings of the paper's Table 17 and
//! the memory-hierarchy disciplines its engineering laws teach, brought to our stack
//! as wire-only levers with zero soundness content.
//!
//! The paper's own wire audit found three techniques that attack exactly the class
//! of our 13.9 KiB floor of outer constraint sumchecks and round records, none
//! requiring a cryptographic change:
//!
//! - **[`zigzag`]** — ZigZag followed by optimal-shift Golomb-Rice coding on short
//!   signed integer vectors: `z → 2z / −2z−1`, one shift byte `k ∈ {0,…,48}`,
//!   `k` raw bits and a unary quotient tail, adapting to concentrated Gaussian-like
//!   distributions at a fraction of fixed-width packing (the Kestrel-Tucked tail).
//! - **[`bitpack`]** — minimal-width two's-complement bit-packing for uniform-width
//!   signed vectors (the Kestrel-Fanned/KestrelF2 lane): one width byte
//!   `b ∈ {1,…,64}` and `⌈n·b/8⌉` payload bytes.
//! - **[`elision`]** — degree-0 lift elision: a serialized element's constant
//!   coefficient that is determined by an already-verified scalar is omitted on
//!   the wire and reconstructed deterministically — four bytes per lift, sixteen
//!   per layer in their lane, against the same class of determined fields our
//!   round records and sumcheck messages serialize.
//! - **[`leaf_digest`]** — the leaf-chunk digest: one 32-byte shake256 digest
//!   binding the final layer's commitment nodes before the leaf challenge, with
//!   the verifier recomputing it from the opened chunks, replacing multi-KiB
//!   commitment nodes (their Proposition 4.9, collision resistance in the ROM).
//!
//! The same discipline governs our serialization boundary: deserialization checks
//! canonicality at every boundary and rejects malformed inputs immediately —
//! decoded values lie strictly inside their declared range, unused high bits in the
//! final byte of a bit-packed or Golomb-Rice stream are zero, unary quotient runs
//! are bounded against shift overflow, and trailing bytes past the expected payload
//! fail verification.
//!
//! # The streaming disciplines
//!
//! Two engineering laws of the paper's flat-lattice stack transfer to our hash
//! stack even though the commitment differs ([`narrow`] and [`prefix`]):
//!
//! - **Narrow-witness streaming** — witnesses never widen `i8`/`i16`/`i32` lanes to
//!   64-bit in DRAM; lookup traces stay in sparse index form until registers. Our
//!   trace builders have the same narrow-value profile.
//! - **Active-prefix compaction** — in-place compaction of structurally-zero
//!   trailing columns across sumchecks, the analog of our deferred-codeword
//!   working-set management.
//!
//! [`audit`] is the audit pass itself: it walks a serialized field table, asks
//! which fields are determined by already-verified scalars, and prices the three
//! levers against the floor — a one-to-two-KiB-class lever with zero soundness
//! content, compounding across every tier we ship.

pub mod audit;
pub mod bitpack;
pub mod elision;
pub mod leaf_digest;
pub mod narrow;
pub mod prefix;
pub mod zigzag;

pub use audit::{audit_floor, AuditReport, FloorField};
pub use bitpack::{decode_signed, encode_signed, signed_width};
pub use elision::{decode_lifts, encode_lifts, LiftProvenance};
pub use leaf_digest::{LeafChunkDigest, CHUNK_BINDING_BYTES};
pub use narrow::{NarrowWitnessBuf, NarrowWidth};
pub use prefix::compact_active_prefix;
pub use zigzag::{decode_golomb_rice, encode_golomb_rice, optimal_shift, zigzag_encode, zigzag_decode, MAX_SHIFT};

/// The shake256 domain-separation label of this codec's leaf-chunk digest.
pub const LEAF_DIGEST_LABEL: &[u8] = b"binary-jolt-codec/leaf-chunk/v1";
