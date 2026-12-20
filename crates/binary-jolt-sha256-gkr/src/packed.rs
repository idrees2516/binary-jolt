//! The RMFE-packed AND-product kernel.
//!
//! The layered sumcheck's summand carries the product of the two gate-input form
//! values, which are bits in the heaviest, unpadded round; the clear round
//! computation multiplies them one field element at a time. This kernel ports the
//! Keccak GKR's packed-RMFE technique — the model the book's precompile chapter
//! names for making wide layers competitive — to that product: sixteen gate pairs
//! ride one field multiplication, and the projection recovers the sixteen ANDs.
//! With `2^16` instance-gate cells the packing-bound path spends one field
//! multiplication per sixteen cells instead of one per cell; see
//! `examples/throughput.rs` for the measurement, including the field-multiplication
//! counts behind the `mul-count` feature.

use crate::rmfe::{Rmfe, RMFE};
use crate::F128;

/// The number of gate pairs one packed multiplication covers.
pub const PACK: usize = crate::rmfe::PACK;

/// The AND of packed bit tables, one field multiplication per sixteen pairs.
///
/// Bit `i` of each word is the pair's `i`-th input. The result is the packed ANDs.
#[must_use]
pub fn and_packed_words(a: &[u16], b: &[u16]) -> Vec<u16> {
    a.iter()
        .zip(b)
        .map(|(&va, &vb)| {
            let product = F128::from_raw(u128::from(RMFE.embed(va)))
                * F128::from_raw(u128::from(RMFE.embed(vb)));
            // The product of two degree-23 polynomials fits in 47 bits.
            RMFE.project(product.to_raw() as u64)
        })
        .collect()
}

/// The AND of two bit tables, one field multiplication per pair.
///
/// The scalar reference for [`and_packed_words`].
#[must_use]
pub fn and_scalar(a: &[bool], b: &[bool]) -> Vec<bool> {
    let one = F128::from_raw(1);
    a.iter()
        .zip(b)
        .map(|(x, y)| {
            F128::from_raw(u128::from(u8::from(*x))) * F128::from_raw(u128::from(u8::from(*y)))
                == one
        })
        .collect()
}

/// Pack a bit table into words of sixteen bits.
#[must_use]
pub fn pack_bits(bits: &[bool]) -> Vec<u16> {
    bits.chunks(PACK)
        .map(|chunk| {
            chunk
                .iter()
                .enumerate()
                .fold(0u16, |acc, (i, bit)| acc | u16::from(*bit) << i)
        })
        .collect()
}

/// Unpack words of sixteen bits into a bit table.
#[must_use]
pub fn unpack_bits(words: &[u16]) -> Vec<bool> {
    let mut bits = Vec::with_capacity(words.len() * PACK);
    for word in words {
        for i in 0..PACK {
            bits.push(word >> i & 1 == 1);
        }
    }
    bits
}

/// The AND of two bit tables through the packed kernel.
///
/// Trailing entries beyond a multiple of [`PACK`] are treated as false.
#[must_use]
pub fn and_packed(a: &[bool], b: &[bool]) -> Vec<bool> {
    unpack_bits(&and_packed_words(&pack_bits(a), &pack_bits(b)))
}

/// The embedding in use, for tests of the projection property.
#[must_use]
pub fn rmfe() -> &'static Rmfe {
    &RMFE
}
