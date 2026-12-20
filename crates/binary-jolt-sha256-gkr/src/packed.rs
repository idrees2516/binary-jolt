//! The RMFE-packed kernel and the protocol-level packing it carries.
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
//!
//! The protocol level rides the same embedding, the way the Keccak GKR does: a
//! batch's instance dimension packs sixteen instances wide, the layer sumchecks
//! never bind the pack's four inner coordinates, and the claims weigh instances by
//! [`instance_weights`] — the unit-vector embeddings evaluated at the sampled
//! product point. The nonlinear part of each layer's claim discharges through one
//! product polynomial whose mu-projection [`project_mu`] checks, while
//! [`gate_product`] computes a pack's unprojected gate polynomial and the subset-sum
//! tables of [`weight_tables`] expand a pack's bits into the mu-weighted tables the
//! sumchecks fold.

use crate::rmfe::{Rmfe, RMFE};
use crate::F128;

/// The number of gate pairs one packed multiplication covers.
pub use crate::rmfe::PACK;
/// The coefficients of a product of two embeddings.
pub use crate::rmfe::PROD_BITS;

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

/// The instance weights of a claim made at the product point `s`: each unit
/// vector's embedding evaluated at `s`. A pack's bits, embedded, evaluate at `s` to
/// the instance-weighted pack value, so the claims a layer leaves on shallower
/// tables keep this weighting through the polynomial point.
#[must_use]
pub fn instance_weights(s: F128) -> [F128; PACK] {
    let powers = powers_of(s);
    RMFE.emb.map(|mut embedding| {
        let mut value = F128::from_raw(0);
        while embedding != 0 {
            value += powers[embedding.trailing_zeros() as usize];
            embedding &= embedding - 1;
        }
        value
    })
}

/// The powers `1, s, .., s^23` of a product point.
fn powers_of(s: F128) -> [F128; crate::rmfe::EMBED_BITS] {
    let mut powers = [F128::from_raw(1); crate::rmfe::EMBED_BITS];
    for b in 1..crate::rmfe::EMBED_BITS {
        powers[b] = powers[b - 1] * s;
    }
    powers
}

/// The sum of a pack's instance weights: the factor the linear parts of a layer's
/// summand ride at the pack level, the evaluation of the all-ones embedding at the
/// product point.
#[must_use]
pub fn kappa(mu: &[F128; PACK]) -> F128 {
    mu.iter().copied().sum()
}

/// The mu-projection of a product polynomial: the value a pack's gate outputs take
/// under the instance weights `mu`. Coefficient `b` weighs the sum of `mu` over the
/// instances its transposed projection mask selects, and the projection masks come
/// from the embedding, so the check ties the product polynomial to the layer's
/// claim whatever instance weights the claim carries.
#[must_use]
pub fn project_mu(product: &[F128; PROD_BITS], mu: &[F128; PACK]) -> F128 {
    let masks = RMFE.coefficient_masks();
    let subsets = weight_tables(mu);
    product
        .iter()
        .zip(masks)
        .map(|(&coefficient, mask)| coefficient * subset(mask, &subsets))
        .sum()
}

/// A pack's unprojected gate polynomial: the product of the two input embeddings
/// plus the linear part as a product with the all-ones embedding, two field
/// multiplications per pack of sixteen cells. Its degree is at most 46, below the
/// reduction threshold, and its projection at the pack's instances is the pack's
/// gate values `a & b + c`.
#[must_use]
pub fn gate_product(a: u16, b: u16, c: u16) -> F128 {
    let ones = u128::from(RMFE.ones());
    F128::from_raw(u128::from(RMFE.embed(a))) * F128::from_raw(u128::from(RMFE.embed(b)))
        + F128::from_raw(ones) * F128::from_raw(u128::from(RMFE.embed(c)))
}

/// The byte subset-sum tables of an instance-weight vector: table half `h`, entry
/// `v`, is the sum of `mu[8h + i]` over the set bits `i` of byte `v`.
#[must_use]
pub fn weight_tables(mu: &[F128; PACK]) -> [[F128; 256]; 2] {
    let mut tables = [[F128::from_raw(0); 256]; 2];
    for (half, weights) in mu.as_chunks::<8>().0.iter().enumerate() {
        for (bit, weight) in weights.iter().enumerate() {
            let (low, high) = tables[half].split_at_mut(1 << bit);
            for (out, base) in high.iter_mut().zip(low) {
                *out = *base + *weight;
            }
        }
    }
    tables
}

/// The mu-weighted value of one pack's sixteen bits: `sum_i mu[i] * bit_i(bits)`,
/// through the byte subset sums.
#[must_use]
pub fn weighted(bits: u16, tables: &[[F128; 256]; 2]) -> F128 {
    subset(bits, tables)
}

/// The subset-sum value of a sixteen-bit mask through the byte tables.
fn subset(mask: u16, tables: &[[F128; 256]; 2]) -> F128 {
    let [low, high] = mask.to_le_bytes();
    tables[0][usize::from(low)] + tables[1][usize::from(high)]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn powers_of_s(s: F128) -> [F128; crate::rmfe::EMBED_BITS] {
        let mut powers = [F128::from_raw(1); crate::rmfe::EMBED_BITS];
        for b in 1..crate::rmfe::EMBED_BITS {
            powers[b] = powers[b - 1] * s;
        }
        powers
    }

    // The instance weights are the unit embeddings evaluated at s, so a pack's
    // bits, embedded and evaluated, equal the instance-weighted pack value.
    #[test]
    fn instance_weights_evaluate_embeddings() {
        let s = F128::from_raw(0x1656_67f1_9e37_79f9_9e37_79b9_7f4a_7c15);
        let mu = instance_weights(s);
        let powers = powers_of_s(s);
        for (i, &weight) in mu.iter().enumerate() {
            let value: F128 = (0..crate::rmfe::EMBED_BITS)
                .filter(|b| RMFE.emb[i] >> b & 1 == 1)
                .map(|b| powers[b])
                .sum();
            assert_eq!(weight, value, "instance {i}");
        }
        let bits: u16 = 0x7f3a;
        let embedded = F128::from_raw(u128::from(RMFE.embed(bits)));
        let evaluated: F128 = (0..crate::rmfe::EMBED_BITS)
            .filter(|b| embedded.to_raw() >> b & 1 == 1)
            .map(|b| powers[b])
            .sum();
        let weighted_value: F128 = (0..PACK)
            .filter(|i| bits >> i & 1 == 1)
            .map(|i| mu[i])
            .sum();
        assert_eq!(evaluated, weighted_value);
    }

    // The mu-projection of a product polynomial equals the instance-weighted sum of
    // the pack's gate outputs, for random weights and inputs.
    #[test]
    fn project_mu_matches_the_weighted_projection() {
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            x = x
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            x ^ x >> 31
        };
        for _ in 0..128 {
            let mu = std::array::from_fn(|_| {
                F128::from_raw(u128::from(next()) | u128::from(next()) << 64)
            });
            let (a, b, c) = (next() as u16, next() as u16, next() as u16);
            let product = gate_product(a, b, c);
            let bits = product.to_raw() as u64;
            let coefficients: [F128; PROD_BITS] =
                std::array::from_fn(|bit| F128::from_raw(u128::from((bits >> bit) & 1)));
            let value: F128 = (0..PACK)
                .map(|i| {
                    let bit = (a >> i & 1) & (b >> i & 1) ^ (c >> i & 1);
                    mu[i] * F128::from_raw(u128::from(u64::from(bit)))
                })
                .sum();
            assert_eq!(project_mu(&coefficients, &mu), value);
        }
    }

    // The weighted pack value through the byte subset sums equals the direct sum.
    #[test]
    fn weighted_matches_the_direct_sum() {
        let s = F128::from_raw(0x0d1b_54a3_2d19_2ed0_4568_64fb_8ad0_c9f7);
        let mu = instance_weights(s);
        let tables = weight_tables(&mu);
        let mut x = 0x1234_5678_9abc_def0u64;
        for _ in 0..64 {
            x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let bits = x as u16;
            let direct: F128 = (0..PACK)
                .filter(|i| bits >> i & 1 == 1)
                .map(|i| mu[i])
                .sum();
            assert_eq!(weighted(bits, &tables), direct);
        }
    }
}
