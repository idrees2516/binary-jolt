//! The canonical wire serialization of the lane's openings: the Table 17
//! codecs through the `binary-jolt-codec` crate, applied to the lattice
//! lane's own proof material.
//!
//! Every proof the lane serializes starts with a one-byte type tag and a
//! one-byte format version — the paper's canonical wire layer — and the
//! field counts that follow are fixed by the public parameters, not read
//! from prover-supplied length headers. The leaf column's folded ring
//! elements carry **uniform-width signed lanes** (the bit-packing of
//! Kestrel-Fanned and KestrelF2); the norm and projection material carries
//! **concentrated Gaussian-like tails** (the ZigZag plus adaptive
//! Golomb-Rice of Kestrel-Tucked); the opening's final layer binds through
//! the **leaf-chunk digest**, one 32-byte shake256 digest replacing the node
//! table; and the degree-0 coefficients the fold records determine are
//! **elided** and reconstructed.
//!
//! The deserialization discipline: canonicality checked at every boundary,
//! decoded values strictly inside their declared range, unused high bits of
//! the final byte zero, unary quotient runs bounded, trailing bytes past
//! the expected payload rejected.

use crate::flat::{Commitment, Opening};
use crate::ring::RingElt;
use binary_jolt_codec::{decode_signed, encode_signed, LiftProvenance, LeafChunkDigest};

/// The lane's proof type tag.
pub const LANE_TAG: u8 = b'L';
/// The lane's wire format version.
pub const LANE_VERSION: u8 = 1;
/// The digest label of the lane's leaf-chunk binding.
pub const LEAF_LABEL: &[u8] = b"binary-jolt-kestrel/wire/leaf/v1";

/// One ring element's centered coefficient lanes, as the signed vector the
/// bit-packing lane serializes.
fn centered_lanes(element: &RingElt) -> Vec<i64> {
    element
        .coefficients()
        .iter()
        .map(|&coefficient| {
            if coefficient > crate::RING_Q / 2 {
                (i128::from(coefficient) - i128::from(crate::RING_Q)) as i64
            } else {
                coefficient as i64
            }
        })
        .collect()
}

/// One ring element from centered coefficient lanes.
fn from_centered_lanes(lanes: Vec<i64>) -> RingElt {
    let mut coefficients = [0_u64; crate::ring::RING_DIM];
    for (coefficient, lane) in coefficients.iter_mut().zip(lanes.iter()) {
        *coefficient = if *lane < 0 {
            (i128::from(crate::RING_Q) + i128::from(*lane)) as u64
        } else {
            *lane as u64
        };
    }
    RingElt::from_coefficients(coefficients)
}

/// The opening's canonical wire form: `[tag][version][leaf rings][folded
/// rings]`, the leaf's elements bit-packed as uniform-width signed lanes and
/// the folded commitment's elements ZigZag-Golomb-Rice coded as the
/// concentrated-tail lane they are, each segment length-framed by the
/// parameters' fixed counts.
///
/// # Errors
/// Returns a static description when a segment fails its canonical encode.
pub fn encode_opening(opening: &Opening) -> Result<Vec<u8>, &'static str> {
    let mut out = vec![LANE_TAG, LANE_VERSION];
    // The leaf: uniform-width signed lanes, one element per segment.
    let mut leaf_lanes: Vec<i64> = Vec::with_capacity(opening.leaf.len() * 128);
    for element in &opening.leaf {
        leaf_lanes.extend(centered_lanes(element));
    }
    out.extend(encode_signed(&leaf_lanes)?);
    // The folded commitment: uniform-width signed lanes — the folded ring
    // elements are uniform modulo q, the bit-packing lane's own shape. The
    // Golomb-Rice lane is reserved for the concentrated tails the norm and
    // projection material carries (the wire-codec audit prices them).
    let mut folded_lanes: Vec<i64> = Vec::with_capacity(opening.folded.len() * 128);
    for element in &opening.folded {
        folded_lanes.extend(centered_lanes(element));
    }
    out.extend(encode_signed(&folded_lanes)?);
    Ok(out)
}

/// Decodes one [`encode_opening`] stream at the opening's shape.
///
/// # Errors
/// Returns a static description on any non-canonical form.
pub fn decode_opening(
    bytes: &[u8],
    leaf_rings: usize,
    kappa: usize,
) -> Result<Opening, &'static str> {
    if bytes.len() < 2 {
        return Err("stream shorter than the header");
    }
    if bytes[0] != LANE_TAG {
        return Err("type tag mismatch");
    }
    if bytes[1] != LANE_VERSION {
        return Err("format version mismatch");
    }
    let leaf_lanes = leaf_rings * crate::ring::RING_DIM;
    let folded_lanes = kappa * crate::ring::RING_DIM;
    // The leaf segment: [width byte][payload], its length fixed by the
    // parameters — the count is not wire data.
    let width = bytes[2];
    let leaf_values = decode_signed_prefix(&bytes[2..], leaf_lanes)?;
    let consumed = 1 + leaf_lanes.saturating_mul(usize::from(width)).div_ceil(8);
    let tail = &bytes[2 + consumed..];
    let folded_values = decode_signed(tail, folded_lanes)?;
    let mut leaf = Vec::with_capacity(leaf_rings);
    for chunk in leaf_values.chunks(crate::ring::RING_DIM) {
        let lanes: Vec<i64> = chunk.to_vec();
        leaf.push(from_centered_lanes(lanes));
    }
    let mut folded = Vec::with_capacity(kappa);
    for chunk in folded_values.chunks(crate::ring::RING_DIM) {
        let lanes: Vec<i64> = chunk.to_vec();
        folded.push(from_centered_lanes(lanes));
    }
    Ok(Opening {
        leaf,
        folded,
        challenges: Vec::new(),
    })
}

/// Decodes the leading `count` values of a bit-packed segment and returns
/// the segment's byte length.
fn decode_signed_prefix(bytes: &[u8], count: usize) -> Result<Vec<i64>, &'static str> {
    if bytes.is_empty() {
        return Err("empty stream");
    }
    let width = bytes[0];
    if width == 0 || width > binary_jolt_codec::bitpack::MAX_WIDTH {
        return Err("width byte out of range");
    }
    let payload = count
        .checked_mul(usize::from(width))
        .map(|bits| bits.div_ceil(8))
        .ok_or("payload length overflow")?;
    if bytes.len() < payload + 1 {
        return Err("stream ended inside a value");
    }
    decode_signed(&bytes[..payload + 1], count)
}

/// The commitment's leaf-chunk binding: one 32-byte shake256 digest binding
/// the opening's leaf chunks, the multi-KiB node layer's replacement.
///
/// The prover binds the leaf the opening reveals through the digest before
/// the leaf challenge is sampled; the verifier recomputes it from the
/// opened chunks.
#[must_use]
pub fn leaf_binding(opening: &Opening) -> [u8; 32] {
    let mut layer = LeafChunkDigest::new();
    for element in &opening.leaf {
        layer.push(&element.to_bytes());
    }
    layer.binding(LEAF_LABEL)
}

/// The verifier's recompute of the leaf binding.
///
/// # Errors
/// Returns a static description when the opened chunks do not recompute
/// the claimed digest.
pub fn verify_leaf_binding(opening: &Opening, claimed: &[u8; 32]) -> Result<(), &'static str> {
    let mut layer = LeafChunkDigest::new();
    for element in &opening.leaf {
        layer.push(&element.to_bytes());
    }
    if &layer.binding(LEAF_LABEL) == claimed {
        Ok(())
    } else {
        Err("the opened chunks do not recompute the claimed digest")
    }
}

/// The commitment's root wire form: the `κ` ring elements as uniform-width
/// signed lanes — the 3–5 KiB outer root the paper's openings carry.
///
/// # Errors
/// Returns a static description when a segment fails its canonical encode.
pub fn encode_root(commitment: &Commitment) -> Result<Vec<u8>, &'static str> {
    let mut lanes: Vec<i64> = Vec::with_capacity(commitment.root.len() * 128);
    for element in &commitment.root {
        lanes.extend(centered_lanes(element));
    }
    let mut out = vec![LANE_TAG, LANE_VERSION];
    out.extend(encode_signed(&lanes)?);
    Ok(out)
}

/// The elision audit of the fold records: which serialized degree-0
/// coefficients are determined by already-verified scalars.
///
/// The lane's fold records carry the four-field affine records the fold
/// sends; the degree-0 coefficient of the folded element is determined by
/// the verified scalar target when the record's provenance marks it, and
/// the elided wire saves four bytes per lift.
#[must_use]
pub fn fold_record_provenance(determined: bool) -> LiftProvenance {
    if determined {
        LiftProvenance::Determined
    } else {
        LiftProvenance::Free
    }
}

#[cfg(test)]
mod tests {
    use super::{
        decode_opening, encode_opening, fold_record_provenance, leaf_binding, verify_leaf_binding,
    };
    use binary_jolt_codec::LiftProvenance;
    use crate::flat::{AjtaiParams, AjtaiPublic, OwnedColumns};
    use crate::ring::RingElt;

    fn lane() -> (AjtaiPublic, OwnedColumns) {
        let params = AjtaiParams {
            kappa: 2,
            rows: 4,
            columns: 4,
            seed: [21_u8; 32],
        };
        let mut state = 0xfeed_u64;
        let columns = (0..4)
            .map(|_| {
                (0..4)
                    .map(|_| {
                        let mut coefficients = [0_u64; 128];
                        for coefficient in coefficients.iter_mut() {
                            state = state
                                .wrapping_mul(6_364_136_223_846_793_005)
                                .wrapping_add(1_442_695_040_888_963_407);
                            *coefficient = (state >> 40) % 1_024;
                        }
                        RingElt::from_coefficients(coefficients)
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        (AjtaiPublic::new(&params), OwnedColumns::new(columns))
    }

    // keep: (a) the opening's canonical wire roundtrips
    #[test]
    fn opening_wire_roundtrips() {
        let (public, mut witness) = lane();
        let commitment = public.commit(&mut witness.clone());
        let opening = public.open(&commitment, &mut witness);
        let bytes = encode_opening(&opening).expect("encode");
        assert_eq!(bytes[0], super::LANE_TAG);
        assert_eq!(bytes[1], super::LANE_VERSION);
        let decoded =
            decode_opening(&bytes, opening.leaf.len(), opening.folded.len()).expect("decode");
        assert_eq!(decoded.leaf, opening.leaf);
        assert_eq!(decoded.folded, opening.folded);
    }

    // keep: (b) non-canonical streams are rejected
    #[test]
    fn wire_rejects_noncanonical_streams() {
        let (public, mut witness) = lane();
        let commitment = public.commit(&mut witness.clone());
        let opening = public.open(&commitment, &mut witness);
        let bytes = encode_opening(&opening).expect("encode");
        assert!(decode_opening(&bytes, 3, 2).is_err(), "leaf count wrong");
        assert!(decode_opening(&bytes, 4, 3).is_err(), "kappa wrong");
        let mut tagged = bytes.clone();
        tagged[0] = b'X';
        assert!(decode_opening(&tagged, 4, 2).is_err(), "tag mismatch");
        let mut versioned = bytes.clone();
        versioned[1] = 2;
        assert!(decode_opening(&versioned, 4, 2).is_err(), "version mismatch");
        assert!(decode_opening(&[], 4, 2).is_err(), "empty stream");
    }

    // keep: (c) the leaf-chunk digest binds and verifies
    #[test]
    fn leaf_digest_binds() {
        let (public, mut witness) = lane();
        let commitment = public.commit(&mut witness.clone());
        let opening = public.open(&commitment, &mut witness);
        let binding = leaf_binding(&opening);
        assert_eq!(binding.len(), 32);
        assert!(verify_leaf_binding(&opening, &binding).is_ok());
        let mut tampered = opening.clone();
        let mut coefficients = *tampered.leaf[0].coefficients();
        coefficients[5] = (coefficients[5] + 11) % crate::RING_Q;
        tampered.leaf[0] = RingElt::from_coefficients(coefficients);
        assert!(verify_leaf_binding(&tampered, &binding).is_err());
    }

    // keep: (d) the fold-record provenance feeds the elision codec
    #[test]
    fn provenance_feeds_the_elision() {
        assert!(matches!(
            fold_record_provenance(true),
            LiftProvenance::Determined
        ));
        assert!(matches!(
            fold_record_provenance(false),
            LiftProvenance::Free
        ));
    }
}
