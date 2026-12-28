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
use crate::folding::{FoldingProof, FoldingParams, LayerRecord};
use crate::ring::RingElt;
use binary_jolt_codec::{
    decode_signed, encode_signed, LiftProvenance, LeafChunkDigest,
    zigzag::{decode_golomb_rice, encode_golomb_rice},
};

/// The lane's proof type tag.
pub const LANE_TAG: u8 = b'L';
/// The lane's wire format version.
pub const LANE_VERSION: u8 = 1;
/// The folding proof's type tag.
pub const FOLD_TAG: u8 = b'F';
/// The folding proof's wire format version.
pub const FOLD_VERSION: u8 = 1;
/// The digest label of the lane's leaf-chunk binding.
pub const LEAF_LABEL: &[u8] = b"binary-jolt-kestrel/wire/leaf/v1";
/// The digest label of the folding layers' leaf bindings.
pub const FOLD_LEAF_LABEL: &[u8] = b"binary-jolt-kestrel/wire/folding-leaf/v1";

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

/// The folding proof's wire mode: which leaf discipline the serializer
/// runs — the spike's exact-identity reveal, or the paper's digest tail
/// (the Table 17 leaf-chunk digest replacing the multi-KiB leaf nodes).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireMode {
    /// Every layer's leaf rides the wire in the clear, uniform-width
    /// signed lanes — the spike's exact-identity mode.
    RevealLeaves,
    /// Every layer's leaf binds through one 32-byte shake256 digest — the
    /// paper's opening shape; the folding sumcheck's round-by-round
    /// transcript is the stated elision that replaces the identity checks.
    DigestTail,
}

/// One layer's leaf binding at digest-tail mode: the 32-byte shake256
/// digest over the layer's leaf chunks.
#[must_use]
pub fn layer_leaf_digest(record: &LayerRecord) -> [u8; 32] {
    let mut layer = LeafChunkDigest::new();
    for element in &record.leaf {
        layer.push(&element.to_bytes());
    }
    layer.binding(FOLD_LEAF_LABEL)
}

/// One `u32` length frame, little-endian.
fn frame_length(out: &mut Vec<u8>, length: usize) {
    let bytes = u32::try_from(length).expect("the segment length fits u32");
    out.extend_from_slice(&bytes.to_le_bytes());
}

/// Reads one `u32` length frame and returns `(length, bytes after the
/// frame header)` — the caller slices the segment and keeps the remainder.
fn read_frame(bytes: &[u8]) -> Result<(usize, &[u8]), &'static str> {
    if bytes.len() < 4 {
        return Err("stream ended inside a length frame");
    }
    let mut frame = [0_u8; 4];
    frame.copy_from_slice(&bytes[..4]);
    let length = u32::from_le_bytes(frame) as usize;
    let after = &bytes[4..];
    if after.len() < length {
        return Err("stream ended inside a segment");
    }
    Ok((length, after))
}

/// The folding proof's canonical wire: `[F][version][layers][mode]` then,
/// per layer, `[len][root lanes bit-packed]`, the leaf (`[len][lanes]` or
/// the 32-byte digest at digest-tail mode), `[len][folded lanes]`, and
/// `[len][projection ZigZag-Golomb-Rice]`, closed by the tail's own
/// Golomb-Rice segment — the Table 17 discipline end to end: uniform-width
/// bit-packing for the uniform commitment material, the concentrated-tail
/// codec for the projections and the revealed tail.
///
/// # Errors
/// Returns a static description when a segment fails its canonical encode.
pub fn encode_folding(
    proof: &FoldingProof,
    mode: WireMode,
) -> Result<Vec<u8>, &'static str> {
    let mut out = vec![
        FOLD_TAG,
        FOLD_VERSION,
        u8::try_from(proof.layers.len()).map_err(|_| "the layer count overflows the byte")?,
        if mode == WireMode::RevealLeaves { 1 } else { 2 },
    ];
    for record in &proof.layers {
        // The root: uniform-width signed lanes.
        let mut root_lanes = Vec::with_capacity(record.commitment.root.len() * 128);
        for element in &record.commitment.root {
            root_lanes.extend(centered_lanes(element));
        }
        let root_segment = encode_signed(&root_lanes)?;
        frame_length(&mut out, root_segment.len());
        out.extend_from_slice(&root_segment);
        // The leaf: the reveal's lanes, or the 32-byte digest.
        match mode {
            WireMode::RevealLeaves => {
                let mut leaf_lanes = Vec::with_capacity(record.leaf.len() * 128);
                for element in &record.leaf {
                    leaf_lanes.extend(centered_lanes(element));
                }
                let leaf_segment = encode_signed(&leaf_lanes)?;
                frame_length(&mut out, leaf_segment.len());
                out.extend_from_slice(&leaf_segment);
            }
            WireMode::DigestTail => {
                frame_length(&mut out, 32);
                out.extend_from_slice(&layer_leaf_digest(record));
            }
        }
        // The folded commitment: uniform-width signed lanes.
        let mut folded_lanes = Vec::with_capacity(record.folded.len() * 128);
        for element in &record.folded {
            folded_lanes.extend(centered_lanes(element));
        }
        let folded_segment = encode_signed(&folded_lanes)?;
        frame_length(&mut out, folded_segment.len());
        out.extend_from_slice(&folded_segment);
        // The projection: the concentrated-tail codec.
        let projection_segment = encode_golomb_rice(&record.projection);
        frame_length(&mut out, projection_segment.len());
        out.extend_from_slice(&projection_segment);
    }
    // The revealed tail.
    let tail_segment = encode_golomb_rice(&proof.tail);
    frame_length(&mut out, tail_segment.len());
    out.extend_from_slice(&tail_segment);
    Ok(out)
}

/// One decoded layer's wire material, for the roundtrip checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerWire {
    /// The root's centered lanes.
    pub root_lanes: Vec<i64>,
    /// The leaf's centered lanes (reveal mode only).
    pub leaf_lanes: Option<Vec<i64>>,
    /// The folded commitment's centered lanes.
    pub folded_lanes: Vec<i64>,
    /// The handed-up projection.
    pub projection: Vec<i64>,
}

/// Decodes one [`encode_folding`] stream in reveal mode at `params`' shape.
///
/// # Errors
/// Returns a static description on any non-canonical form.
pub fn decode_folding(
    bytes: &[u8],
    params: &FoldingParams,
) -> Result<(Vec<LayerWire>, Vec<i64>), &'static str> {
    if bytes.len() < 4 {
        return Err("stream shorter than the header");
    }
    if bytes[0] != FOLD_TAG {
        return Err("type tag mismatch");
    }
    if bytes[1] != FOLD_VERSION {
        return Err("format version mismatch");
    }
    let layers = usize::from(bytes[2]);
    if layers != params.layers {
        return Err("layer count mismatch");
    }
    if bytes[3] != 1 {
        return Err("only the reveal mode decodes to material");
    }
    let mut rest = &bytes[4..];
    let mut records = Vec::with_capacity(layers);
    for layer in 0..layers {
        let shape = if layer == 0 {
            (params.rows, params.columns)
        } else {
            (crate::kn::ROWS / crate::ring::RING_DIM, 1)
        };
        // The root segment.
        let (root_len, after_root) = read_frame(rest)?;
        let root_lanes =
            decode_signed(&after_root[..root_len], params.kappa * crate::ring::RING_DIM)?;
        rest = &after_root[root_len..];
        // The leaf segment.
        let (leaf_len, after_leaf) = read_frame(rest)?;
        let leaf_lanes = decode_signed(
            &after_leaf[..leaf_len],
            shape.0 * crate::ring::RING_DIM,
        )?;
        rest = &after_leaf[leaf_len..];
        // The folded segment.
        let (folded_len, after_folded) = read_frame(rest)?;
        let folded_lanes =
            decode_signed(&after_folded[..folded_len], params.kappa * crate::ring::RING_DIM)?;
        rest = &after_folded[folded_len..];
        // The projection segment.
        let (projection_len, after_projection) = read_frame(rest)?;
        let projection = decode_golomb_rice(
            &after_projection[..projection_len],
            crate::kn::ROWS,
        )?;
        rest = &after_projection[projection_len..];
        records.push(LayerWire {
            root_lanes,
            leaf_lanes: Some(leaf_lanes),
            folded_lanes,
            projection,
        });
    }
    // The tail segment.
    let (tail_len, after_tail) = read_frame(rest)?;
    let tail = decode_golomb_rice(&after_tail[..tail_len], crate::kn::ROWS)?;
    if !after_tail[tail_len..].is_empty() {
        return Err("trailing bytes past the payload");
    }
    Ok((records, tail))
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
            witness_bound: 1024,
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

    // keep: (e) the folding proof's wire roundtrips in reveal mode
    #[test]
    fn folding_wire_roundtrips() {
        use crate::folding::{FoldingParams, KestrelFolding};
        let params = FoldingParams {
            kappa: 2,
            rows: 8,
            columns: 16,
            layers: 3,
            seed: [0x5A_u8; 32],
            witness_bound: 1024,
        };
        let mut state = 0xc0ffee_u64;
        let columns = (0..16)
            .map(|_| {
                (0..8)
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
        let witness = crate::flat::OwnedColumns::new(columns);
        let protocol = KestrelFolding::new(&params).expect("the regime");
        let proof = protocol.prove(&witness).expect("the honest lift");
        let bytes = super::encode_folding(&proof, super::WireMode::RevealLeaves).expect("encode");
        assert_eq!(bytes[0], super::FOLD_TAG);
        assert_eq!(bytes[1], super::FOLD_VERSION);
        let (records, tail) = super::decode_folding(&bytes, &params).expect("decode");
        assert_eq!(records.len(), 3);
        assert_eq!(tail, proof.tail);
        for (record, wire) in proof.layers.iter().zip(records.iter()) {
            let mut root_lanes = Vec::new();
            for element in &record.commitment.root {
                root_lanes.extend(super::centered_lanes(element));
            }
            let mut leaf_lanes = Vec::new();
            for element in &record.leaf {
                leaf_lanes.extend(super::centered_lanes(element));
            }
            let mut folded_lanes = Vec::new();
            for element in &record.folded {
                folded_lanes.extend(super::centered_lanes(element));
            }
            assert_eq!(wire.root_lanes, root_lanes);
            assert_eq!(wire.leaf_lanes.as_ref().expect("reveal"), &leaf_lanes);
            assert_eq!(wire.folded_lanes, folded_lanes);
            assert_eq!(wire.projection, record.projection);
        }
    }

    // keep: (f) the digest-tail mode prices strictly below the reveal —
    // the paper's opening shape against the spike's exact-identity mode
    #[test]
    fn digest_tail_prices_below_reveal() {
        use crate::folding::{FoldingParams, KestrelFolding};
        let params = FoldingParams {
            kappa: 2,
            rows: 8,
            columns: 16,
            layers: 3,
            seed: [0x5A_u8; 32],
            witness_bound: 1024,
        };
        let mut state = 0xc0ffee_u64;
        let columns = (0..16)
            .map(|_| {
                (0..8)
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
        let witness = crate::flat::OwnedColumns::new(columns);
        let protocol = KestrelFolding::new(&params).expect("the regime");
        let proof = protocol.prove(&witness).expect("the honest lift");
        let reveal =
            super::encode_folding(&proof, super::WireMode::RevealLeaves).expect("encode");
        let digest =
            super::encode_folding(&proof, super::WireMode::DigestTail).expect("encode");
        assert!(digest.len() < reveal.len());
        // The digest mode's byte profile is the paper-shaped estimate the
        // scorecards report beside the reveal's exact bytes.
        let reveal_leaves: usize = proof
            .layers
            .iter()
            .map(|record| record.leaf.len() * 128 * 8)
            .sum();
        assert!(reveal.len() > reveal_leaves);
    }

    // keep: (g) non-canonical folding streams are rejected
    #[test]
    fn folding_wire_rejects_noncanonical_streams() {
        use crate::folding::{FoldingParams, KestrelFolding};
        let params = FoldingParams {
            kappa: 2,
            rows: 8,
            columns: 16,
            layers: 2,
            seed: [0x5A_u8; 32],
            witness_bound: 1024,
        };
        let mut state = 0xbeef_u64;
        let columns = (0..16)
            .map(|_| {
                (0..8)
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
        let witness = crate::flat::OwnedColumns::new(columns);
        let protocol = KestrelFolding::new(&params).expect("the regime");
        let proof = protocol.prove(&witness).expect("the honest lift");
        let bytes = super::encode_folding(&proof, super::WireMode::RevealLeaves).expect("encode");
        let mut tagged = bytes.clone();
        tagged[0] = b'X';
        assert!(super::decode_folding(&tagged, &params).is_err());
        let mut versioned = bytes.clone();
        versioned[1] = 9;
        assert!(super::decode_folding(&versioned, &params).is_err());
        let digest_mode = super::encode_folding(&proof, super::WireMode::DigestTail)
            .expect("encode");
        assert!(super::decode_folding(&digest_mode, &params).is_err());
        let truncated = &bytes[..bytes.len() - 1];
        assert!(super::decode_folding(truncated, &params).is_err());
    }
}
