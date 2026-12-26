//! Degree-0 lift elision: a serialized element's constant coefficient that is
//! determined by an already-verified scalar is omitted on the wire and
//! reconstructed deterministically (the Kestrel-Tucked `K0`-lift codec, Table 17
//! row three).
//!
//! Their lane transmits four lift elements per folding layer, each embedding
//! eight base-field coefficients into `K0 ≅ F̄_q8`; because each element's
//! degree-0 coefficient is determined directly by the verified scalar target
//! (`y_i` or `v`), the prover omits those constant terms on the wire and the
//! verifier reconstructs them — four bytes saved per lift, sixteen per layer, and
//! sixteen on the limb bridge. The mechanism is the audit question for our own
//! serialization: which of our serialized fields are determined by already-verified
//! scalars?
//!
//! The codec here is the field-agnostic core: a lift is a fixed-width record of
//! big-endian words, one of which — the degree-0 coefficient, word zero — may be
//! elided when the caller marks it determined. The wire form is one elision bitmap
//! byte (bit `i` set: lift `i` elides its constant term), then the lifts' words,
//! the elided word skipped, the bitmap itself carrying no soundness content: the
//! verifier reconstructs every elided coefficient from scalars it already verified
//! through the caller's [`LiftProvenance`] closure.

/// Which coefficient of a lift record is elidable: word zero, the degree-0 term.
pub const DEGREE_ZERO_WORD: usize = 0;

/// How the verifier recovers an elided degree-0 coefficient: the scalar that
/// determines it, already verified at this point of the opening.
///
/// The closure receives the lift's index and returns the word-zero value the
/// verifier reconstructs. It is the caller's contract that the value comes from a
/// verified scalar — the codec itself only moves bytes.
pub type Reconstruction<'a> = dyn Fn(usize) -> u32 + 'a;

/// Whether a lift's degree-0 coefficient is determined by a verified scalar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiftProvenance {
    /// The degree-0 coefficient is determined by an already-verified scalar:
    /// elided on the wire, reconstructed by the verifier.
    Determined,
    /// The degree-0 coefficient is free: serialized on the wire like the rest.
    Free,
}

/// Encodes `lifts` under `provenance`: one bitmap byte, then the words, the
/// determined ones skipped.
///
/// More than 255 lifts cannot carry a bitmap byte and are refused.
///
/// # Errors
/// Returns a static description when the lift count exceeds the bitmap.
pub fn encode_lifts(
    lifts: &[[u32; 4]],
    provenance: &[LiftProvenance],
) -> Result<Vec<u8>, &'static str> {
    if lifts.len() != provenance.len() {
        return Err("provenance table must name every lift");
    }
    if lifts.len() > 8 {
        return Err("more than eight lifts cannot carry one bitmap byte");
    }
    let mut bitmap = 0_u8;
    for (index, provenance) in provenance.iter().enumerate() {
        if matches!(provenance, LiftProvenance::Determined) {
            bitmap |= 1 << index;
        }
    }
    let mut out = vec![bitmap];
    for (index, lift) in lifts.iter().enumerate() {
        for (word, &value) in lift.iter().enumerate() {
            if word == DEGREE_ZERO_WORD && matches!(provenance[index], LiftProvenance::Determined) {
                continue;
            }
            out.extend(value.to_be_bytes());
        }
    }
    Ok(out)
}

/// Decodes one [`encode_lifts`] stream: the reconstruction closure supplies the
/// elided degree-0 coefficients.
///
/// # Errors
/// Returns a static description when the stream ends early, carries trailing
/// bytes, or a reconstruction is absent.
pub fn decode_lifts(
    bytes: &[u8],
    count: usize,
    reconstruct: &Reconstruction<'_>,
) -> Result<Vec<[u32; 4]>, &'static str> {
    if bytes.is_empty() {
        return Err("empty stream");
    }
    let bitmap = bytes[0];
    let mut index = 1_usize;
    let mut out = Vec::with_capacity(count);
    for lift in 0..count {
        let mut record = [0_u32; 4];
        for word in 0..4 {
            if word == DEGREE_ZERO_WORD && bitmap >> lift & 1 == 1 {
                record[DEGREE_ZERO_WORD] = reconstruct(lift);
                continue;
            }
            if index + 4 > bytes.len() {
                return Err("stream ended inside a lift");
            }
            record[word] = u32::from_be_bytes([
                bytes[index],
                bytes[index + 1],
                bytes[index + 2],
                bytes[index + 3],
            ]);
            index += 4;
        }
        out.push(record);
    }
    if index != bytes.len() {
        return Err("trailing payload after the declared lifts");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{decode_lifts, encode_lifts, LiftProvenance};

    // keep: (a) the elided wire saves four bytes per determined lift
    #[test]
    fn determined_lifts_elide_four_bytes_each() {
        let lifts = [
            [0x0102_0304_u32, 0xa1b2_c3d4, 0x1122_3344, 0x5566_7788],
            [0xdead_beef, 0xcafe_babe, 0x0bad_c0de, 0x1337_1337],
        ];
        let full = encode_lifts(&lifts, &[LiftProvenance::Free; 2]).expect("encode");
        let elided = encode_lifts(
            &lifts,
            &[LiftProvenance::Determined, LiftProvenance::Determined],
        )
        .expect("encode");
        assert_eq!(full.len(), 1 + 2 * 16);
        assert_eq!(elided.len(), 1 + 2 * 12);
        assert_eq!(full.len() - elided.len(), 2 * 4, "four bytes per lift");
    }

    // keep: (b) the verifier reconstructs the elided coefficients
    #[test]
    fn roundtrip_with_reconstruction() {
        let lifts = [
            [0x0bad_0bad_u32, 1, 2, 3],
            [0xf00d_f00d, 5, 6, 7],
            [0x1, 0x2, 0x3, 0x4],
        ];
        let provenance = [
            LiftProvenance::Determined,
            LiftProvenance::Free,
            LiftProvenance::Determined,
        ];
        let bytes = encode_lifts(&lifts, &provenance).expect("encode");
        let decoded = decode_lifts(&bytes, 3, &|index| {
            assert!(matches!(
                provenance.get(index),
                Some(LiftProvenance::Determined)
            ));
            lifts[index][0]
        })
        .expect("decode");
        assert_eq!(decoded, lifts);
    }

    // keep: (c) non-canonical streams are rejected
    #[test]
    fn decode_rejects_noncanonical_streams() {
        let lifts = [[7_u32, 1, 2, 3]];
        let bytes = encode_lifts(&lifts, &[LiftProvenance::Determined]).expect("encode");
        assert!(decode_lifts(&bytes, 2, &|_| 0).is_err(), "count too large");
        assert!(decode_lifts(&bytes, 0, &|_| 0).is_err(), "count too small");
        assert!(decode_lifts(&[], 1, &|_| 0).is_err(), "empty stream");
        // A trailing byte fails the stream.
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(decode_lifts(&trailing, 1, &|_| 0).is_err(), "trailing byte");
    }

    // keep: (d) the bitmap refuses more than eight lifts, as one byte carries
    #[test]
    fn more_than_eight_lifts_are_refused() {
        let lifts = [[0_u32; 4]; 9];
        assert!(
            encode_lifts(&lifts, &[LiftProvenance::Free; 9]).is_err(),
            "nine lifts exceed one bitmap byte"
        );
    }
}
