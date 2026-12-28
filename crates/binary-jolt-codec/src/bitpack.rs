//! Minimal-width two's-complement bit-packing of uniform-width signed vectors
//! (the Kestrel-Fanned and KestrelF2 wire lane, Table 17 row one).
//!
//! One width byte `b ∈ {1,…,64}` followed by `⌈n·b/8⌉` payload bytes: every value
//! is truncated two's-complement to `b` bits, MSB first. The width is the minimal
//! one that holds every value of the vector — the zero-overhead tight packing for
//! uniform-width vectors, the lane that does not pay a per-value adaptivity.
//!
//! Deserialization is canonical: the width byte is in range, every decoded value
//! sign-extends back to exactly the serialized one (so no value was serialized
//! into a width too narrow for it), unused high bits of the final byte are zero,
//! and trailing bytes past the expected payload fail.

/// The largest serializable width in bits.
pub const MAX_WIDTH: u8 = 64;

/// The minimal two's-complement width that holds `value`: between one and
/// [`MAX_WIDTH`] bits.
///
/// # Errors
/// Returns an error for `i64::MIN`, which no unsigned-magnitude truncation can
/// hold; the callers' short integer vectors never reach it.
pub fn signed_width(value: i64) -> Result<u8, &'static str> {
    if value == i64::MIN {
        return Err("i64::MIN cannot be truncated to two's-complement width");
    }
    if value < 0 {
        // The negative edge: -m fits in w bits iff m <= 2^(w-1), so the minimal
        // width is the bit length of m-1, plus one.
        let magnitude = u64::try_from(-(value as i128)).map_err(|_| "magnitude overflow")?;
        let width = if magnitude <= 1 {
            1
        } else {
            65 - (magnitude - 1).leading_zeros()
        };
        Ok(u8::try_from(width).map_err(|_| "width overflow")?)
    } else {
        // The positive edge: m fits in w bits iff m <= 2^(w-1) - 1.
        let magnitude = u64::try_from(value).map_err(|_| "magnitude overflow")?;
        let width = if magnitude == 0 {
            1
        } else {
            65 - magnitude.leading_zeros()
        };
        Ok(u8::try_from(width).map_err(|_| "width overflow")?)
    }
}

/// The minimal width holding every value of `values`.
///
/// # Errors
/// Returns the first error of [`signed_width`].
pub fn vector_width(values: &[i64]) -> Result<u8, &'static str> {
    let mut width: u8 = 1;
    for &value in values {
        let value_width = signed_width(value)?;
        if value_width > width {
            width = value_width;
        }
    }
    Ok(width)
}

/// Encodes `values` as `[width byte][⌈n·b/8⌉ payload bytes]`, MSB first.
///
/// # Errors
/// Returns the error of [`vector_width`] when a value does not fit.
pub fn encode_signed(values: &[i64]) -> Result<Vec<u8>, &'static str> {
    let width = vector_width(values)?;
    let mut out = vec![width];
    let mut acc = 0_u128;
    let mut live = 0_u32;
    for &value in values {
        let truncated = ((value as u128) << (128 - width)) >> (128 - width);
        acc = acc << width | truncated;
        live += u32::from(width);
        while live >= 8 {
            live -= 8;
            out.push((acc >> live) as u8);
            acc &= (1_u128 << live) - 1;
        }
    }
    if live > 0 {
        // The final partial byte: low bits used, high bits zero.
        out.push(((acc << (8 - live)) & 0xff) as u8);
    }
    Ok(out)
}

/// Decodes one [`encode_signed`] stream of `count` values, rejecting every
/// non-canonical form.
///
/// # Errors
/// Returns a static description when the width byte is out of range, a decoded
/// value does not sign-extend back to the serialized one, unused high bits of the
/// final byte are set, or payload bytes remain after the declared count.
pub fn decode_signed(bytes: &[u8], count: usize) -> Result<Vec<i64>, &'static str> {
    if bytes.is_empty() {
        return Err("empty stream");
    }
    let width = bytes[0];
    if width == 0 || width > MAX_WIDTH {
        return Err("width byte out of range");
    }
    let payload = &bytes[1..];
    let expected = count
        .checked_mul(usize::from(width))
        .and_then(|bits| bits.div_ceil(8).checked_add(0))
        .ok_or("payload length overflow")?;
    if payload.len() != expected {
        return Err("payload length does not match the declared count");
    }
    let mut out = Vec::with_capacity(count);
    let mut index = 0_usize;
    let mut acc = 0_u128;
    let mut live = 0_u32;
    for _ in 0..count {
        while live < u32::from(width) {
            if index == payload.len() {
                return Err("stream ended inside a value");
            }
            acc = acc << 8 | u128::from(payload[index]);
            index += 1;
            live += 8;
        }
        live -= u32::from(width);
        let truncated = (acc >> live) & ((1_u128 << width) - 1);
        acc &= (1_u128 << live) - 1;
        let sign_extended = ((truncated << (128 - u32::from(width))) as i128) >> (128 - u32::from(width));
        let value = i64::try_from(sign_extended).map_err(|_| "value does not fit i64")?;
        out.push(value);
        // Canonicality: the decoded value must fit the declared width, so no
        // value was serialized into a width too narrow for it.
        if !signed_width(value).is_ok_and(|value_width| value_width <= width) {
            return Err("value was serialized into a width too narrow for it");
        }
    }
    if live != 0 {
        // Unused high bits of the final byte must be zero.
        let remaining = acc & ((1_u128 << live) - 1);
        if remaining != 0 {
            return Err("unused high bits of the final byte are set");
        }
    }
    if index != payload.len() {
        return Err("trailing payload after the declared count");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{decode_signed, encode_signed, signed_width, vector_width};

    fn roundtrip(values: &[i64]) {
        let bytes = encode_signed(values).unwrap_or_else(|error| panic!("encode: {error}"));
        let decoded = decode_signed(&bytes, values.len())
            .unwrap_or_else(|error| panic!("decode: {error}"));
        assert_eq!(decoded, values, "roundtrip of {values:?}");
    }

    // keep: (a) the minimal widths of the boundary values
    #[test]
    fn signed_widths_of_boundaries() {
        assert_eq!(signed_width(0).expect("zero"), 1);
        assert_eq!(signed_width(1).expect("one"), 2);
        assert_eq!(signed_width(-1).expect("minus one"), 1);
        assert_eq!(signed_width(-2).expect("minus two"), 2);
        assert_eq!(signed_width(127).expect("127"), 8);
        assert_eq!(signed_width(-128).expect("-128"), 8);
        assert_eq!(signed_width(128).expect("128"), 9);
        assert_eq!(signed_width(i64::MAX).expect("max"), 64);
        assert!(signed_width(i64::MIN).is_err());
    }

    // keep: (b) roundtrips on uniform and mixed-width shapes
    #[test]
    fn bitpack_roundtrips() {
        roundtrip(&[]);
        roundtrip(&[0]);
        roundtrip(&[-1, -1, -1, -1]);
        roundtrip(&[i64::MAX, i64::MAX, i64::MAX]);
        roundtrip(&[12345, -12345, 0, 1, -1, 127, -128, 32767, -32768]);
        // The uniform-width lane's shape: signed 16-bit lanes.
        roundtrip(&[-29999_i64, 1234, -7, 0, 32767, -32768, 9999]);
    }

    // keep: (c) the uniform-width lane packs tight
    #[test]
    fn uniform_width_packs_tight() {
        let values = [-29999_i64, 1234, -7, 0, 32767, -32768, 9999];
        let bytes = encode_signed(&values).expect("encode");
        assert_eq!(bytes[0], 16, "sixteen-bit width");
        assert_eq!(bytes.len(), 1 + values.len() * 2, "tight two-byte lanes");
    }

    // keep: (d) the empty vector has width one and no payload
    #[test]
    fn empty_vector_wire_form() {
        let bytes = encode_signed(&[]).expect("encode");
        assert_eq!(bytes, vec![1]);
        assert_eq!(
            decode_signed(&bytes, 0).expect("decode"),
            Vec::<i64>::new()
        );
    }

    // keep: (e) the decoder rejects non-canonical forms
    #[test]
    fn decode_rejects_noncanonical_streams() {
        let bytes = encode_signed(&[7, -7]).expect("encode");
        assert!(decode_signed(&bytes, 3).is_err(), "count too large");
        assert!(decode_signed(&bytes, 1).is_err(), "count too small");
        let mut zero_width = bytes.clone();
        zero_width[0] = 0;
        assert!(decode_signed(&zero_width, 2).is_err(), "zero width");
        let mut wide = bytes.clone();
        wide[0] = 65;
        assert!(decode_signed(&wide, 2).is_err(), "width over the cap");
        // A value serialized into too narrow a width aliases on decode.
        let aliased = vec![2, 0xff, 0xff, 0xff];
        assert!(
            decode_signed(&aliased, 2).is_err(),
            "a two-bit width cannot hold 0xff"
        );
        // Unused high bits of the final byte must be zero.
        let padded = vec![1, 0b0101_0101];
        assert!(decode_signed(&padded, 1).is_err(), "padding bits set");
    }
}
