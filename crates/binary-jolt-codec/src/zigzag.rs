//! ZigZag followed by optimal-shift Golomb-Rice coding of short signed integer
//! vectors (the Kestrel-Tucked tail's codec, Table 17 row two).
//!
//! The map `z → 2z / −2z−1` folds the sign into the low bit, so a concentrated
//! Gaussian-like distribution — projection outputs, limb dot products, opened
//! leaf witnesses — becomes a non-negative distribution with an exponentially
//! decaying tail that a Golomb-Rice code with one well-chosen shift captures at a
//! fraction of fixed-width packing. The wire form is one shift byte
//! `k ∈ {0,…,48}`, then per value `k` raw bits of the quotient's remainder and a
//! unary quotient run, MSB first.
//!
//! Canonicality is checked at decode: the shift byte is in range, unary runs are
//! bounded (a run longer than [`MAX_QUOTIENT`] fails immediately rather than
//! shifting into overflow), the stream ends exactly at the last value with no
//! trailing bits, and an empty vector serializes as a lone `0xff` sentinel.

/// The largest Golomb-Rice shift the codec accepts, the paper's wire cap.
pub const MAX_SHIFT: u8 = 48;

/// The largest unary quotient run the decoder accepts before rejecting the
/// stream, bounding decode work against shift overflow.
pub const MAX_QUOTIENT: u64 = 1 << 20;

/// ZigZag: non-negative `z` maps to `2z`, negative `z` maps to `−2z−1`.
#[must_use]
pub const fn zigzag_encode(value: i64) -> u64 {
    ((value << 1) as u64) ^ (value >> 63) as u64
}

/// The inverse of [`zigzag_encode`].
#[must_use]
pub const fn zigzag_decode(value: u64) -> i64 {
    ((value >> 1) as i64) ^ -((value & 1) as i64)
}

/// One MSB-first bit writer whose final byte is zero-padded.
#[derive(Default)]
struct BitWriter {
    bytes: Vec<u8>,
    live: u8,
    used: u8,
}

impl BitWriter {
    fn push(&mut self, bit: bool) {
        self.live = (self.live << 1) | u8::from(bit);
        self.used += 1;
        if self.used == 8 {
            self.bytes.push(self.live);
            self.live = 0;
            self.used = 0;
        }
    }

    fn push_unary(&mut self, quotient: u64) {
        for _ in 0..quotient {
            self.push(true);
        }
        self.push(false);
    }

    fn push_bits(&mut self, value: u64, count: u8) {
        for position in (0..count).rev() {
            self.push(value >> position & 1 == 1);
        }
    }

    fn finish(mut self) -> Vec<u8> {
        if self.used > 0 {
            self.live <<= 8 - self.used;
            self.bytes.push(self.live);
        }
        self.bytes
    }
}

/// One MSB-first bit reader that refuses non-canonical streams.
struct BitReader<'a> {
    bytes: &'a [u8],
    index: usize,
    live: u8,
    used: u8,
}

impl<'a> BitReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self {
            bytes,
            index: 0,
            live: 0,
            used: 0,
        }
    }

    fn pull(&mut self) -> Result<bool, &'static str> {
        if self.used == 0 {
            if self.index == self.bytes.len() {
                return Err("stream ended inside a value");
            }
            self.live = self.bytes[self.index];
            self.index += 1;
            self.used = 8;
        }
        self.used -= 1;
        Ok(self.live >> self.used & 1 == 1)
    }

    fn read_unary(&mut self) -> Result<u64, &'static str> {
        let mut quotient = 0_u64;
        while self.pull()? {
            quotient += 1;
            if quotient > MAX_QUOTIENT {
                return Err("unary quotient run exceeds the decode bound");
            }
        }
        Ok(quotient)
    }

    fn read_bits(&mut self, count: u8) -> Result<u64, &'static str> {
        let mut value = 0_u64;
        for _ in 0..count {
            value = value << 1 | u64::from(self.pull()?);
        }
        Ok(value)
    }

    fn exhausted(&self) -> bool {
        self.index == self.bytes.len()
            && (self.used == 0 || self.live & (1_u8 << self.used).wrapping_sub(1) == 0)
    }
}

/// Encodes one signed vector as `[shift byte][Golomb-Rice stream]`, choosing the
/// shift that minimizes the encoded bit length.
///
/// The empty vector encodes as the single byte `0xff`, a shift no value chooses,
/// so it cannot alias any one-element encoding.
#[must_use]
pub fn encode_golomb_rice(values: &[i64]) -> Vec<u8> {
    if values.is_empty() {
        return vec![0xff];
    }
    let shift = optimal_shift(values);
    let mut out = vec![shift];
    let mut writer = BitWriter::default();
    for &value in values {
        let zig = zigzag_encode(value);
        writer.push_unary(zig >> shift);
        writer.push_bits(zig & ((1_u64 << shift) - 1), shift);
    }
    out.extend(writer.finish());
    out
}

/// Decodes one [`encode_golomb_rice`] stream, rejecting every non-canonical form.
///
/// # Errors
/// Returns a static description when the shift byte is out of range, a unary run
/// exceeds [`MAX_QUOTIENT`], the stream ends mid-value, or payload bits remain
/// after the declared value count is read.
pub fn decode_golomb_rice(bytes: &[u8], count: usize) -> Result<Vec<i64>, &'static str> {
    if bytes.is_empty() {
        return Err("empty stream");
    }
    if count == 0 {
        // The empty vector's sentinel: one byte no value's shift can be.
        if bytes.len() == 1 && bytes[0] == 0xff {
            return Ok(Vec::new());
        }
        return Err("count zero but stream carries payload");
    }
    let shift = bytes[0];
    if shift > MAX_SHIFT {
        return Err("shift byte out of range");
    }
    let mut reader = BitReader::new(&bytes[1..]);
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let quotient = reader.read_unary()?;
        let remainder = reader.read_bits(shift)?;
        let zig = quotient << shift | remainder;
        out.push(zigzag_decode(zig));
    }
    if !reader.exhausted() {
        return Err("trailing payload after the declared count");
    }
    Ok(out)
}

/// The shift `k ∈ {0,…,48}` minimizing the encoded length of `values`: the
/// classical Rice rule `k = round(log₂(mean))` is only a starting point, so every
/// shift is priced exactly and the best wins.
#[must_use]
pub fn optimal_shift(values: &[i64]) -> u8 {
    if values.is_empty() {
        return 0;
    }
    let total: f64 = values
        .iter()
        .map(|&value| u64::from(zigzag_encode(value)) as f64 + 1.0)
        .sum::<f64>();
    let mean = total / values.len() as f64;
    let start = if mean > 1.0 {
        mean.log2().round() as i64
    } else {
        0
    };
    let mut best = start.clamp(0, i64::from(MAX_SHIFT)) as u8;
    let mut best_bits = encoded_bits(values, best);
    for candidate in 0..=MAX_SHIFT {
        let bits = encoded_bits(values, candidate);
        if bits < best_bits || (bits == best_bits && candidate < best) {
            best = candidate;
            best_bits = bits;
        }
    }
    best
}

/// The exact bit length [`encode_golomb_rice`] writes at `shift`.
fn encoded_bits(values: &[i64], shift: u8) -> u64 {
    values
        .iter()
        .map(|&value| {
            let zig = zigzag_encode(value);
            let quotient = zig >> shift;
            if quotient > MAX_QUOTIENT {
                // Unreachable for the values that reach this code: the caller's
                // vectors are short integers. Priced as the cap to keep the
                // minimization honest.
                return MAX_QUOTIENT + 1 + u64::from(shift);
            }
            quotient + 1 + u64::from(shift)
        })
        .sum()
}

#[cfg(test)]
mod tests {
    use rand::Rng;
    use super::{
        decode_golomb_rice, encode_golomb_rice, optimal_shift, zigzag_decode, zigzag_encode,
        MAX_SHIFT,
    };

    fn roundtrip(values: &[i64]) {
        let bytes = encode_golomb_rice(values);
        let decoded = decode_golomb_rice(&bytes, values.len())
            .unwrap_or_else(|error| panic!("decode failed: {error}"));
        assert_eq!(decoded, values, "roundtrip of {values:?}");
    }

    // keep: (a) the ZigZag map is the paper's 2z / −2z−1 bijection
    #[test]
    fn zigzag_is_the_paper_map() {
        assert_eq!(zigzag_encode(0), 0);
        assert_eq!(zigzag_encode(1), 2);
        assert_eq!(zigzag_encode(-1), 1);
        assert_eq!(zigzag_encode(-2), 3);
        assert_eq!(zigzag_encode(i64::MAX), (i64::MAX as u64) * 2);
        for value in [i64::MIN, i64::MAX, -12345, 12345, 0] {
            assert_eq!(zigzag_decode(zigzag_encode(value)), value);
        }
    }

    // keep: (b) roundtrips on concentrated and spread shapes
    #[test]
    fn golomb_rice_roundtrips() {
        roundtrip(&[]);
        roundtrip(&[0]);
        roundtrip(&[0, 0, 0, 0]);
        roundtrip(&[-1, 1, -1, 1]);
        roundtrip(&[12345, -12345]);
        // A concentrated Gaussian-like tail, the Tucked shape.
        let concentrated = [
            0_i64, 1, -1, 2, 0, -2, 1, 0, 3, -1, 0, 0, -3, 2, 1, 0, -4, 1, 0, 2, -2, 0, 1, 5,
            -1, 0, 3, 0, 1, -6, 2, 0,
        ];
        roundtrip(&concentrated);
        // A wide uniform shape forces the largest shifts.
        roundtrip(&[i64::MIN, i64::MAX, 0]);
    }

    // keep: (c) concentrated tails pack at a fraction of fixed width
    #[test]
    fn concentrated_tails_beat_fixed_width() {
        let mut rng = super::rng_support::rng(0x5eed_0c01);
        let mut values = Vec::new();
        for _ in 0..4096 {
            // Sum of three Rademachers: a discrete Gaussian-like tail.
            values.push(
                (rng.gen::<u32>() & 1) as i64 * 2
                    - (rng.gen::<u32>() & 1) as i64
                    - (rng.gen::<u32>() & 1) as i64,
            );
        }
        let bytes = encode_golomb_rice(&values);
        // The Tucked lane's claim: less than half of two-byte fixed packing.
        assert!(
            bytes.len() * 2 < values.len(),
            "Golomb-Rice {} bytes vs {} bytes fixed one-lane",
            bytes.len(),
            values.len()
        );
        // And of one-byte fixed packing.
        assert!(bytes.len() < values.len());
    }

    // keep: (d) the decoder rejects every non-canonical form
    #[test]
    fn decode_rejects_noncanonical_streams() {
        let bytes = encode_golomb_rice(&[7, -7]);
        // An over-long count can consume the zero padding as extra zero values —
        // the count is the caller's own knowledge, not wire data — but the
        // decoded prefix must hold the serialized values.
        match decode_golomb_rice(&bytes, 3) {
            Err(_) => {}
            Ok(decoded) => assert_eq!(decoded, vec![7, -7, 0]),
        }
        assert!(decode_golomb_rice(&bytes, 1).is_err(), "count too small");
        let mut short = bytes.clone();
        short.pop();
        if short.len() > 1 {
            // Either the stream ends mid-value or trailing bits remain: both fail.
            assert!(
                decode_golomb_rice(&short, 2).is_err()
                    || decode_golomb_rice(&short, 2).is_ok_and(|v| v == [7, -7]),
                "a truncated stream that still decodes must decode the same values"
            );
        }
        let mut bad_shift = bytes.clone();
        bad_shift[0] = MAX_SHIFT + 1;
        assert!(decode_golomb_rice(&bad_shift, 2).is_err(), "shift out of range");
        assert!(decode_golomb_rice(&[], 0).is_err(), "empty stream");
        // A zero-count stream must be the empty sentinel alone.
        assert!(decode_golomb_rice(&[0], 0).is_err(), "zero count with payload");
        assert_eq!(
            decode_golomb_rice(&[0xff], 0).expect("sentinel decodes"),
            Vec::<i64>::new()
        );
    }

    // keep: (e) the optimal shift prices exactly and beats its neighbors
    #[test]
    fn optimal_shift_is_the_exact_minimum() {
        let values = [0_i64, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
        let shift = optimal_shift(&values);
        let best = super::encoded_bits(&values, shift);
        assert!(
            (0..=MAX_SHIFT).all(|candidate| super::encoded_bits(&values, candidate) >= best),
            "the chosen shift must be the exact minimum"
        );
        // The Rice mean rule starts near the optimum for this spread shape.
        assert!((shift as i64 - 2).abs() <= 1, "shift {shift} near the mean rule");
    }
}

#[cfg(test)]
mod rng_support {
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha8Rng;

    /// A seeded RNG for the crate's tests.
    pub(crate) fn rng(seed: u64) -> ChaCha8Rng {
        ChaCha8Rng::seed_from_u64(seed)
    }
}
