use binary_jolt_transcript::event::domain;
use jolt_transcript::{Encoding, Transcript};

use super::{absorb, PaddedBytes, PayloadBuffer};

/// `Tag(x) = P(D(x))`: the label `D(x)` framed by the transcript's
/// padded-bytes encoding, which keeps the one padding rule.
pub fn tag(suffix: &str) -> Vec<u8> {
    framed(suffix, |label| label.encode().as_ref().to_vec())
}

impl PayloadBuffer {
    /// Writes `Tag(x)`.
    pub fn push_tag(&mut self, suffix: &str) {
        framed(suffix, |label| self.push(label));
    }
}

/// Absorbs `Tag(x)`.
pub fn absorb_tag<T: Transcript>(transcript: &mut T, suffix: &str) {
    framed(suffix, |label| absorb(transcript, label));
}

/// Absorbs `New(stage-send, V)`: each lane a raw `F`, or a canonical residue
/// as a little-endian `u128`. An empty vector absorbs nothing.
pub fn absorb_send<T: Transcript, V: Encoding + Copy>(transcript: &mut T, values: &[V]) {
    if !values.is_empty() {
        absorb_new(transcript, "stage-send", values.iter().copied());
    }
}

/// Absorbs `New(x, V)` (`specs/zk-formats.md`, "Stage frames"): `W(1)` and
/// `Tag(x)`, then `W(2)` and each 16-byte value.
pub fn absorb_new<T: Transcript, V: Encoding>(
    transcript: &mut T,
    suffix: &str,
    values: impl IntoIterator<Item = V>,
) {
    transcript.append(&1u64);
    absorb_tag(transcript, suffix);
    for value in values {
        transcript.append(&2u64);
        transcript.append(&value);
    }
}

#[expect(
    clippy::expect_used,
    reason = "a label's own length is its maximum, and a label of a few bytes cannot overflow the padded length"
)]
fn framed<R>(suffix: &str, apply: impl FnOnce(&PaddedBytes<'_>) -> R) -> R {
    let label = domain(suffix);
    apply(&PaddedBytes::new(&label, label.len() as u64).expect("a label fits its own length"))
}

#[cfg(test)]
mod tests {
    use super::tag;

    // keep: (d) every ZK label and stream preimage starts from this framing.
    #[test]
    fn tag_frames_the_label_with_its_length_and_fill() {
        let mut expected = 22u64.to_le_bytes().to_vec();
        expected.extend_from_slice(b"binary-jolt/zk/seed/v1\0\0");
        assert_eq!(tag("seed"), expected);
    }
}
