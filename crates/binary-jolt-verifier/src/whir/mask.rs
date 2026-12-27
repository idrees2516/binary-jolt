//! The mask claim of a private level's entry (`specs/zk-whir.md`, "Affine
//! opening at a private level"): the mask weight `ω`, the claim
//! `μ = ⟨Z, ω⟩` and the entry draws after it, shared by the prover and the
//! verifier.

use super::challenge::draw_element;
use super::error::{WhirError, WhirPart};
use super::field::OpeningElement;
use super::sample::sample_coordinates;
use crate::transcript::tag::absorb_new;
use jolt_field::{One, Zero, F128};
use jolt_transcript::FieldTranscript;

/// Attempts at a restricted draw (a nonzero `ε` or a base pair) before it
/// fails, as for the pad matrix
/// ([`PaddedSamples::draw`](super::sample::PaddedSamples::draw)).
pub(super) const ATTEMPTS: usize = 4;

/// The mask weight `ω` of a private level with `p = 2^a` mask rows at `M`.
/// In each lane `u` it is `1` at row `M + p/2 − 1`,
/// `1 + par(u) + [last]·W_(a−1)(β_a)` at row `M + p − 1`, where `par(u)`
/// is the parity of the lane bits, and zero elsewhere.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskWeight {
    k: usize,
    first: usize,
    second: usize,
    /// `1 + [last]·W_(a−1)(β_a)`, the weight at the second row of an
    /// even-parity lane.
    base: OpeningElement,
}

impl MaskWeight {
    /// The weight of `2^k` lanes whose `p` mask rows start at `M`, or `None`
    /// unless `p` is a power of two of at least 2, at most `2^33` at the last
    /// level, and the flat extent `(M + p)·2^k` fits in `usize`.
    pub fn new(k: usize, m: usize, p: usize, last: bool) -> Option<Self> {
        let l = u32::try_from(k).ok().and_then(|k| 1usize.checked_shl(k))?;
        if p < 2 || !p.is_power_of_two() || m.checked_add(p)?.checked_mul(l).is_none() {
            return None;
        }
        let a = p.trailing_zeros() as usize;
        let mut base = OpeningElement::one();
        if last {
            let mut w = [OpeningElement::zero(); 33];
            let w = w.get_mut(..a)?;
            sample_coordinates(OpeningElement::from_raw(1 << a), w);
            base += *w.last()?;
        }
        Some(Self {
            k,
            first: m.checked_add(p / 2 - 1)?,
            second: m.checked_add(p - 1)?,
            base,
        })
    }

    /// The entries `(t, ω[t])` of the two mask rows in flat order
    /// `t = l·s + u`: lane `u` of row `M + p/2 − 1`, then of row `M + p − 1`.
    /// Every other entry is zero, and so is the second row of an odd-parity
    /// lane at an earlier level.
    pub fn entries(&self) -> impl Iterator<Item = (usize, OpeningElement)> + '_ {
        let l = 1usize << self.k;
        let parity = |u: usize| OpeningElement::from_raw(u128::from(u.count_ones() & 1));
        let first = (0..l).map(move |u| (self.first * l + u, OpeningElement::one()));
        let second = (0..l).map(move |u| (self.second * l + u, self.base + parity(u)));
        first.chain(second)
    }

    /// `μ = ⟨Z, ω⟩` of a level's coefficients in flat order.
    pub fn claim(&self, values: &[OpeningElement]) -> Result<OpeningElement, WhirError> {
        self.entries()
            .try_fold(OpeningElement::zero(), |claim, (t, omega)| {
                let value = values.get(t).ok_or(WhirError::Shape {
                    part: WhirPart::LaneValues,
                    expected: (self.second + 1) << self.k,
                    actual: values.len(),
                })?;
                Ok(claim + omega * *value)
            })
    }
}

/// Checks that level `i` carries a mask claim exactly when the lanes are
/// private (`masked`).
pub(super) fn level_claim(
    masked: bool,
    i: usize,
    claim: Option<OpeningElement>,
) -> Result<Option<OpeningElement>, WhirError> {
    let expected = usize::from(masked);
    if expected != usize::from(claim.is_some()) {
        return Err(WhirError::CountMismatch {
            level: i,
            part: WhirPart::LaneValues,
            expected,
            actual: 1 - expected,
        });
    }
    Ok(claim)
}

/// Binds `μ` as `New(level-mask, [μ])`.
pub fn absorb_claim<T: FieldTranscript<F128>>(transcript: &mut T, claim: OpeningElement) {
    absorb_new(transcript, "level-mask", [claim]);
}

/// Draws the entry's `ε` outside zero within [`ATTEMPTS`] windows, after
/// the site's other draws, consuming each rejected window without another
/// grind.
pub fn draw_nonzero<T: FieldTranscript<F128>>(
    transcript: &mut T,
) -> Result<OpeningElement, WhirError> {
    for _ in 0..ATTEMPTS {
        let epsilon = draw_element(transcript)?;
        if epsilon != OpeningElement::zero() {
            return Ok(epsilon);
        }
    }
    Err(WhirError::Transcript)
}

#[cfg(test)]
mod tests {
    use super::{absorb_claim, draw_nonzero};
    use crate::transcript::recorded_fixture;
    use crate::whir::error::WhirError;
    use jolt_field::{Zero, F128};
    use jolt_transcript::ScriptedTranscript;

    // keep: (d) the mask claim's frame is `W(1)`, the padded ZK label,
    // `W(2)`, then the claim
    #[test]
    fn mask_claim_absorbs_its_labelled_frame() {
        let mut tape = recorded_fixture(b"mask");
        absorb_claim(&mut tape, F128::from_raw(7));
        let label = b"binary-jolt/zk/level-mask/v1";
        let frames = [
            1u64.to_le_bytes().to_vec(),
            [&(label.len() as u64).to_le_bytes()[..], label, &[0; 4]].concat(),
            2u64.to_le_bytes().to_vec(),
            7u128.to_le_bytes().to_vec(),
        ];
        assert_eq!(tape.absorbed(), frames);
    }

    // keep: (e) `ε` skips zero windows within four attempts and the draw fails
    // after four zeros
    #[test]
    fn mask_challenge_rejects_zero_within_four_attempts() {
        let (zero, one) = (F128::zero(), F128::from_raw(1));
        let draw = |script: Vec<F128>| {
            draw_nonzero(&mut ScriptedTranscript::with_script(
                recorded_fixture(b"mask"),
                script,
            ))
        };
        assert_eq!(draw(vec![zero, zero, zero, one]), Ok(one));
        assert_eq!(draw(vec![zero; 4]), Err(WhirError::Transcript));
    }
}
