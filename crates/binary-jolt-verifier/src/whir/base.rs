//! The base case at the last private level (`specs/zk-whir.md`, "Affine base
//! case and closing"): what the prover binds and the restricted draw of
//! `(a_star, b_star)` between them, shared by the prover and the verifier.

use super::challenge::{append_elements, draw_element};
use super::code::Domain;
use super::error::WhirError;
use super::field::OpeningElement;
use super::fold::FoldChallenges;
use super::lanes::LaneDimensions;
use super::mask::ATTEMPTS;
use super::projection::Projection;
use crate::transcript::tag::absorb_new;
use jolt_field::{Field, One, Zero, F128};
use jolt_transcript::FieldTranscript;

/// What the prover sends at the base case: the last level's overflow, the
/// scalars `μ_star = ⟨m_star, w_f⟩` and `e_star = ⟨N_D(m_star), w_f⟩`, the
/// base site's nonce, then `m*` of `D` coefficients and `h_star`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseClose {
    pub overflow: Vec<OpeningElement>,
    pub scalars: [OpeningElement; 2],
    pub nonce: Option<u32>,
    pub masked: Vec<OpeningElement>,
    pub h: OpeningElement,
}

/// Binds the terminal overflow as raw fields, then
/// `New(base-scalars, [μ_star, e_star])`.
pub fn bind_scalars<T: FieldTranscript<F128>>(
    transcript: &mut T,
    overflow: &[OpeningElement],
    scalars: [OpeningElement; 2],
) -> Result<(), WhirError> {
    append_elements(transcript, overflow)?;
    absorb_new(transcript, "base-scalars", scalars);
    Ok(())
}

/// Binds `New(base-vector, m* ‖ h_star)`.
pub fn bind_vector<T: FieldTranscript<F128>>(
    transcript: &mut T,
    masked: &[OpeningElement],
    h: OpeningElement,
) {
    absorb_new(transcript, "base-vector", masked.iter().copied().chain([h]));
}

/// Draws `(a_star, b_star)` as complete candidates, at most [`ATTEMPTS`],
/// and accepts the first with `a_star ≠ 1`, `b_star ≠ 0` and `a_star/b_star`
/// outside `S_ceil(log2 D)` of the last level's `lanes`, its private domain of
/// `2^d` points and `{1/b_j : a_j = 1, b_j ≠ 0}` over its fold pairs `rounds`.
/// It refuses a domain past 32 bits or below the transform span before it
/// draws.
pub fn draw_pair<T: FieldTranscript<F128>>(
    transcript: &mut T,
    lanes: &LaneDimensions,
    d: usize,
    rounds: &[FoldChallenges],
) -> Result<[OpeningElement; 2], WhirError> {
    let span = lanes.transform_log();
    if d > 32 || span > d {
        return Err(WhirError::UnsupportedDomain {
            domain: Domain::Shifted,
        });
    }
    for _ in 0..ATTEMPTS {
        let pair = [draw_element(transcript)?, draw_element(transcript)?];
        if admissible(pair, (span, d), rounds) {
            return Ok(pair);
        }
    }
    Err(WhirError::Transcript)
}

fn admissible(
    [a, b]: [OpeningElement; 2],
    (span, d): (usize, usize),
    rounds: &[FoldChallenges],
) -> bool {
    let one = OpeningElement::one();
    let below = |value: OpeningElement, bits: usize| value.to_raw() >> bits == 0;
    let shift = OpeningElement::from_raw(Domain::Shifted.offset_bits().into());
    let Some(ratio) = b.inverse().map(|inverse| a * inverse) else {
        return false;
    };
    let pole = rounds.iter().any(|round| match *round {
        FoldChallenges::Affine { a, b } => a == one && b * ratio == one,
        FoldChallenges::Scalar { .. } => false,
    });
    a != one && !below(ratio, span) && !below(ratio + shift, d) && !pole
}

/// `N_D(v)` with the carry `C_tz(D)·v[D−1]`, by
/// [`Projection`].
pub fn project(
    values: &[OpeningElement],
) -> Result<(Vec<OpeningElement>, OpeningElement), WhirError> {
    let projection = Projection::<OpeningElement>::new(values.len())?;
    let at = |s: usize| values.get(s).copied().unwrap_or_else(OpeningElement::zero);
    let projected = (0..values.len()).map(|s| {
        projection.gather(s).map_or_else(OpeningElement::zero, |g| {
            g.scale * (at(g.previous) + at(g.partner))
        })
    });
    let carry = projection.carry() * at(values.len().wrapping_sub(1));
    Ok((projected.collect(), carry))
}

#[cfg(all(test, feature = "test-utils"))]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a panic is how a test fails"
)]
mod tests {
    use super::*;
    use crate::commitment::BitsGeometry;
    use crate::transcript::recorded_fixture;
    use crate::whir::params::{Queries, Schedule};
    use jolt_transcript::ScriptedTranscript;

    // keep: (e) the base draw consumes whole pairs, rejects `a = 1`, `b = 0`
    // and a ratio in the span, in the domain or at a pole, fails after four
    // pairs, and refuses a domain past 32 bits or below the span before its
    // first squeeze
    #[test]
    fn base_pairs_reject_their_exclusions_within_four_draws() {
        let level = [(3, 2, 6, Queries::Count(1), None)];
        let schedule = Schedule::from_levels(BitsGeometry { log_rows: 4 }, &level).unwrap();
        let schedule = schedule
            .with_johnson_level(0)
            .unwrap()
            .with_private_lanes(1)
            .unwrap();
        let lanes = schedule.private_lanes().unwrap().unwrap()[0];
        let e = |raw: u128| OpeningElement::from_raw(raw);
        let (one, zero, b, large) = (e(1), e(0), e(7 << 80), e(3 << 90));
        let shift = e(Domain::Shifted.offset_bits().into());
        let rounds = [FoldChallenges::Affine { a: one, b: e(5) }];
        let pole = e(5).inverse().unwrap() * b;
        let draw = |pairs: &[[OpeningElement; 2]], d: usize| {
            let script = pairs.iter().flatten().copied().chain([e(11)]).collect();
            let mut tape = ScriptedTranscript::with_script(recorded_fixture(b"base"), script);
            let drawn = draw_pair(&mut tape, &lanes, d, &rounds);
            (drawn, tape.draws().len(), draw_element(&mut tape).unwrap())
        };
        let rejected = [
            [one, large.inverse().unwrap()],
            [large, zero],
            [e(63) * b, b],
        ];
        let accepted = [large * b, b];
        let pairs = [&rejected[..], &[accepted]].concat();
        assert_eq!(draw(&pairs, 6), (Ok(accepted), 8, e(11)));
        let rejected = [
            rejected[0],
            [(shift + e(40)) * b, b],
            [pole, b],
            rejected[2],
        ];
        assert_eq!(draw(&rejected, 6), (Err(WhirError::Transcript), 8, e(11)));
        let refused = (
            Err(WhirError::UnsupportedDomain {
                domain: Domain::Shifted,
            }),
            0,
            e(63) * b,
        );
        for d in [5, 33] {
            assert_eq!(draw(&rejected[3..], d), refused);
        }
    }
}
