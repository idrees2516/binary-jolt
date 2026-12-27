//! The prover of a zero-knowledge advised genesis's advice host, after the
//! endpoint lookup.

use crate::bitz::front::shape;
use crate::error::BinaryJoltProverError;
use binary_jolt_kernels::round::{bind_pair, multiply_linear, quadratic};
use binary_jolt_transcript::event::{Encoding, Message, Numbered, Sends};
use binary_jolt_transcript::schedule::Output as Wire;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::points::equality_table;
use binary_jolt_verifier::stages::memory::prefix::{draw, loss, DEGREE, LANES, STAGE};
use binary_jolt_verifier::transcript::{absorb_send, PreparedTranscript};
use jolt_field::{One, Zero, F128};
use jolt_prover::ProverError;
use jolt_sumcheck::grind_round;

/// Grinds the initial group, then sends `log₂ A` rounds of `eq(τ,·)` times the
/// raw-byte equations, low variable first, then `z(r)`, `z⁺(r)` and the packed
/// byte. `advice` holds `z` and the packed byte of each of the `A` bytes.
pub(super) fn prove(
    advice: Option<Vec<[F128; 2]>>,
    (transcript, wire): (&mut impl PreparedTranscript, &mut Wire),
    sends: &mut impl Sends<F128>,
) -> Result<(), BinaryJoltProverError> {
    let Some(advice) = advice else {
        return Ok(());
    };
    let variables = advice.len().trailing_zeros() as usize;
    grind(loss(variables), 0, (transcript, wire))?;
    let (tau, [c0, c1, c2, c3]) = draw(transcript, variables)?;
    let next = |i: usize| advice.get(i + 1).map_or(F128::zero(), |[z, _]| *z);
    let mut rows: Vec<[F128; 5]> = (equality_table(&tau)?.into_iter().zip(&advice).enumerate())
        .map(|(i, (e, &[z, byte]))| [e, z, next(i), F128::from_raw(u128::from(i == 0)), byte])
        .collect();
    let mut events = Numbered::new(STAGE);
    for round in 0..tau.len() {
        let mut sums = [F128::zero(); DEGREE + 1];
        for [low, high] in rows.as_chunks::<2>().0 {
            let [e, z, next, first, byte] = std::array::from_fn(|k| [low[k], low[k] + high[k]]);
            let bracket =
                std::array::from_fn(|k| c0 * z[k] + c1 * next[k] + c2 * first[k] + c3 * byte[k]);
            let [a, b, c] = quadratic(e, [z[0] + F128::one(), z[1]]);
            let mut product = [a, b, c, F128::zero()];
            multiply_linear(&mut product, bracket);
            for (sum, term) in sums.iter_mut().zip(product) {
                *sum += term;
            }
        }
        let [constant, _, square, cube] = sums;
        let coefficients = [constant, square, cube];
        let event = events.next(Message::Round, Encoding::Vector, DEGREE);
        let sent = sends.send(&event, &coefficients);
        wire.fields(STAGE, &sent);
        absorb_send(transcript, &sent);
        grind(DEGREE, round, (transcript, wire))?;
        let r = (transcript.challenge()).map_err(BinaryJoltVerifierError::from)?;
        rows = (rows.as_chunks::<2>().0.iter())
            .map(|[low, high]| std::array::from_fn(|k| bind_pair(low[k], high[k], r)))
            .collect();
    }
    let [[_, z, next, _, byte]] = rows[..] else {
        return Err(shape());
    };
    let exit = [z, next, byte];
    let event = events.next(Message::Output, Encoding::Vector, LANES);
    let sent = sends.send(&event, &exit);
    wire.fields(STAGE, &sent);
    absorb_send(transcript, &sent);
    Ok(())
}

/// Grinds a site of `loss` and writes its nonce when the difficulty is positive.
fn grind(
    loss: usize,
    round: usize,
    (transcript, wire): (&mut impl PreparedTranscript, &mut Wire),
) -> Result<(), BinaryJoltProverError> {
    let mut nonce = Vec::new();
    grind_round::<F128, _>(loss, round, &mut nonce, transcript).map_err(ProverError::from)?;
    for word in nonce {
        wire.append(STAGE, "nonce", &word.to_le_bytes());
    }
    Ok(())
}

#[cfg(all(test, feature = "test-utils"))]
#[expect(clippy::unwrap_used, reason = "a panic is how a test fails")]
mod tests {
    use super::*;
    use binary_jolt_transcript::event::ClearSends;
    use binary_jolt_verifier::advice::AdviceRegion;
    use binary_jolt_verifier::proof::stream::{ProofChannel, Stream};
    use binary_jolt_verifier::stages::memory::prefix::verify_stream;
    use binary_jolt_verifier::transcript::recorded_fixture;
    use jolt_transcript::ClearDomain;
    use jolt_verifier::VerifierError;

    // keep: (e) the verifier accepts a five-byte prefix with a zero suffix, after a 4-bit
    // grind before any other event of the host, and rejects a witness that breaks each
    // raw-byte equation alone: a non-Boolean `z`, a gap in the prefix, an empty prefix and
    // a nonzero byte past the prefix
    #[test]
    fn the_advice_host_accepts_a_zero_suffix_and_rejects_each_broken_equation() {
        let region = AdviceRegion::opening_domain().next().unwrap();
        let witness = |z: &[u128], bytes: &[u128]| {
            let lane = |lane: &[u128], i| F128::from_raw(lane.get(i).copied().unwrap_or(0));
            let size = region.capacity_bytes() as usize;
            (0..size).map(|i| [lane(z, i), lane(bytes, i)]).collect()
        };
        let before = recorded_fixture(b"prefix").events().len();
        let run = |advice| {
            let (mut prover, mut wire) = (recorded_fixture(b"prefix"), Wire::default());
            prove(Some(advice), (&mut prover, &mut wire), &mut ClearSends).unwrap();
            let bytes = wire.into_bytes();
            let mut channel = ProofChannel {
                stream: Stream::new(&bytes, 0),
                transcript: recorded_fixture(b"prefix"),
            };
            verify_stream(Some(region), &mut channel, &mut ClearDomain)?;
            channel.stream.finish().unwrap();
            assert_eq!(channel.transcript.events(), prover.events());
            let first =
                [prover.grinds(), channel.transcript.grinds()].map(|g| (g[0].event, g[0].bits));
            assert_eq!(first, [(before, 4); 2]);
            Ok::<_, BinaryJoltVerifierError>(bytes)
        };
        let bytes = [9, 8, 7, 6, 5];
        let wire = run(witness(&[1; 5], &bytes)).unwrap();
        // A 4-bit nonce for loss 9, eight rounds of three fields and a 2-bit nonce, the exit.
        assert_eq!(wire.len(), 8 + 8 * (3 * 16 + 8) + 3 * 16);
        let cases: [(&[u128], &[u128]); 4] = [
            (&[1, 1, 1, 1, 1, 2], &bytes),
            (&[1, 1, 0, 1], &[9, 8, 0, 6]),
            (&[], &[]),
            (&[1; 5], &[9, 8, 7, 6, 5, 0, 1]),
        ];
        for (z, bytes) in cases {
            let refused = run(witness(z, bytes));
            assert!(matches!(
                refused,
                Err(BinaryJoltVerifierError::Verifier(VerifierError::StageClaimSumcheckFailed {
                    stage, reason
                })) if stage == STAGE && reason == "the advice host's final claim disagrees"
            ));
        }
    }
}
