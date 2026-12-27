//! The prover's base case and close at the last private level
//! (`specs/zk-whir.md`, "Affine base case and closing").

use crate::entry::grind;
use crate::rounds::RoundState;
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::whir::base::{bind_scalars, bind_vector, draw_pair, project, BaseClose};
use binary_jolt_verifier::whir::challenge::draw_element;
use binary_jolt_verifier::whir::error::{WhirError, WhirPart};
use binary_jolt_verifier::whir::fold::{FoldChallenges, RoundRecord};
use binary_jolt_verifier::whir::params::Schedule;
use jolt_field::{One, F128};
use jolt_transcript::{FieldTranscript, ProverTranscript};

/// Binds the base case of a private `schedule` from `m_f` and `w_f` in
/// `dense`, its last level's overflow and fold pairs, and the `m_star` that
/// the last commit kept, grinding the schedule's base site; `dense` then holds
/// `m*`.
pub(crate) fn bind_base<T: FieldTranscript<F128> + ProverTranscript>(
    transcript: &mut T,
    schedule: &Schedule,
    mask: &[F128],
    dense: &mut RoundState,
    (overflow, rounds): (Vec<F128>, &[FoldChallenges]),
) -> Result<BaseClose, WhirError> {
    let (_, level, lanes) = schedule.last_private()?;
    let coefficients = lanes.coefficients();
    for len in [mask.len(), dense.message.len(), dense.weight.len()] {
        if len != coefficients {
            return Err(WhirError::Shape {
                part: WhirPart::FinalValues,
                expected: coefficients,
                actual: len,
            });
        }
    }
    let (projected, h) = project(mask)?;
    let inner = |v: &[F128]| v.iter().zip(&dense.weight).map(|(&v, &w)| v * w).sum();
    let scalars = [inner(mask), inner(&projected)];
    bind_scalars(transcript, &overflow, scalars)?;
    let nonce = grind(transcript, schedule.base_grind_bits())?;
    let [a, b] = draw_pair(transcript, &lanes, level.d, rounds)?;
    for ((m, &r), &n) in dense.message.iter_mut().zip(mask).zip(&projected) {
        *m = (F128::one() + a) * *m + a * r + b * n;
    }
    bind_vector(transcript, &dense.message, h);
    Ok(BaseClose {
        overflow,
        scalars,
        nonce,
        masked: dense.message.clone(),
        h,
    })
}

/// Runs a closing round over the first `rows` coefficients of `m*` and `w_f`
/// in `dense` for each difficulty in `bits`: binds `[u_0, u_2]`, grinds and
/// folds by the drawn challenge. Returns the records and their nonces.
#[expect(clippy::type_complexity, reason = "the records and their nonces")]
pub(crate) fn close_main<T: FieldTranscript<F128> + ProverTranscript>(
    transcript: &mut T,
    dense: &mut RoundState,
    rows: usize,
    bits: &[Option<GrindBits>],
) -> Result<(Vec<[F128; 2]>, Vec<Option<u32>>), WhirError> {
    dense.message.truncate(rows);
    dense.weight.truncate(rows);
    let (mut records, mut nonces) = (Vec::new(), Vec::new());
    for &bits in bits {
        let record = dense.coefficients()?;
        RoundRecord::Scalar(record).append(transcript);
        nonces.push(grind(transcript, bits)?);
        dense.fold(draw_element(transcript)?, false)?;
        records.push(record);
    }
    Ok((records, nonces))
}
