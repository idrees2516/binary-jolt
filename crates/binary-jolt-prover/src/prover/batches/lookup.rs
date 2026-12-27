//! The prover of a zero-knowledge row's endpoint lookup, after the last column
//! reduction.

use crate::bitz::front::shape;
use crate::error::BinaryJoltProverError;
use binary_jolt_arith::BitsRow;
use binary_jolt_kernels::round::pair_sums;
use binary_jolt_transcript::event::{Encoding, Message, Numbered, Sends};
use binary_jolt_transcript::schedule::Output as Wire;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::points::equality_table;
use binary_jolt_verifier::stages::memory::bytecode::lookup::{draw, tables, DEGREE, STAGE};
use binary_jolt_verifier::stages::memory::bytecode::verify::HaltEndpoint;
use binary_jolt_verifier::statement::CheckedInputs;
use binary_jolt_verifier::transcript::{absorb_send, PreparedTranscript};
use jolt_field::F128;
use jolt_prover::ProverError;
use jolt_sumcheck::{grind_round, SumcheckError};

/// Sends `n` rounds of `E(h,·)` times the weighted tables, low variable first,
/// then `H(r)` when the program is committed. `rows` are the program's encoded
/// bytecode rows.
pub(super) fn prove<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    endpoint: Option<HaltEndpoint<F128>>,
    rows: &[BitsRow],
    (transcript, wire): (&mut impl PreparedTranscript, &mut Wire),
    sends: &mut impl Sends<F128>,
) -> Result<(), BinaryJoltProverError> {
    let Some(HaltEndpoint { h, .. }) = endpoint else {
        return Ok(());
    };
    let (tables, committed) = tables(checked, Some(rows))?;
    let mut a = equality_table(&h)?;
    let mut b = tables.weighted(draw(transcript)?);
    let (mut r, mut nonce) = (Vec::with_capacity(h.len()), Vec::new());
    let mut events = Numbered::new(STAGE);
    for round in 0..h.len() {
        let coefficients = pair_sums(&mut a, &mut b, r.last().copied())
            .map_err(SumcheckError::backend)
            .map_err(ProverError::from)?;
        let event = events.next(Message::Round, Encoding::Vector, DEGREE);
        let sent = sends.send(&event, &coefficients);
        wire.fields(STAGE, &sent);
        absorb_send(transcript, &sent);
        nonce.clear();
        grind_round::<F128, _>(DEGREE, round, &mut nonce, transcript).map_err(ProverError::from)?;
        if let Some(word) = nonce.first() {
            wire.append(STAGE, "nonce", &word.to_le_bytes());
        }
        r.push(
            transcript
                .challenge()
                .map_err(BinaryJoltVerifierError::from)?,
        );
    }
    if committed {
        let halt = [tables.at(&r)?.1.ok_or_else(shape)?];
        let sent = sends.send(&events.next(Message::Output, Encoding::Vector, 1), &halt);
        wire.fields(STAGE, &sent);
        absorb_send(transcript, &sent);
    }
    Ok(())
}
