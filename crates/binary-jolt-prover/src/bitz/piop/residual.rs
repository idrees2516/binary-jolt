//! The prover of a ZK proof's prime-field residual, in the order of the
//! verifier's residual check: four masked rounds over the 16 cells, then the
//! endpoints `(a, d)` in the clear, each a `stage-send` after the block tag,
//! and the batch grind and draw of `theta`.

use binary_jolt_integer::{ProofPrime, Residue};
use binary_jolt_verifier::bitz::piop::{
    PiopError, Support, BATCH_LOSS, FREE_CELLS, RESIDUAL_LOSS, RESIDUAL_ROUNDS, RESIDUAL_SLOTS,
};
use binary_jolt_verifier::transcript::{absorb_send, absorb_tag};
use jolt_transcript::{FieldTranscript, ProverTranscript};

use super::{PiopTranscript, ProverError};

/// Proves `sum A'(x) B'(x) = sum_e eta_e A_e B_e` over the cells
/// `A'[e] = eta_e A_e`, `B'[e] = B_e` and the free cells, binding the low
/// bit first; the free cells take the last two pads.
pub(super) fn prove<'q, T, E>(
    fq: &ProofPrime<'q>,
    (eta, claims): (&[Residue<'q>], &[Residue<'q>]),
    transcript: &mut PiopTranscript<'_, T, E>,
) -> Result<(), E>
where
    T: FieldTranscript<Residue<'q>> + ProverTranscript,
    E: From<ProverError>,
{
    let (triples, []) = claims.as_chunks::<3>() else {
        return Err(ProverError::from(PiopError::ClaimCount).into());
    };
    if triples.len() > RESIDUAL_SLOTS {
        return Err(ProverError::from(PiopError::ResidualSlots).into());
    }
    let [pa, pb] = transcript
        .masks
        .as_ref()
        .ok_or(ProverError::Pads)?
        .free_cells(fq)?;
    let mut cells = vec![(fq.zero(), fq.zero()); 1 << RESIDUAL_ROUNDS];
    for (cell, ([a, b, _], &eta)) in cells.iter_mut().zip(triples.iter().zip(eta)) {
        *cell = (fq.mul(eta, *a), *b);
    }
    let free = [(pa, fq.zero()), (fq.zero(), pb)];
    for (cell, value) in FREE_CELLS.into_iter().zip(free) {
        *cells.get_mut(cell).ok_or(ProverError::Shape)? = value;
    }
    let bits = Support::Restricted
        .bits(fq, RESIDUAL_LOSS)
        .map_err(ProverError::from)?;
    absorb_tag(transcript.inner, "prime-residual");
    for _ in 0..RESIDUAL_ROUNDS {
        let (mut c0, mut c2) = (fq.zero(), fq.zero());
        for &[(a0, b0), (a1, b1)] in cells.as_chunks::<2>().0 {
            c0 = fq.add(c0, fq.mul(a0, b0));
            c2 = fq.add(c2, fq.mul(fq.sub(a1, a0), fq.sub(b1, b0)));
        }
        let mut sent = [c0, c2];
        transcript.mask(fq, &mut sent)?;
        let wire = sent.map(|lane| fq.to_canonical(lane));
        transcript.values("integer.piop.residual", &wire);
        absorb_send(transcript.inner, &wire);
        let _ = transcript.grind(bits)?;
        let r = transcript.challenge(fq, Support::Restricted)?;
        let fold = |x0, x1| fq.add(x0, fq.mul(r, fq.sub(x1, x0)));
        cells = cells
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[(a0, b0), (a1, b1)]| (fold(a0, a1), fold(b0, b1)))
            .collect();
    }
    let &[(a, d)] = cells.as_slice() else {
        return Err(ProverError::Shape.into());
    };
    let wire = [a, d].map(|end| fq.to_canonical(end));
    transcript.values("integer.piop.endpoints", &wire);
    absorb_send(transcript.inner, &wire);
    match &transcript.masks {
        Some(masks) if masks.used + 2 == masks.pads.len() => {}
        _ => return Err(ProverError::Pads.into()),
    }
    let bits = Support::Field.bits(fq, BATCH_LOSS);
    let _ = transcript.grind(bits.map_err(ProverError::from)?)?;
    // The verifier folds the rows with `theta`. A pad block takes its weights from a replay of that fold.
    let _theta = transcript.challenge(fq, Support::Field)?;
    Ok(())
}
