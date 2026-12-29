use crate::{
    error::BinaryJoltProverError,
    prover::advice::{ProofHeader, ProverAdvice},
    prover::CrossingRecords,
};
use binary_jolt_transcript::schedule::Output;
use binary_jolt_verifier::{
    bitz::bigint::BigintHeader,
    commitment::{BitsCommitmentScheme, BitsWire},
    proof::write_header,
    statement::CheckedInputs,
};

/// What a proof writes before its stages.
pub(in crate::prover) enum Start<C> {
    /// The clear header and this trace commitment.
    Clear(C),
    /// The bytes that the caller wrote, and the crossing classes of its row.
    Written(Vec<u8>, CrossingRecords),
}

pub(super) fn start<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    advice: &impl ProverAdvice,
    start: &Start<S::Commitment>,
    wire: &mut Output,
) -> Result<(), BinaryJoltProverError> {
    let bits = match start {
        Start::Clear(bits) => bits,
        Start::Written(bytes, _) => {
            wire.append("proof.front", "header", bytes);
            return Ok(());
        }
    };
    match advice.header() {
        ProofHeader::Staged(bytes) => wire.append("proof.header", "header", bytes),
        ProofHeader::Execution(binding) => {
            let families = checked.families();
            let counts = BigintHeader {
                counts: families
                    .bigint_placement()
                    .map_or_else(Default::default, |placement| *placement.counts()),
                integer_counts: families
                    .integer_placement()
                    .map_or_else(Default::default, |placement| *placement.counts()),
            };
            write_header(checked, binding, &counts, |label, kind, bytes| {
                wire.append(label, kind, bytes);
            })?;
        }
    }
    bits.send_commitment(|root, samples| {
        wire.append("trace.commitment", "digest", root);
        wire.fields("trace.commitment.samples", samples);
    });
    Ok(())
}
