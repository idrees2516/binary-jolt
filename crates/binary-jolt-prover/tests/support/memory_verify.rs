//! Structured `memory.read` and `memory.value` checks through the engine with
//! the hosted framing, after the eager port-length checks.

use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::VectorChallenges;
use binary_jolt_verifier::ids::{OpeningId, RelationId, VirtualPolynomial};
use binary_jolt_verifier::proof::{BatchProof, ReadCheckingValues, ValEvaluationValues};
use binary_jolt_verifier::public::ram_init::evaluate_words;
use binary_jolt_verifier::stages::engine::{self, Checked, Decoded, Instance};
use binary_jolt_verifier::stages::memory::image::Output as ImageOutput;
use binary_jolt_verifier::stages::memory::read::verify::{
    self as read, Output as ReadOutput, ReadClaims,
};
use binary_jolt_verifier::stages::memory::value::verify::{
    self as value, AdvisedRam, Output as ValueOutput, SnapshotEvaluations,
};
use binary_jolt_verifier::stages::memory::value::MemoryValueBatchOutputClaims;
use binary_jolt_verifier::stages::router::cycles::Output as CyclesOutput;
use binary_jolt_verifier::stages::router::slots::Output as SlotsOutput;
use binary_jolt_verifier::statement::CheckedInputs;
use jolt_field::F128;
use jolt_sumcheck::CompressedSumcheckProof;
use jolt_transcript::{ClearDomain, FieldTranscript};
use jolt_verifier::VerifierError;
use std::borrow::Cow;

/// Main's error for an absent opening of an active paired register member.
fn missing(polynomial: VirtualPolynomial, relation: RelationId) -> BinaryJoltVerifierError {
    let id = OpeningId::virtual_polynomial(polynomial, relation).into();
    VerifierError::MissingOpeningClaim { id }.into()
}

fn failed(stage: &str, reason: &str) -> BinaryJoltVerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: stage.to_owned(),
        reason: reason.to_owned(),
    }
    .into()
}

pub fn verify_read<S: BitsCommitmentScheme, T: FieldTranscript<F128>>(
    checked: &CheckedInputs<'_, S>,
    proof: &BatchProof<ReadCheckingValues>,
    transcript: &mut T,
    vectors: &mut impl VectorChallenges<T>,
    slots: &SlotsOutput,
    cycles: &CyclesOutput,
) -> Result<ReadOutput, BinaryJoltVerifierError> {
    if !proof.values.ports.fits(checked.port_plan().fields(true)) {
        return Err(failed(
            "memory.read",
            "port values differ from the plan's sections",
        ));
    }
    let mut inputs = read::from_upstream(checked, transcript, vectors, slots, cycles)?;
    let (challenges, protection) = read::finish_read::<true, _>(
        checked,
        &mut inputs.batch,
        slots.memory.clone(),
        transcript,
        vectors,
    )?;
    let pair = inputs.batch.registers_read_checking.has_pair_reads();
    let mut planned = proof.values.clone();
    let surplus: Vec<F128> = (planned.pair.take_if(|_| !pair).into_iter().flatten())
        .chain(
            planned
                .ram_final
                .take_if(|_| inputs.batch.ram_output_check.is_none()),
        )
        .collect();
    let claims = ReadClaims::from_wire(&planned);
    let present = || {
        if pair && proof.values.pair.is_none() {
            return Err(missing(
                VirtualPolynomial::Rs1Ra,
                RelationId::RegistersReadReflected,
            ));
        }
        match (&inputs.batch.ram_output_check, &claims.ram_output_check) {
            (Some(_), None) => Err(failed(
                "MemoryReadBatch",
                "a present member is missing a claim, point or challenge for its final claim",
            )),
            _ => Ok(()),
        }
    };
    let cells = read::ReadInputs::installed(&inputs.batch, &inputs.claims);
    let declared = read::Prepared::new(&inputs.batch, &inputs.points, &challenges, cells);
    let declared = declared.checking(&present);
    let fields = claims.cells().into_iter().chain(surplus).collect();
    let mut decoded = Decoded::hosted("MemoryReadBatch", transcript, &proof.rounds, fields);
    let Checked {
        outputs, points, ..
    } = engine::verify(Instance::new(&declared)?, &mut decoded, &mut ClearDomain)?;
    protection.output(&inputs.batch.ram_read_checking, outputs, points)
}

/// The `memory.value` claims of a structured proof, as wire values or expanded.
pub trait ValueWire {
    fn writers(&self) -> usize;
    fn claims(&self) -> Cow<'_, MemoryValueBatchOutputClaims<F128>>;
}

impl ValueWire for ValEvaluationValues {
    fn writers(&self) -> usize {
        self.ports.wa.len()
    }

    fn claims(&self) -> Cow<'_, MemoryValueBatchOutputClaims<F128>> {
        Cow::Owned(self.expand())
    }
}

impl ValueWire for MemoryValueBatchOutputClaims<F128> {
    fn writers(&self) -> usize {
        self.ram_val_evaluation.port_wa.len()
    }

    fn claims(&self) -> Cow<'_, MemoryValueBatchOutputClaims<F128>> {
        Cow::Borrowed(self)
    }
}

/// Checks the aliased RAM Store and Inc copies of the claims, then the paired
/// register openings, after the rounds and before the terminal check.
#[expect(
    clippy::too_many_arguments,
    reason = "one argument per upstream claim source"
)]
pub fn verify_value<S: BitsCommitmentScheme, T: FieldTranscript<F128>>(
    checked: &CheckedInputs<'_, S>,
    wire: &impl ValueWire,
    rounds: &CompressedSumcheckProof<F128>,
    transcript: &mut T,
    slots: &SlotsOutput,
    memory_read: &ReadOutput,
    memory_image: Option<&ImageOutput>,
    snapshots: &SnapshotEvaluations,
    advice: AdvisedRam,
) -> Result<ValueOutput, BinaryJoltVerifierError> {
    if wire.writers() != checked.port_plan().fields(false).value_writers {
        return Err(failed(
            "memory.value",
            "port values differ from the plan's section",
        ));
    }
    let claims = &*wire.claims();
    let (registers, ram) = (&claims.registers_val_evaluation, &claims.ram_val_evaluation);
    let inputs = value::from_upstream(
        checked,
        slots,
        memory_read,
        memory_image,
        snapshots,
        advice,
        evaluate_words,
    )?;
    let challenges = inputs.batch.draw_ordered_challenges(transcript)?;
    let pair = inputs.batch.registers_val_evaluation.has_pair_writes();
    let aliases = || {
        inputs.batch.validate_aliases(claims)?;
        let reflected = [
            (registers.rd_reflected, VirtualPolynomial::RdWa),
            (registers.inc_hi, VirtualPolynomial::LinkTable),
        ];
        match reflected
            .into_iter()
            .find(|(value, _)| pair && value.is_none())
        {
            Some((_, polynomial)) => Err(missing(polynomial, RelationId::RegistersValReflected)),
            None => Ok(()),
        }
    };
    let declared = value::Prepared::new(&inputs, &challenges, snapshots, advice).checking(&aliases);
    let (paired, surplus): (Vec<_>, Vec<_>) = (registers.rd_reflected.into_iter())
        .chain(registers.inc_hi)
        .partition(|_| pair);
    let fields = [registers.rd_wa, registers.store, registers.inc]
        .into_iter()
        .chain(paired)
        .chain([ram.ram_ra])
        .chain(ram.port_wa.iter().copied())
        .chain(surplus)
        .collect();
    let mut decoded = Decoded::hosted("MemoryValueBatch", transcript, rounds, fields);
    let Checked {
        outputs, points, ..
    } = engine::verify(Instance::new(&declared)?, &mut decoded, &mut ClearDomain)?;
    Ok(ValueOutput {
        claims: outputs,
        points,
    })
}
