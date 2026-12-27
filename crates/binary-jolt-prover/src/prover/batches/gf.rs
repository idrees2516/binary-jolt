use super::{
    BinaryJoltProverError, BinaryJoltVerifierError, BitsCommitmentScheme, CheckedInputs,
    HostedProver, NativeColumns, PreparedTranscript, VectorProver, Wire,
};
use crate::bitz::bridge::committed::ProductRun;
use crate::bitz::front::shape;
use crate::family::FamilyWitness;
use crate::stages::link::binary::gf::member;
use binary_jolt_transcript::event::Sends;
use binary_jolt_verifier::bitz::bridge::{
    coverage::{binary_coverage_event, ProductClaims, RegisteredProduct},
    reads::ReadPlan,
};
use binary_jolt_verifier::proof::RouterCycleValues;
use binary_jolt_verifier::stages::{
    hosted::gf::ProductEndpoint, memory::value::Output as MemoryValue,
    reduce::cycles::bits_reduction::BitsColumnClaim, router::cycles::Output as RouterOutput,
};
use binary_jolt_verifier::verifier::bigint::merge_columns;
use jolt_field::F128;
use jolt_transcript::ClearDomain;

pub(crate) fn register<T: PreparedTranscript>(
    checked: &CheckedInputs<'_, impl BitsCommitmentScheme>,
    (endpoint, columns): (ProductEndpoint, NativeColumns),
    (transcript, vectors, wire): (&mut T, &mut VectorProver, &mut Wire),
) -> Result<ProductRun, BinaryJoltProverError> {
    let registered = RegisteredProduct::register(
        &ClearDomain,
        checked.records().map_err(BinaryJoltVerifierError::from)?,
        &endpoint,
        (
            transcript,
            &mut vectors
                .writing(|word| wire.append("binary.membership", "nonce", &word.to_le_bytes())),
        ),
    )?;
    let plan = ReadPlan::new(
        registered.gathers().iter().map(|g| g.source),
        checked.layout(),
    )
    .map_err(BinaryJoltVerifierError::from)?;
    ProductRun::new(registered, (columns, plan), checked.log_T())
}

type Coverage = (Option<RouterCycleValues>, Option<BitsColumnClaim<F128>>);

pub(crate) fn coverage(
    runs: &[ProductRun],
    values: &RouterCycleValues,
    output: &mut RouterOutput,
    (transcript, wire, sends): (
        &mut impl PreparedTranscript,
        &mut Wire,
        &mut impl Sends<F128>,
    ),
) -> Result<Coverage, BinaryJoltProverError> {
    let mut residual = None;
    let mut columns = None;
    for (index, run) in runs.iter().enumerate() {
        if let Some(high) = run.high {
            output.reflected = Some(high);
        }
        let count = [run.coverage];
        let sent = sends.send(&binary_coverage_event(index), &count);
        wire.fields("binary.coverage", &sent);
        residual = Some(
            RegisteredProduct::residual(
                &ClearDomain,
                residual.as_ref().unwrap_or(values),
                (&run.coverage, &sent),
                transcript,
            )
            .map_err(BinaryJoltVerifierError::from)?,
        );
        columns = merge_columns(
            &ClearDomain,
            columns,
            run.read_plan
                .column_claim(&ClearDomain, &run.reads, &run.r_bit, transcript)
                .map_err(BinaryJoltVerifierError::from)?,
        );
    }
    Ok((residual, columns))
}

pub(crate) fn prepare<T: PreparedTranscript>(
    run: &ProductRun,
    checked: &CheckedInputs<'_, impl BitsCommitmentScheme>,
    family: Option<&FamilyWitness>,
    value: &MemoryValue,
    r_3: &[F128],
    (transcript, vectors, wire): (&mut T, &mut VectorProver, &mut Wire),
) -> Result<(ProductClaims, Box<dyn HostedProver>), BinaryJoltProverError> {
    let claims = run.registered.prepare(
        &mut ClearDomain,
        checked.families(),
        checked.records().map_err(BinaryJoltVerifierError::from)?,
        (
            &run.weights,
            &run.coverage,
            value.claims.registers_val_evaluation.inc_hi.as_ref(),
        ),
        (&run.r_bit, r_3, value.r_5()),
        (
            transcript,
            &mut vectors
                .writing(|word| wire.append("binary.records", "nonce", &word.to_le_bytes())),
        ),
    )?;
    let table = checked
        .families()
        .binary()
        .iter()
        .zip(family.ok_or_else(shape)?.binary_tables())
        .find(|(family, _)| family.kind == run.registered.family().code())
        .ok_or_else(shape)?
        .1;
    let member = member(&claims.record, table).map_err(BinaryJoltVerifierError::from)?;
    Ok((claims, member))
}
