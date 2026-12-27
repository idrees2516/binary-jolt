use super::{memory::Memory, CycleSession, RouterSession};
use crate::commitment::BitsCommitmentScheme;
use crate::domain::StageDomain;
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
use crate::stages::{
    link::keccak::framework::KeccakChain,
    reduce::{
        cycles::{
            family::{FamilyClaims, TensorClaim},
            verify::{self as reduce_cycles, Reduced},
        },
        ports::{PortClaims, PortEndpoint},
    },
};
use crate::statement::CheckedInputs;
use crate::transcript::SessionTranscript;
use jolt_verifier::VerifierError;

pub(super) fn verify_stream<S: BitsCommitmentScheme, T: SessionTranscript, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    router: &mut RouterSession<'_, '_, T, S::VerifierState, D::Value>,
    cycles: CycleSession<D::Value>,
    memory: &mut Memory<D::Value>,
    integer_claims: Option<Vec<TensorClaim<D::Value>>>,
    domain: &mut D,
) -> Result<Reduced<D::Value>, BinaryJoltVerifierError> {
    let binary = memory.binary.take();
    let mut ports = memory.ports.take();
    let mut ports_ran = false;
    let reduction = reduce_cycles::verify_stream(
        checked,
        &mut router.channel,
        &router.slots,
        &cycles.output,
        &memory.read,
        &memory.value,
        &memory.bytecode,
        cycles.columns,
        |_, domain| {
            ports_ran = ports.is_some();
            family_claims(
                checked,
                integer_claims,
                router.arithmetic_claims.take(),
                binary,
                router.keccak.take(),
                router.bigint_claims.take(),
                ports.take().map(|p| (p, router.straddles.claims())),
                domain,
            )
        },
        domain,
    )
    .map_err(|error| in_batch(error, "reduce.cycles"))?;
    if checked.ports_present() != ports_ran {
        return Err(BinaryJoltVerifierError::ProofShape(
            ProofDecodeError::ProofShape,
        ));
    }
    Ok(reduction)
}

pub(super) fn in_batch(
    error: BinaryJoltVerifierError,
    batch: &'static str,
) -> BinaryJoltVerifierError {
    if matches!(error, BinaryJoltVerifierError::Wire { .. }) {
        error
    } else {
        error.in_batch(batch)
    }
}

/// The family claims as domain values.
#[expect(
    clippy::type_complexity,
    clippy::too_many_arguments,
    reason = "each family's claims as its stage hands them over, and the domain"
)]
fn family_claims<S: BitsCommitmentScheme, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    integer_claims: Option<Vec<TensorClaim<D::Value>>>,
    arithmetic_claims: Option<Vec<TensorClaim<D::Value>>>,
    binary_claims: Option<Vec<TensorClaim<D::Value>>>,
    keccak_chain: Option<KeccakChain<'_, D::Value>>,
    bigint: Option<Vec<TensorClaim<D::Value>>>,
    port_endpoints: Option<(Vec<PortEndpoint<D::Value>>, Vec<TensorClaim<D::Value>>)>,
    domain: &D,
) -> Result<Option<FamilyClaims<D::Value>>, BinaryJoltVerifierError> {
    let mut claims = None::<FamilyClaims<D::Value>>;
    if let Some(integer_claims) = integer_claims.filter(|claims| !claims.is_empty()) {
        claims.get_or_insert_default().extend_integer(
            checked
                .families()
                .integer_placement()
                .ok_or(ProofDecodeError::ProofShape)?,
            integer_claims,
        )?;
    }
    if let Some(extra) = arithmetic_claims.filter(|claims| !claims.is_empty()) {
        claims
            .get_or_insert_default()
            .extend_integer_advice(extra)?;
    }
    if let Some(extra) = binary_claims {
        claims
            .get_or_insert_default()
            .extend_binary(checked.families(), extra)?;
    }
    let keccak = keccak_chain.map(KeccakChain::finish).transpose()?;
    let mut ports = port_endpoints
        .map(|(endpoints, delta)| {
            let families = checked.port_families().families();
            let mut ports =
                PortClaims::new_fused(families, endpoints, domain).map_err(VerifierError::from)?;
            let straddles = ports.take_straddles(delta);
            claims.get_or_insert_default().extend_straddles(straddles);
            Ok::<_, BinaryJoltVerifierError>(ports)
        })
        .transpose()?;
    let (keccak, bigint) = match ports.as_mut() {
        Some(ports) => ports.join(keccak, bigint)?,
        None => (keccak, bigint),
    };
    if let Some(extra) = keccak {
        claims.get_or_insert_default().extend_keccak(extra)?;
    }
    if let Some(bigint) = bigint {
        claims.get_or_insert_default().extend_bigint(bigint)?;
    }
    if let Some(ports) = ports {
        claims
            .get_or_insert_default()
            .extend_deferred(ports.deferred);
    }
    Ok(claims)
}
