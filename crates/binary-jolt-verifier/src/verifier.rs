//! Ordered verification of all nine reduction batches and the trace and static openings.
pub mod bigint;
#[cfg(all(target_os = "zkvm", feature = "test-utils"))]
mod census;
mod commitments;
pub use commitments::stream::{read_router, RouterSession};
#[cfg(any(test, feature = "shape-replay"))]
pub use commitments::TraceCommitment;
mod entry;
#[cfg(not(target_os = "zkvm"))]
pub use entry::{check_packed_child, check_packed_child_with_header};
mod lanes;
#[cfg(any(test, feature = "test-utils"))]
pub use lanes::verify_cycles;
pub use lanes::{CycleSession, PrefixContinuation};
mod memory;
mod openings;
use memory::Memory;
pub(crate) mod outer;
pub use outer::{outer_groups, outer_plan, verify_outer_stream};
pub use outer::{Outer, OuterGroups, OuterMember, OuterOutputs, OuterShape};
mod reduce;
#[cfg(any(test, feature = "shape-replay"))]
pub use entry::replay_shape_in;
#[cfg(all(feature = "observe-openings", not(target_os = "zkvm")))]
pub use entry::{observe_openings, ObservedProof};
#[cfg(any(test, feature = "test-utils"))]
pub use entry::{replay_bytes, replay_bytes_in, replay_chunk_bytes};
pub use entry::{
    replay_stages_in, verify, ByteAdmission, Bytes, Chunk, ChunkReceipt, PinnedChunkBytes,
    ProofSource, RequiredSingle, Role, Single, Staged, VerifiedChunk, VerifyRequest,
};
mod sheet_fold;
#[cfg(all(target_os = "zkvm", feature = "node-row-profile"))]
use crate::node_row_profile::{RowPhase, Span};
use crate::{
    advice::{AdviceRegion, AdvisedExecutionBinding, CheckedAdvisedExecution},
    bitz::auxiliary::AuxPending,
    commitment::BitsCommitmentScheme,
    domain::StageDomain,
    error::BinaryJoltVerifierError,
    proof::{stream::Stream, ExecutionStream, Header},
    stages::reduce::cycles::family::TensorClaim,
    statement::CheckedInputs,
    transcript::SessionTranscript,
    whir::merkle::MerkleScratch,
};
#[cfg(all(test, feature = "test-utils"))]
pub(crate) use commitments::fixture_trace_commitment;
#[cfg(not(target_os = "zkvm"))]
pub use commitments::record_stream_prime;
use jolt_field::F128;
use jolt_transcript::ClearDomain;
pub use sheet_fold::SheetFold;

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "tests evaluate and perturb small concrete tables"
)]
mod tests;

pub(crate) fn verify_stream<S: BitsCommitmentScheme, T: SessionTranscript>(
    checked: &CheckedInputs<'_, S>,
    header: &Header<'_>,
    common: Option<&CheckedAdvisedExecution>,
    scratch: &mut MerkleScratch,
) -> Result<(T, VerifiedChunk), BinaryJoltVerifierError> {
    verify_stream_in(checked, header, common, scratch, &mut ClearDomain)
}

/// [`verify_stream`] with `domain` reading the sent elements of the stages that take one.
pub(crate) fn verify_stream_in<
    S: BitsCommitmentScheme,
    T: SessionTranscript,
    D: StageDomain<Value = F128>,
>(
    checked: &CheckedInputs<'_, S>,
    header: &Header<'_>,
    common: Option<&CheckedAdvisedExecution>,
    scratch: &mut MerkleScratch,
    domain: &mut D,
) -> Result<(T, VerifiedChunk), BinaryJoltVerifierError> {
    verify_body(checked, header.execution_stream(), common, scratch, domain)
}

fn verify_body<S: BitsCommitmentScheme, T: SessionTranscript, D: StageDomain<Value = F128>>(
    checked: &CheckedInputs<'_, S>,
    body: ExecutionStream<'_, '_>,
    common: Option<&CheckedAdvisedExecution>,
    scratch: &mut MerkleScratch,
    domain: &mut D,
) -> Result<(T, VerifiedChunk), BinaryJoltVerifierError> {
    #[cfg(all(target_os = "zkvm", feature = "node-row-profile"))]
    let _phase = Span::enter(RowPhase::SumcheckGkr);
    let (geometry, advice) = (checked.keccak_link_geometry()?, body.advice);
    let router = commitments::stream::read_execution(checked, body, common, &geometry, domain)?;
    let genesis = genesis(advice, &router);
    let (router, cycles, memory, integer) = verify_stages(checked, genesis, router, domain)?;
    openings::verify_stream(checked, router, cycles, memory, integer, scratch, domain)
}

/// Every batch of `header`'s body over `domain`, through the last draw
/// before the openings, and the stream at the first byte after the stages.
fn verify_stages_in<'wire, S: BitsCommitmentScheme, T: SessionTranscript, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    body: ExecutionStream<'_, 'wire>,
    domain: &mut D,
) -> Result<(T, Stream<'wire>), BinaryJoltVerifierError> {
    let (geometry, advice) = (checked.keccak_link_geometry()?, body.advice);
    let router = commitments::stream::read_execution(checked, body, None, &geometry, domain)?;
    let genesis = genesis(advice, &router);
    let (router, cycles, memory, integer) = verify_stages(checked, genesis, router, domain)?;
    let stages = openings::finish_stages(checked, router, cycles, memory, integer, domain)?;
    let replayed = stages.into_parts();
    Ok((replayed.transcript, replayed.stream))
}

/// The cycle and memory stages after `router`, of an execution advised by
/// `advice` if present; [`openings::finish_stages`] runs the rest.
#[expect(
    clippy::type_complexity,
    reason = "the sessions and claims that reduce.cycles reads"
)]
fn verify_stages<'a, 'wire, S: BitsCommitmentScheme, T: SessionTranscript, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    genesis: Option<AdviceRegion>,
    mut router: RouterSession<'a, 'wire, T, S::VerifierState, D::Value>,
    domain: &mut D,
) -> Result<
    (
        RouterSession<'a, 'wire, T, S::VerifierState, D::Value>,
        CycleSession<D::Value>,
        Memory<D::Value>,
        Option<Vec<TensorClaim<D::Value>>>,
    ),
    BinaryJoltVerifierError,
> {
    record!(stage("router.cycles"));
    let cycles = router.read_cycles(checked, domain);
    record!(sync(&router.channel.transcript));
    let cycles = cycles?;
    record!(stage("memory.read"));
    let result = memory::stream::verify(checked, genesis, &mut router, &cycles, domain);
    record!(sync(&router.channel.transcript));
    let (memory, integer) = result?;
    Ok((router, cycles, memory, integer))
}

/// The region of an advised genesis whose advice commitment `router` read.
fn genesis<T, St, V>(
    advice: Option<AdvisedExecutionBinding<'_>>,
    router: &RouterSession<'_, '_, T, St, V>,
) -> Option<AdviceRegion> {
    advice
        .filter(|_| router.genesis.is_some())
        .map(|advice| advice.identity.region())
}

/// What the stages leave a private opening: the transcript through the last
/// draw before the openings, the stream at the first byte after the stages,
/// the trace commitment's state and the auxiliary claim, if any.
pub struct Replayed<'w, T, St, V = F128> {
    pub transcript: T,
    pub stream: Stream<'w>,
    pub trace: St,
    pub auxiliary: Option<AuxPending<V>>,
}

/// The stages after a bound trace commitment, from the first byte of `stream`
/// after it, over `domain`, through the last draw before the openings, with the
/// advice reduction of a `genesis` region whose commitment the caller binds. It
/// accepts nothing by itself.
#[cfg(any(test, feature = "shape-replay"))]
pub fn replay_bound_stages_in<'w, S: BitsCommitmentScheme, T: SessionTranscript, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    (trace, genesis): (TraceCommitment<T, S::VerifierState>, Option<AdviceRegion>),
    stream: Stream<'w>,
    domain: &mut D,
) -> Result<Replayed<'w, T, S::VerifierState, D::Value>, BinaryJoltVerifierError> {
    let geometry = checked.keccak_link_geometry()?;
    let log_rows = commitments::commitment_geometry(checked)?;
    let read = commitments::stream::read_body;
    let router = read(checked, trace, stream, log_rows, &geometry, domain)?;
    let (router, cycles, memory, integer) = verify_stages(checked, genesis, router, domain)?;
    let stages = openings::finish_stages(checked, router, cycles, memory, integer, domain)?;
    Ok(stages.into_parts())
}
