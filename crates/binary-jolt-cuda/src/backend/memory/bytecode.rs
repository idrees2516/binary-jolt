mod records;

use std::error::Error as StdError;

use binary_jolt_arith::BitsRow;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::plane::DigitWord;
use binary_jolt_prover::prover::backend::MemoryBytecodeInputs;
use binary_jolt_prover::prover::{ClearSends, CpuKernels, ProvingBackend};
use binary_jolt_prover::state::{Host, ProofScope, PublishHosted, TakeHosted};
use binary_jolt_transcript::schedule::{EndState, Failure, Output as WireOutput};
use binary_jolt_transcript::LaneKeccak;
use binary_jolt_verifier::commitment::{BitsCommitmentScheme, Face};
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::RoundBatch;
use binary_jolt_verifier::proof::{BatchProof, BytecodeAddressValues};
use binary_jolt_verifier::stages::engine::Decoded;
use binary_jolt_verifier::stages::memory::bytecode::verify::{self, Inputs, Output, Shape};
use binary_jolt_verifier::stages::memory::bytecode::{
    BytecodeReadAddressOutputClaims, MemoryBytecodeBatchChallenges, MemoryBytecodeBatchOutputPoints,
};
use binary_jolt_verifier::statement::{CheckedInputs, FamilyDescriptor};
use binary_jolt_verifier::transcript::{static_columns, PreparedTranscript};
use jolt_field::F128;
use jolt_transcript::{protocol_tag, ClearDomain, ProverState};
use thiserror::Error;

pub(super) use records::RecordBytecodeLayout;

use super::CudaSession;
use crate::device::schedule::bytecode::{
    receipt, replay_plain, BytecodeJob, BytecodeLayout, Translation,
};
use crate::device::telemetry::{self, Phase};
use crate::device::ExpandedTrace;
use crate::CapabilityMiss;

const BATCH: &str = "memory.bytecode";

type Proof = BatchProof<BytecodeAddressValues>;
type Folded = (
    Proof,
    BytecodeReadAddressOutputClaims<F128>,
    MemoryBytecodeBatchOutputPoints<F128>,
);

#[derive(Debug, Error)]
enum ReceiptError {
    #[error("could not capture the bytecode batch transcript: {0:?}")]
    Capture(Failure),
    #[error("the bytecode receipt has the wrong shape")]
    Shape,
    #[error("the bytecode verifier and replay ended at different transcripts")]
    State,
}

fn device(error: impl StdError + Send + Sync + 'static) -> BinaryJoltProverError {
    BinaryJoltProverError::Device(Box::new(error))
}

pub(super) fn replay_verifier(transcript: &ProverState<LaneKeccak>) -> ProverState<LaneKeccak> {
    let tag = const { protocol_tag(b"memory.bytecode replay") };
    let mut verifier = ProverState::<LaneKeccak>::new_with_seed(&tag.into(), &0_u64, [0; 32]);
    verifier.duplex_sponge_state = transcript.duplex_sponge_state.clone();
    verifier
}

struct ReleasePortsOnExit<'a, 'b> {
    session: &'a CudaSession<'b>,
    families: &'a FamilyDescriptor,
    proof: ProofScope,
}

impl Drop for ReleasePortsOnExit<'_, '_> {
    fn drop(&mut self) {
        self.session.release_compact_ports(self.families);
        // reduce.cycles can reuse the staged Xbigint tables immediately after bytecode.
        self.session.release_bigint_resident(self.proof);
    }
}

/// Select the driver before the native draws. A declared hosted layout
/// must complete on the device, including every queued projection.
#[expect(
    clippy::too_many_arguments,
    reason = "native and RecordCheck layouts use one batch prelude"
)]
pub(super) fn prove_bytecode<S, T, D>(
    session: &CudaSession<'_>,
    layout: Option<&BytecodeLayout>,
    records: Option<&RecordBytecodeLayout>,
    checked: &CheckedInputs<'_, S>,
    kernels: &mut CpuKernels<'_, D>,
    (transcript, out): (&mut T, &mut WireOutput),
    inputs: MemoryBytecodeInputs<'_>,
    host: impl FnOnce(
        &mut T,
        &mut CpuKernels<'_, D>,
        &mut WireOutput,
        &mut ClearSends,
    ) -> Result<(), BinaryJoltProverError>,
    sends: &mut ClearSends,
) -> Result<Output, BinaryJoltProverError>
where
    S: BitsCommitmentScheme,
    T: PreparedTranscript,
    D: DigitWord,
{
    let proof = kernels.session().proof_scope();
    let _release = ReleasePortsOnExit {
        session,
        families: checked.families(),
        proof,
    };
    let bytecode = inputs.witness.bytecode();
    let hosting = checked.hosting().map_err(BinaryJoltVerifierError::from)?;
    let hosted = hosting.members(RoundBatch::Bytecode).next().is_some();
    let missing = || device(CapabilityMiss::Stage { stage: BATCH });
    let layout = {
        let _span = tracing::info_span!("cuda.memory.bytecode.match").entered();
        match layout.filter(|layout| layout.holds_geometry(checked.log_T(), bytecode.rows().len()))
        {
            Some(layout)
                if hosted == records.is_some()
                    && transcript.device_duplex().map_err(device)?.is_some()
                    && session.with_proof_expansion(proof, |trace| {
                        Ok(trace.is_some_and(|trace| layout.holds_trace(session.context(), trace)))
                    })? =>
            {
                Some(layout)
            }
            _ => None,
        }
    };
    let Some(layout) = layout else {
        return Err(session.fail_device_stage(BATCH));
    };
    let (admitted, challenges) = {
        let _span = tracing::info_span!("cuda.memory.bytecode.admit").entered();
        let admitted = verify::from_upstream(
            checked,
            inputs.router_slots,
            inputs.router_cycles,
            inputs.memory_read,
            inputs.memory_value,
            inputs.bigint_lanes,
        )?;
        let challenges = verify::draw_host_challenges(checked, &admitted.batch, transcript)?;
        (admitted, challenges)
    };
    let translation = Translation::new(checked, &admitted, &challenges)?;
    telemetry::phase(Phase::Drawn);
    let before_host = records.map(|_| replay_verifier(transcript.integer_prover_transcript()));
    let members = {
        let _span = tracing::info_span!("cuda.memory.bytecode.host").entered();
        host(transcript, kernels, out, &mut *sends)?;
        kernels
            .apply_state(TakeHosted(Host::Bytecode))
            .map_err(device)?
    };
    if let Some(records) = records {
        records.validate(checked, &members)?;
    } else if !members.is_empty() {
        return Err(device(ReceiptError::Shape));
    }
    let committed = checked.preprocessing().key().is_some();
    let rows = kernels
        .session()
        .encoded_bytecode()
        .filter(|rows| rows.len() == bytecode.rows().len())
        .ok_or_else(missing)?;
    let ((_, claims, points), hosted) = session.with_proof_expansion(proof, |trace| {
        let trace = trace
            .filter(|trace| layout.holds_trace(session.context(), trace))
            .ok_or_else(missing)?;
        let job = tracing::info_span!("cuda.memory.bytecode.prepare")
            .in_scope(|| {
                let cache = trace
                    .rows()
                    .and_then(|rows| Some((rows.stream.as_deref()?, &rows.origin)));
                BytecodeJob::new_resident(
                    &admitted.batch,
                    &admitted.claims,
                    &challenges,
                    bytecode,
                    cache,
                )
            })
            .map_err(device)?;
        let transcript = transcript.integer_prover_transcript();
        if let Some(records) = records {
            let (proof, point, terminals) = records.fold(
                session,
                layout,
                &job,
                (trace, rows),
                (
                    proof,
                    &inputs,
                    before_host.as_ref().ok_or_else(missing)?,
                    kernels.session().port_replay(),
                ),
                &members,
                (&admitted, &challenges, &translation),
                (transcript, out, &mut *sends),
                checked,
            )?;
            Ok((proof, Some((point, terminals))))
        } else {
            fold(
                session,
                layout,
                job,
                (trace, rows),
                (&admitted, &challenges, &translation),
                (transcript, out, &mut *sends),
                checked,
            )
            .map(|proof| (proof, None))
        }
    })?;
    if let Some((point, terminals)) = hosted {
        let published =
            PublishHosted::from_device(Host::Bytecode, members, &point, terminals, None)
                .map_err(device)?;
        kernels.apply_state(published).map_err(device)?;
    }
    let batch = admitted.batch;
    let _span = tracing::info_span!("cuda.memory.bytecode.finish").entered();
    let column_point = committed
        .then(|| static_columns(transcript, Face::Bytecode))
        .transpose()
        .map_err(BinaryJoltVerifierError::from)?;
    let output = verify::finish(
        &ClearDomain,
        checked,
        &batch,
        (claims, points),
        &challenges,
        column_point,
    )?;
    Ok(output)
}

fn fold<S: BitsCommitmentScheme>(
    session: &CudaSession<'_>,
    layout: &BytecodeLayout,
    job: BytecodeJob,
    (trace, rows): (&ExpandedTrace, &[BitsRow]),
    (admitted, challenges, translation): (
        &Inputs,
        &MemoryBytecodeBatchChallenges<F128>,
        &Translation,
    ),
    (transcript, out, sends): (
        &mut ProverState<LaneKeccak>,
        &mut WireOutput,
        &mut ClearSends,
    ),
    checked: &CheckedInputs<'_, S>,
) -> Result<Folded, BinaryJoltProverError> {
    let committed = checked.preprocessing().key().is_some();
    let job = job.for_plan(translation).map_err(device)?;
    let capture = |t: &ProverState<LaneKeccak>| EndState::capture(t).map_err(ReceiptError::Capture);
    let start = capture(transcript).map_err(device)?;
    let uploaded = {
        let _span = tracing::info_span!("cuda.memory.bytecode.upload").entered();
        layout
            .upload_resident(&job, session.context(), trace, rows, false)
            .map_err(device)?
    };
    let run = {
        let _span = tracing::info_span!("cuda.memory.bytecode.run").entered();
        uploaded.run(&start).map_err(device)?
    };
    let _span = tracing::info_span!("cuda.memory.bytecode.replay").entered();
    let mut verifier = replay_verifier(transcript);
    let (reduced, fields) =
        replay_plain(&job, translation, &run, (transcript, out, sends)).map_err(device)?;
    let (proof, ..) =
        receipt(&run, &reduced.point, committed).ok_or_else(|| device(ReceiptError::Shape))?;
    let mut evidence = Decoded::hosted(BATCH, &mut verifier, &proof.rounds, fields);
    let shape = &Shape::default();
    let (claims, points, ..) = verify::verify_batch(
        checked,
        admitted.view(),
        challenges,
        shape,
        (&mut evidence, &mut ClearDomain),
    )?;
    if capture(transcript).map_err(device)? != capture(&verifier).map_err(device)? {
        return Err(device(ReceiptError::State));
    }
    Ok((proof, claims, points))
}
