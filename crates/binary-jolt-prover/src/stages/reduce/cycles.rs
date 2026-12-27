//! Local reduce_cycles prover driver and kernel registry.
pub mod family;
pub(crate) mod walk;

use crate::backend::delegate_kernels;
use crate::error::BinaryJoltProverError;
use crate::optimized::mirror::ChunkMirrorPrepare;
use crate::optimized::tail::{BitsReductionPrepare, BytecodeReadCyclePrepare, RamRaProductPrepare};
use crate::plane::{BinaryJoltPlane, DigitWord};
use crate::prover::backend::ReduceCyclesInputs;
use crate::recorder::{ClaimRecorder, StepRecorder, Steps, StreamRecorder};
use crate::stages::StageProver;
use crate::state::BinaryProofState;
use crate::state::{Host, QueuedMembers};
use binary_jolt_transcript::event::Sends;
use binary_jolt_transcript::schedule::Output as Wire;
use binary_jolt_verifier::error::{BinaryJoltVerifierError, ProofDecodeError};
use binary_jolt_verifier::stages::reduce::cycles::bits_reduction::BitsColumnClaim;
use binary_jolt_verifier::stages::reduce::cycles::family::TensorClaim;
use binary_jolt_verifier::stages::reduce::cycles::{
    BitsReduction, BytecodeReadCycle, ChunkMirror, RamRaProduct, ReduceCyclesBatchChallenges,
    ReduceCyclesBatchInputClaims, ReduceCyclesBatchInputPoints, ReduceCyclesBatchOutputClaims,
    ReduceCyclesBatchOutputPoints,
};
use jolt_field::{JoltField, F128};
use jolt_kernels::{KernelContext, KernelSlots, PrepareKernelWithPlane};

pub use binary_jolt_verifier::stages::reduce::cycles::ReduceCyclesBatchSumchecks;
#[derive(KernelSlots)]
pub struct ReduceCyclesBatchKernels<F: JoltField, D: DigitWord = u64> {
    pub bytecode_read_cycle: Box<
        dyn PrepareKernelWithPlane<F, BytecodeReadCycle<F>, BinaryJoltPlane, BinaryProofState<D>>,
    >,
    pub ram_ra_product:
        Box<dyn PrepareKernelWithPlane<F, RamRaProduct<F>, BinaryJoltPlane, BinaryProofState<D>>>,
    pub bits_reduction:
        Box<dyn PrepareKernelWithPlane<F, BitsReduction<F>, BinaryJoltPlane, BinaryProofState<D>>>,
    pub chunk_mirror:
        Box<dyn PrepareKernelWithPlane<F, ChunkMirror<F>, BinaryJoltPlane, BinaryProofState<D>>>,
}
impl<D: DigitWord> Default for ReduceCyclesBatchKernels<F128, D> {
    fn default() -> Self {
        Self {
            bytecode_read_cycle: Box::<BytecodeReadCyclePrepare>::default(),
            ram_ra_product: Box::<RamRaProductPrepare>::default(),
            bits_reduction: Box::<BitsReductionPrepare>::default(),
            chunk_mirror: Box::<ChunkMirrorPrepare>::default(),
        }
    }
}
binary_jolt_verifier::reduce_cycles_batch_sumchecks_members!(impl_binary_stage_prover label="reduce.cycles", hosting=Some(Host::Reduction), driver={plane=BinaryJoltPlane, curate=|batch,claims,_points| { Ok(batch.opening_values(claims)) },},);

use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::proof::{BatchProof, BitsColumns};
use binary_jolt_verifier::stages::memory::bytecode::Output as MemoryBytecodeBatchOutput;
use binary_jolt_verifier::stages::memory::read::Output as MemoryReadBatchOutput;
use binary_jolt_verifier::stages::memory::value::Output as MemoryValueBatchOutput;
use binary_jolt_verifier::stages::engine;
use binary_jolt_verifier::stages::reduce::cycles::verify::{self, Inputs, Output, ReductionShape};
use binary_jolt_verifier::stages::router::cycles::Output as RouterCyclesBatchOutput;
use binary_jolt_verifier::stages::wire::Plan;
use binary_jolt_verifier::stages::router::slots::Output as RouterSlotsBatchOutput;
use binary_jolt_verifier::statement::CheckedInputs;
use jolt_sumcheck::{SequentialRounds, SumcheckRecorder};
use jolt_transcript::{FieldTranscript, ProverTranscript};
use jolt_verifier::VerifierError;

/// Proves the terminal batch from the five earlier outputs it reads and absorbs its 256 columns.
/// The caller draws `rho` only after return and opens at `(rho, output.point)`, low variables first.
#[expect(
    clippy::too_many_arguments,
    reason = "the terminal driver receives its context and five upstream outputs"
)]
pub fn prove<
    B: ?Sized,
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + ProverTranscript,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    transcript: &mut T,
    router_slots: &RouterSlotsBatchOutput,
    router_cycles: &RouterCyclesBatchOutput,
    memory_read: &MemoryReadBatchOutput,
    memory_value: &MemoryValueBatchOutput,
    memory_bytecode: &MemoryBytecodeBatchOutput,
) -> Result<(BatchProof<BitsColumns>, Output), BinaryJoltProverError>
where
    ReduceCyclesBatchSumchecks<F128>: StageProver<F128, B, BinaryProofState<D>>,
{
    prove_reducing(
        checked,
        kernels,
        transcript,
        router_slots,
        router_cycles,
        memory_read,
        memory_value,
        memory_bytecode,
        None,
        |_| Ok(Vec::new()),
        |_, _, _| Ok(()),
    )
}

/// Proves this batch with a family member hosted: `host` runs after the native
/// coefficient challenges and before the input claims, where the families draw their
/// weight coefficients `γ_i` and queue the member. The member's outcome is published
/// under `reduce.cycles`.
#[expect(
    clippy::too_many_arguments,
    reason = "the terminal driver receives its context, five upstream outputs and the host hook"
)]
pub fn prove_hosting<
    B: ?Sized,
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + ProverTranscript,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    transcript: &mut T,
    router_slots: &RouterSlotsBatchOutput,
    router_cycles: &RouterCyclesBatchOutput,
    memory_read: &MemoryReadBatchOutput,
    memory_value: &MemoryValueBatchOutput,
    memory_bytecode: &MemoryBytecodeBatchOutput,
    host: impl FnOnce(
        &mut T,
        &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    ) -> Result<(), BinaryJoltProverError>,
) -> Result<(BatchProof<BitsColumns>, Output), BinaryJoltProverError>
where
    ReduceCyclesBatchSumchecks<F128>: StageProver<F128, B, BinaryProofState<D>>,
{
    let inputs = verify::from_upstream(
        checked,
        router_slots,
        router_cycles,
        memory_read,
        memory_value,
        memory_bytecode,
    )?;
    prove_shaped(
        kernels,
        transcript,
        (inputs, ReductionShape::hosted(checked.log_T())),
        |_| Ok(Vec::new()),
        |_, transcript, kernels| host(transcript, kernels),
    )
}

/// [`prove_hosting`] with a BitZ bridge's column reads when `bridge` is `Some`
/// (`BitsReduction`'s last functional). Collects the family claims before
/// drawing the native batch challenges.
#[expect(
    clippy::too_many_arguments,
    reason = "the terminal driver receives its context, five upstream outputs and the host hook"
)]
pub fn prove_reducing<
    B: ?Sized,
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + ProverTranscript,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    transcript: &mut T,
    router_slots: &RouterSlotsBatchOutput,
    router_cycles: &RouterCyclesBatchOutput,
    memory_read: &MemoryReadBatchOutput,
    memory_value: &MemoryValueBatchOutput,
    memory_bytecode: &MemoryBytecodeBatchOutput,
    bridge: Option<BitsColumnClaim<F128>>,
    families: impl FnOnce(&mut T) -> Result<Vec<TensorClaim>, BinaryJoltProverError>,
    host: impl FnOnce(
        Vec<TensorClaim>,
        &mut T,
        &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    ) -> Result<(), BinaryJoltProverError>,
) -> Result<(BatchProof<BitsColumns>, Output), BinaryJoltProverError>
where
    ReduceCyclesBatchSumchecks<F128>: StageProver<F128, B, BinaryProofState<D>>,
{
    let inputs = verify::from_upstream(
        checked,
        router_slots,
        router_cycles,
        memory_read,
        memory_value,
        memory_bytecode,
    )?
    .with_bridge(bridge);
    let shape = ReductionShape::new(checked)?;
    prove_shaped(kernels, transcript, (inputs, shape), families, host)
}

fn prove_shaped<B: ?Sized, D: DigitWord, T: FieldTranscript<F128> + ProverTranscript>(
    kernels: &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    transcript: &mut T,
    (inputs, shape): (Inputs, ReductionShape),
    families: impl FnOnce(&mut T) -> Result<Vec<TensorClaim>, BinaryJoltProverError>,
    host: impl FnOnce(
        Vec<TensorClaim>,
        &mut T,
        &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    ) -> Result<(), BinaryJoltProverError>,
) -> Result<(BatchProof<BitsColumns>, Output), BinaryJoltProverError>
where
    ReduceCyclesBatchSumchecks<F128>: StageProver<F128, B, BinaryProofState<D>>,
{
    let (challenges, steps) = draw(kernels, transcript, &inputs.batch, shape, families, host)?;
    let (rounds, values, output) = run(
        kernels,
        transcript,
        inputs,
        &challenges,
        ClaimRecorder::new(steps),
    )?;
    Ok((BatchProof { rounds, values }, output))
}

/// Send the trace columns at the terminal batch absorb and retain them for the opening.
pub fn prove_stream<
    B: ?Sized,
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + ProverTranscript,
    E: Sends<F128>,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    (transcript, wire): (&mut T, &mut Wire),
    inputs: ReduceCyclesInputs<'_>,
    families: impl FnOnce(&mut T) -> Result<Vec<TensorClaim>, BinaryJoltProverError>,
    host: impl FnOnce(
        Vec<TensorClaim>,
        &mut T,
        &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    ) -> Result<(), BinaryJoltProverError>,
    sends: &mut E,
) -> Result<(BitsColumns, Output), BinaryJoltProverError>
where
    ReduceCyclesBatchSumchecks<F128>: StageProver<F128, B, BinaryProofState<D>>,
{
    let inputs = verify::from_upstream(
        checked,
        inputs.router_slots,
        inputs.router_cycles,
        inputs.memory_read,
        inputs.memory_value,
        inputs.memory_bytecode,
    )?
    .with_bridge(inputs.bridge);
    let shape = ReductionShape::new(checked)?;
    let (challenges, mut steps) =
        draw(kernels, transcript, &inputs.batch, shape, families, host)?;
    let recorder = StreamRecorder::new(wire, &mut steps, sends);
    let (_, columns, output) = run(kernels, transcript, inputs, &challenges, recorder)?;
    Ok((columns, output))
}

/// The verifier's plan of the batch under `shape`.
pub fn plan(
    shape: &ReductionShape,
    batch: &ReduceCyclesBatchSumchecks<F128>,
) -> Result<Plan, BinaryJoltProverError> {
    let degrees: Vec<&[usize]> = shape.family.as_deref().into_iter().collect();
    let parts = verify::parts(batch.bits_reduction.columns(), shape.family.is_some());
    let native = batch.geometry().map_err(BinaryJoltVerifierError::from)?;
    Ok(engine::plan(STAGE, &native, &degrees, parts)?)
}

/// The plan of the batch for the members queued under `shape`: none, or one
/// family member whose rounds are the shape's. A structured caller may queue no
/// member where `shape` has one; the batch is then planned without it.
pub fn queued_plan<B: ?Sized, D: DigitWord>(
    kernels: &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    shape: ReductionShape,
    batch: &ReduceCyclesBatchSumchecks<F128>,
) -> Result<Plan, BinaryJoltProverError> {
    let queued = kernels.apply_state(QueuedMembers(Host::Reduction, |member| {
        let degrees = member.degrees();
        let family = member.reduces_family() && member.num_rounds() == degrees.len();
        family.then(|| degrees.to_vec())
    }));
    match (queued.concat().as_slice(), shape.family.as_deref()) {
        ([], _) => plan(&ReductionShape::default(), batch),
        ([Some(degrees)], Some(declared)) if degrees == declared => plan(&shape, batch),
        _ => Err(BinaryJoltVerifierError::from(ProofDecodeError::ProofShape).into()),
    }
}

const STAGE: &str = "reduce.cycles";

/// Draws the batch challenges around the family claims and `host`, then plans the
/// batch for the members `host` queued.
fn draw<B: ?Sized, D: DigitWord, T: FieldTranscript<F128> + ProverTranscript>(
    kernels: &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    transcript: &mut T,
    batch: &ReduceCyclesBatchSumchecks<F128>,
    shape: ReductionShape,
    families: impl FnOnce(&mut T) -> Result<Vec<TensorClaim>, BinaryJoltProverError>,
    host: impl FnOnce(
        Vec<TensorClaim>,
        &mut T,
        &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    ) -> Result<(), BinaryJoltProverError>,
) -> Result<(ReduceCyclesBatchChallenges<F128>, Steps), BinaryJoltProverError> {
    let family_claims = families(transcript)?;
    let challenges = batch
        .draw_challenges(transcript)
        .map_err(BinaryJoltVerifierError::from)?;
    host(family_claims, transcript, kernels)?;
    let plan = queued_plan(kernels, shape, batch)?;
    Ok((challenges, Steps::new(plan.stage(), plan.events())))
}

fn run<
    B: ?Sized,
    D: DigitWord,
    T: FieldTranscript<F128> + ProverTranscript,
    R: SumcheckRecorder<F128> + StepRecorder,
>(
    kernels: &mut KernelContext<'_, F128, B, BinaryJoltPlane, BinaryProofState<D>>,
    transcript: &mut T,
    Inputs {
        batch,
        claims,
        points,
    }: Inputs,
    challenges: &ReduceCyclesBatchChallenges<F128>,
    recorder: R,
) -> Result<(R::Proof, BitsColumns, Output), BinaryJoltProverError>
where
    ReduceCyclesBatchSumchecks<F128>: StageProver<F128, B, BinaryProofState<D>>,
{
    let self_checks = kernels.session().prover_self_checks();
    let proved = batch.prove_with_self_checks(
        kernels,
        &mut SequentialRounds,
        &claims.concrete(),
        &points,
        challenges,
        recorder,
        transcript,
        self_checks,
    )?;
    let point = proved
        .output_points
        .bits_reduction
        .columns
        .into_iter()
        .next()
        .ok_or(VerifierError::StageClaimOutputMismatch { stage: 6 })
        .map_err(BinaryJoltVerifierError::from)?;
    let columns = proved.output_claims.bits_reduction.columns;
    Ok((
        proved.recorded.proof,
        BitsColumns(columns),
        Output { point },
    ))
}

binary_jolt_verifier::reduce_cycles_batch_sumchecks_members!(delegate_kernels stage=reduce_cycles,);
