//! Local prover driver and kernel registry for batch `memory.read`.
use crate::prover::backend::{CpuKernels, MemoryReadInputs};
use crate::recorder::{ClaimRecorder, StepRecorder, Steps, StreamRecorder};
use binary_jolt_transcript::event::Sends;
use binary_jolt_transcript::schedule::Output as Wire;
use binary_jolt_verifier::grinding::{VectorChallenges, VectorProver};

#[cfg(not(target_os = "zkvm"))]
#[path = "ports.rs"]
pub(crate) mod ports;

use crate::backend::{delegate_kernels, BinaryJoltBackend};
use crate::error::BinaryJoltProverError;
use crate::optimized::memory::RegistersReadCheckingPrepare;
use crate::optimized::ram::RamReadCheckingPrepare;
use crate::optimized::ram_output::RamOutputCheckPrepare;
use crate::plane::{BinaryJoltPlane, BinaryWitnessView, DigitWord};
use crate::stages::StageProver;
use crate::state::BinaryProofState;
use binary_jolt_kernels::memory::ReadCycles;
use binary_jolt_kernels::BinaryJoltKernelError;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;

use binary_jolt_verifier::proof::{BatchProof, ReadCheckingValues};
use binary_jolt_verifier::stages::engine::Instance;
use binary_jolt_verifier::stages::memory::read::verify::{
    finish_read, from_upstream, Output, Prepared, RamProtection, ReadClaims, ReadInputs,
};
use binary_jolt_verifier::stages::memory::read::{
    ports::RamMemoryRead,
    ram_output_check::RamOutputCheck,
    ram_read_checking::RamReadChecking,
    registers_read_checking::RegistersReadChecking,
    verify::{
        MemoryReadBatchChallenges, MemoryReadBatchInputClaims, MemoryReadBatchInputPoints,
        MemoryReadBatchOutputClaims, MemoryReadBatchOutputPoints,
    },
};
use binary_jolt_verifier::stages::router::cycles::Output as RouterCyclesBatchOutput;
use binary_jolt_verifier::stages::router::slots::Output as RouterSlotsBatchOutput;
use binary_jolt_verifier::statement::CheckedInputs;
use jolt_field::{JoltField, F128};
use jolt_kernels::KernelContext;
use jolt_kernels::{
    ApplyState, KernelError, KernelSlots, PrepareKernelWithPlane, ProverInputs, SumcheckKernel,
};
use jolt_sumcheck::{SequentialRounds, SumcheckRecorder};
use jolt_transcript::{ClearDomain, FieldTranscript, ProverTranscript};

pub use binary_jolt_verifier::stages::memory::read::MemoryReadBatchSumchecks;
#[derive(KernelSlots)]
pub struct MemoryReadBatchKernels<F: JoltField, D: DigitWord = u64> {
    pub registers_read_checking: Box<
        dyn PrepareKernelWithPlane<
            F,
            RegistersReadChecking<F>,
            BinaryJoltPlane,
            BinaryProofState<D>,
        >,
    >,
    pub ram_read_checking: Box<
        dyn PrepareKernelWithPlane<F, RamReadChecking<F>, BinaryJoltPlane, BinaryProofState<D>>,
    >,
    pub ram_output_check:
        Box<dyn PrepareKernelWithPlane<F, RamOutputCheck<F>, BinaryJoltPlane, BinaryProofState<D>>>,
}
impl<D: DigitWord> Default for MemoryReadBatchKernels<F128, D> {
    fn default() -> Self {
        Self {
            registers_read_checking: Box::<RegistersReadCheckingPrepare>::default(),
            ram_read_checking: Box::<RamReadCheckingPrepare>::default(),
            ram_output_check: Box::<RamOutputCheckPrepare>::default(),
        }
    }
}
binary_jolt_verifier::memory_read_batch_sumchecks_members!(impl_binary_stage_prover label="memory.read", hosting=None, driver={plane = BinaryJoltPlane, curate = |_batch, claims, _points| { Ok(ReadClaims::from(claims.clone()).cells()) },},);

/// Proves read and public output checks from batches `router.slots` and `router.cycles` at their low-variable-first points.
/// Uses the verifier's conversion and shares the checked public I/O allocation.
pub fn prove<D: DigitWord, S: BitsCommitmentScheme, T: FieldTranscript<F128> + ProverTranscript>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<
        '_,
        F128,
        BinaryJoltBackend<F128, D>,
        BinaryJoltPlane,
        BinaryProofState<D>,
    >,
    transcript: &mut T,
    vectors: &mut impl VectorChallenges<T>,
    router_slots: &RouterSlotsBatchOutput,
    router_cycles: &RouterCyclesBatchOutput,
) -> Result<(BatchProof<ReadCheckingValues>, Output), BinaryJoltProverError> {
    let read = prove_with_ports(
        checked,
        kernels,
        transcript,
        vectors,
        router_slots,
        router_slots.memory.clone(),
        router_cycles,
    )?;
    Ok((read.proof, read.output))
}

/// The proven batch, its output with the protection weight, and the read
/// relation with its drawn protection and port terms.
pub struct ProvedRead {
    pub proof: BatchProof<ReadCheckingValues>,
    pub output: Output,
    pub relation: RamReadChecking<F128>,
}

/// Proves the read batch with the bridge’s virtual word weights and target.
pub fn prove_with_ports<
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + ProverTranscript,
    V: VectorChallenges<T>,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<
        '_,
        F128,
        BinaryJoltBackend<F128, D>,
        BinaryJoltPlane,
        BinaryProofState<D>,
    >,
    transcript: &mut T,
    vectors: &mut V,
    router_slots: &RouterSlotsBatchOutput,
    memory: Option<RamMemoryRead<F128>>,
    router_cycles: &RouterCyclesBatchOutput,
) -> Result<ProvedRead, BinaryJoltProverError> {
    kernels.session().ensure_native("memory.read")?;
    let prepared = prepare_memory_read(
        checked,
        transcript,
        vectors,
        router_slots,
        memory,
        router_cycles,
    )?;
    let recorder = ClaimRecorder::new(prepared.steps()?);
    let (rounds, output, relation) = prepared.run(kernels, transcript, recorder)?;
    let values = output.claims.clone().into_wire();
    Ok(ProvedRead {
        proof: BatchProof { rounds, values },
        output,
        relation,
    })
}

pub fn prove_stream<
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + ProverTranscript,
    E: Sends<F128>,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut CpuKernels<'_, D>,
    (transcript, vectors, wire): (&mut T, &mut VectorProver, &mut Wire),
    inputs: MemoryReadInputs<'_>,
    sends: &mut E,
) -> Result<Output, BinaryJoltProverError> {
    kernels.session().ensure_native("memory.read")?;
    let prepared = {
        let mut phases = vectors.writing(|word| {
            wire.append("memory.read.phase", "nonce", &word.to_le_bytes());
        });
        prepare_memory_read(
            checked,
            transcript,
            &mut phases,
            inputs.router_slots,
            inputs.memory,
            inputs.router_cycles,
        )?
    };
    let mut steps = prepared.steps()?;
    let recorder = StreamRecorder::new(wire, &mut steps, sends);
    let (_, output, _) = prepared.run(kernels, transcript, recorder)?;
    Ok(output)
}

/// The batch's steps, read from the verifier's plan.
pub fn steps(
    batch: &MemoryReadBatchSumchecks<F128>,
    claims: &MemoryReadBatchInputClaims<F128>,
    points: &MemoryReadBatchInputPoints<F128>,
    challenges: &MemoryReadBatchChallenges<F128>,
) -> Result<Steps, BinaryJoltProverError> {
    let declared = Prepared::new(batch, points, challenges, ReadInputs::installed(batch, claims));
    let instance = Instance::<_, ClearDomain>::new(&declared)?;
    Ok(Steps::new("memory.read", instance.plan().events()))
}

impl PreparedMemoryRead {
    pub fn steps(&self) -> Result<Steps, BinaryJoltProverError> {
        steps(&self.batch, &self.claims, &self.points, &self.challenges)
    }

    fn run<
        D: DigitWord,
        T: FieldTranscript<F128> + ProverTranscript,
        R: SumcheckRecorder<F128> + StepRecorder,
    >(
        self,
        kernels: &mut CpuKernels<'_, D>,
        transcript: &mut T,
        recorder: R,
    ) -> Result<(R::Proof, Output, RamReadChecking<F128>), BinaryJoltProverError> {
        let Self {
            batch,
            claims,
            points,
            challenges,
            protection,
        } = self;
        let self_checks = kernels.session().prover_self_checks();
        // The read relations share one cell for their common cycle rounds.
        let cycles = ReadCycles::new(batch.registers_read_checking.r_3())
            .map_err(BinaryJoltKernelError::from)?;
        kernels.apply_state(BatchCycles(Some(cycles)));
        let proved = batch.prove_with_self_checks(
            kernels,
            &mut SequentialRounds,
            &claims,
            &points,
            &challenges,
            recorder,
            transcript,
            self_checks,
        );
        kernels.apply_state(BatchCycles(None));
        let proved = proved?;
        let relation = batch.ram_read_checking;
        let output = protection.output(&relation, proved.output_claims.into(), proved.output_points)?;
        Ok((proved.recorded.proof, output, relation))
    }
}

/// Native inputs after read protection.
pub struct PreparedMemoryRead {
    pub batch: MemoryReadBatchSumchecks<F128>,
    pub claims: MemoryReadBatchInputClaims<F128>,
    pub points: MemoryReadBatchInputPoints<F128>,
    pub challenges: MemoryReadBatchChallenges<F128>,
    pub protection: RamProtection,
}

/// Performs the prelude in the same transcript order as the CPU driver.
pub fn prepare_memory_read<S: BitsCommitmentScheme, T: FieldTranscript<F128>>(
    checked: &CheckedInputs<'_, S>,
    transcript: &mut T,
    vectors: &mut impl VectorChallenges<T>,
    router_slots: &RouterSlotsBatchOutput,
    memory: Option<RamMemoryRead<F128>>,
    router_cycles: &RouterCyclesBatchOutput,
) -> Result<PreparedMemoryRead, BinaryJoltProverError> {
    let _setup = tracing::info_span!("rv64i.memory.read.setup").entered();
    let mut inputs = from_upstream(checked, transcript, vectors, router_slots, router_cycles)?;
    let (challenges, protection) = finish_read::<{ cfg!(not(target_os = "zkvm")) }, _>(
        checked,
        &mut inputs.batch,
        memory,
        transcript,
        vectors,
    )?;
    Ok(PreparedMemoryRead {
        batch: inputs.batch,
        claims: inputs.claims,
        points: inputs.points,
        challenges,
        protection,
    })
}

impl<D: DigitWord>
    PrepareKernelWithPlane<F128, RamReadChecking<F128>, BinaryJoltPlane, BinaryProofState<D>>
    for BinaryJoltBackend<F128, D>
{
    fn prepare_with_plane(
        &self,
        session: &mut BinaryProofState<D>,
        witness: BinaryWitnessView<'_>,
        inputs: ProverInputs<'_, F128, RamReadChecking<F128>>,
    ) -> Result<
        Box<dyn SumcheckKernel<F128, BinaryProofState<D>, Relation = RamReadChecking<F128>>>,
        KernelError<F128>,
    > {
        #[cfg(not(target_os = "zkvm"))]
        if !inputs.relation.ports().plan().is_empty() {
            return ports::prepare_read(session, witness, inputs);
        }
        self.memory_read
            .ram_read_checking
            .prepare_with_plane(session, witness, inputs)
    }
}

/// Offers batch `memory.read`'s cycle cell to the host read members it
/// prepares, or withdraws it.
struct BatchCycles(Option<ReadCycles>);

impl<D: DigitWord> ApplyState<BatchCycles> for BinaryProofState<D> {
    type Output = ();
    fn apply_state(&mut self, BatchCycles(cycles): BatchCycles) {
        self.read_cycles = cycles;
    }
}

delegate_kernels! {
    stage = memory_read,
    batch = MemoryReadBatchSumchecks,
    label = "memory.read",
    aggregates = {},
    shape = members,
    members = [
        {name: registers_read_checking, relation: RegistersReadChecking, presence: required},
        {name: ram_output_check, relation: RamOutputCheck, presence: optional},
    ]
}
