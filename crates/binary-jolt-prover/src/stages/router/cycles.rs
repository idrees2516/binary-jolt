//! Prover driver for the five router cycle reductions and their attached links.
pub(crate) mod links;
pub(crate) mod ports;
#[cfg(not(target_os = "zkvm"))]
pub mod straddle;
use crate::recorder::{ClaimRecorder, Steps, StreamRecorder};
pub use links::PortLinkRecord;
use links::LinkCells;

use crate::backend::{delegate_kernels, BinaryJoltBackend};
use crate::error::BinaryJoltProverError;
use crate::optimized::routers::links::{LinkCycleTerms, RegisterCycleLinks};
use crate::optimized::routers::{
    RouterCycleBranchPrepare, RouterCycleComparePrepare, RouterCycleMemoryPrepare,
    RouterCycleShiftPrepare, RouterCycleVariantPrepare,
};
use crate::plane::{BinaryJoltPlane, BinaryWitnessView, DigitWord};
use crate::prover::backend::CpuKernels;
use crate::prover::bigint::ResidentBigintBridge;
use crate::stages::link::ports::PortRecord;
use crate::stages::hosted::{HostedOutcome, HostedRecorder};
use crate::stages::StageProver;
use crate::state::{BinaryProofState, CycleMembers, HostCycles, PublishGather, TakeCycles};
use binary_jolt_transcript::event::Sends;
use binary_jolt_transcript::schedule::Output as Wire;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::grinding::{VectorChallenges, VectorProver};
use binary_jolt_verifier::proof::{BatchProof, LinkPresence, RouterCycleValues};
use binary_jolt_verifier::stages::router::cycles as router_cycles;
use binary_jolt_verifier::stages::router::cycles::ports::{PortLinkDraws, PortLinks};
use binary_jolt_verifier::stages::router::cycles::straddle::{StraddleDraws, StraddleFamilyValues};
use binary_jolt_verifier::stages::router::cycles::{read_links, verify::Inputs, Output};
use binary_jolt_verifier::stages::router::cycles::{CycleMember, CyclesShape, GatherReads};
use binary_jolt_verifier::stages::router::cycles::{
    RouterCycleBranch, RouterCycleCompare, RouterCycleMemory, RouterCycleShift, RouterCycleVariant,
    RouterCyclesBatchChallenges, RouterCyclesBatchInputClaims, RouterCyclesBatchInputPoints,
    RouterCyclesBatchOutputClaims, RouterCyclesBatchOutputPoints,
};
use binary_jolt_verifier::stages::router::slots::Output as RouterSlotsBatchOutput;
use binary_jolt_verifier::stages::spartan::lane::Output as SpartanOuterBatchOutput;
use binary_jolt_verifier::statement::CheckedInputs;
use jolt_field::{JoltField, F128};
use jolt_protocol_traits::claims::OutputClaims;
use jolt_kernels::KernelContext;
use jolt_kernels::{KernelSlots, PrepareKernelWithPlane};
use jolt_sumcheck::SequentialRounds;
use jolt_transcript::{FieldTranscript, ProverTranscript};
use std::sync::Arc;

pub use binary_jolt_verifier::stages::router::cycles::RouterCyclesBatchSumchecks;

#[derive(KernelSlots)]
pub struct RouterCyclesBatchKernels<F: JoltField, D: DigitWord = u64> {
    pub variant: Box<
        dyn PrepareKernelWithPlane<F, RouterCycleVariant<F>, BinaryJoltPlane, BinaryProofState<D>>,
    >,
    pub shift: Box<
        dyn PrepareKernelWithPlane<F, RouterCycleShift<F>, BinaryJoltPlane, BinaryProofState<D>>,
    >,
    pub memory: Box<
        dyn PrepareKernelWithPlane<F, RouterCycleMemory<F>, BinaryJoltPlane, BinaryProofState<D>>,
    >,
    pub compare: Box<
        dyn PrepareKernelWithPlane<F, RouterCycleCompare<F>, BinaryJoltPlane, BinaryProofState<D>>,
    >,
    pub branch: Box<
        dyn PrepareKernelWithPlane<F, RouterCycleBranch<F>, BinaryJoltPlane, BinaryProofState<D>>,
    >,
}
impl<D: DigitWord> Default for RouterCyclesBatchKernels<F128, D> {
    fn default() -> Self {
        Self {
            variant: Box::<RouterCycleVariantPrepare>::default(),
            shift: Box::<RouterCycleShiftPrepare>::default(),
            memory: Box::<RouterCycleMemoryPrepare>::default(),
            compare: Box::<RouterCycleComparePrepare>::default(),
            branch: Box::<RouterCycleBranchPrepare>::default(),
        }
    }
}

binary_jolt_verifier::router_cycles_batch_sumchecks_members!(impl_binary_stage_prover label="router.cycles", hosting=None, driver={plane=BinaryJoltPlane, curate=|_batch, claims, _points| { Ok(native_cells(claims)) },},);

macro_rules! native_cells {
    (
        batch = $batch:ident,
        label = $label:literal,
        aggregates = $aggregates:tt,
        shape = $shape:ident,
        members = [$({ name: $member:ident, relation: $relation:path, presence: required },)+]
    ) => {
        /// Every native cell in canonical member order, aliased cells included.
        fn native_cells<F: JoltField>(claims: &RouterCyclesBatchOutputClaims<F>) -> Vec<F> {
            [$(claims.$member.opening_values(),)+].concat()
        }
    };
}
binary_jolt_verifier::router_cycles_batch_sumchecks_members!(native_cells);

/// Proves this batch from checked dimensions and verified upstream cells in low-variable-first order.
/// Concrete input conversion is shared with verification; invalid points or equations return a typed error.
pub fn prove<D: DigitWord, S: BitsCommitmentScheme, T: FieldTranscript<F128> + ProverTranscript>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<
        '_,
        F128,
        BinaryJoltBackend<F128, D>,
        BinaryJoltPlane,
        BinaryProofState<D>,
    >,
    transcript: (&mut T, &mut impl VectorChallenges<T>),
    spartan_outer: &SpartanOuterBatchOutput,
    router_slots: &RouterSlotsBatchOutput,
) -> Result<(BatchProof<RouterCycleValues>, Output), BinaryJoltProverError> {
    prove_with_ports(
        checked,
        kernels,
        transcript,
        spartan_outer,
        router_slots,
        None,
    )
}

/// Host or resident device record source for one port link in `router.cycles`.
pub enum PortLinkRecords {
    Host(Vec<PortLinkRecord>),
    Resident {
        family_id: usize,
        bridge: Arc<dyn ResidentBigintBridge>,
    },
}

/// The trace inputs of the port and straddle members of `router.cycles`.
pub struct LinkWitness<'a> {
    pub witness: BinaryWitnessView<'a>,
    /// Each port link's records, flag families then classes in key order;
    /// empty for a key without port links.
    pub records: Vec<PortLinkRecords>,
    /// The cycles that fetched an `ADVICE` row; read only by flag links.
    pub advice: &'a [usize],
    /// Each straddle family's records, loads then stores.
    pub straddles: &'a [Arc<Vec<PortRecord>>; 2],
    /// Public ranks in replay order, for linear-time sparse cycle support.
    pub straddle_order: [Vec<usize>; 2],
}

/// [`prove`] with the trace inputs for the port and straddle members.
pub fn prove_with_ports<
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + ProverTranscript,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut KernelContext<
        '_,
        F128,
        BinaryJoltBackend<F128, D>,
        BinaryJoltPlane,
        BinaryProofState<D>,
    >,
    transcript: (&mut T, &mut impl VectorChallenges<T>),
    spartan_outer: &SpartanOuterBatchOutput,
    router_slots: &RouterSlotsBatchOutput,
    witness: Option<LinkWitness<'_>>,
) -> Result<(BatchProof<RouterCycleValues>, Output), BinaryJoltProverError> {
    let (transcript, vectors) = transcript;
    let prepared = prepare_router_cycles(
        checked,
        kernels,
        (transcript, vectors),
        spartan_outer,
        router_slots,
        witness,
    )?;
    prepared.prove_host(checked, kernels, transcript)
}

/// Draw all links before sending their inputs. The optional joined gather
/// has one derived input between the port and straddle links.
/// Every sent element passes through `sends`.
pub fn prove_with_ports_stream<
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + ProverTranscript,
    E: Sends<F128>,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut CpuKernels<'_, D>,
    (transcript, vectors, wire): (&mut T, &mut VectorProver, &mut Wire),
    spartan_outer: &SpartanOuterBatchOutput,
    router_slots: &RouterSlotsBatchOutput,
    witness: LinkWitness<'_>,
    sends: &mut E,
) -> Result<(RouterCycleValues, Output), BinaryJoltProverError> {
    let prepared = prepare_router_cycles(
        checked,
        kernels,
        (
            transcript,
            &mut vectors.writing(|word| {
                wire.append("router.links", "nonce", &word.to_le_bytes());
            }),
        ),
        spartan_outer,
        router_slots,
        Some(witness),
    )?;
    prepared.prove_host_stream(checked, kernels, transcript, wire, sends)
}

impl PreparedRouterCycles {
    /// The shape of `batch`, with the joined gather when `reads` is present.
    pub fn shape<'c, S: BitsCommitmentScheme>(
        batch: &RouterCyclesBatchSumchecks<F128>,
        checked: &'c CheckedInputs<'_, S>,
        reads: Option<&GatherReads>,
    ) -> Result<CyclesShape<'c>, BinaryJoltProverError> {
        let configuration = checked.layout().configuration();
        let (families, links) = (checked.families(), checked.port_links());
        let gather = reads.and_then(GatherReads::widths);
        Ok(CyclesShape::new(batch, families, links, configuration, gather)?)
    }

    /// The shape of the `queued` members, whose identities must equal its
    /// members in order, with the gather [`admitted`](Self::admits_reads).
    pub fn queued_shape<'c, S: BitsCommitmentScheme>(
        &self,
        checked: &'c CheckedInputs<'_, S>,
        queued: &CycleMembers,
        subset: bool,
    ) -> Result<CyclesShape<'c>, BinaryJoltProverError> {
        if !Self::admits_reads(checked, queued.reads(), subset)? {
            return Err(straddle::shape());
        }
        let shape = Self::shape(&self.batch, checked, queued.reads())?;
        if !queued.identities().iter().copied().eq(shape.members()) {
            return Err(straddle::shape());
        }
        Ok(shape)
    }

    /// Whether `reads` are the gather the statement registers, or absent when
    /// the families declare none or `subset` lets a structured caller leave it out.
    pub fn admits_reads<S: BitsCommitmentScheme>(
        checked: &CheckedInputs<'_, S>,
        reads: Option<&GatherReads>,
        subset: bool,
    ) -> Result<bool, BinaryJoltProverError> {
        let declared = Self::gathers(checked);
        Ok(match reads {
            Some(reads) => declared && *reads == GatherReads::registered(checked)?,
            None => subset || !declared,
        })
    }

    /// Whether the statement's families declare the joined gather.
    pub fn gathers<S: BitsCommitmentScheme>(checked: &CheckedInputs<'_, S>) -> bool {
        let families = checked.families();
        families.has_integer_records()
            || families.has_bigint_records()
            || LinkPresence::of_families(families).binary
            || straddle::admitted(checked)
    }

    /// Every sent element passes through `sends`.
    pub fn prove_host_stream<
        D: DigitWord,
        S: BitsCommitmentScheme,
        T: FieldTranscript<F128> + ProverTranscript,
        E: Sends<F128>,
    >(
        self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        transcript: &mut T,
        wire: &mut Wire,
        sends: &mut E,
    ) -> Result<(RouterCycleValues, Output), BinaryJoltProverError> {
        let queued = kernels.apply_state(TakeCycles);
        let shape = self.queued_shape(checked, &queued, false)?;
        let events = shape.plan(&self.batch, checked.log_T())?.events().collect::<Vec<_>>();
        let widths = shape.widths().collect();
        let (members, reads) = queued.into_members();
        let mut steps = Steps::new(STAGE, events);
        let recorder = StreamRecorder::new(wire, &mut steps, sends);
        let self_checks = kernels.session().prover_self_checks();
        let proved = self.batch.prove_with_recorder(
            kernels,
            &mut SequentialRounds,
            &self.inputs,
            &self.points,
            &self.challenges,
            |_| HostedRecorder::new(recorder, members).with_widths(widths),
            transcript,
            self_checks,
        )?;
        let claims = (proved.output_claims, proved.output_points);
        self.finish_stream(checked, kernels, claims, (proved.outcomes, reads))
    }
}

/// Native inputs and the registration state used to assemble the router output.
/// After preparation, take `router.cycles` hosted members from the kernel context.
pub struct PreparedRouterCycles {
    pub batch: RouterCyclesBatchSumchecks<F128>,
    pub inputs: RouterCyclesBatchInputClaims<F128>,
    pub points: RouterCyclesBatchInputPoints<F128>,
    pub challenges: RouterCyclesBatchChallenges<F128>,
    port_draws: PortLinkDraws,
    straddle: Option<(StraddleDraws, [Option<StraddleFamilyValues>; 2])>,
}

impl PreparedRouterCycles {
    /// Port link challenges drawn ahead of the hosted `router.cycles` batch.
    pub fn port_draws(&self) -> &PortLinkDraws {
        &self.port_draws
    }
}

/// Draws the native and attachment challenges and queues all hosted members
/// in wire order, before any native or hosted sumcheck rounds.
pub fn prepare_router_cycles<
    D: DigitWord,
    S: BitsCommitmentScheme,
    T: FieldTranscript<F128> + ProverTranscript,
>(
    checked: &CheckedInputs<'_, S>,
    kernels: &mut CpuKernels<'_, D>,
    transcript: (&mut T, &mut impl VectorChallenges<T>),
    spartan_outer: &SpartanOuterBatchOutput,
    router_slots: &RouterSlotsBatchOutput,
    witness: Option<LinkWitness<'_>>,
) -> Result<PreparedRouterCycles, BinaryJoltProverError> {
    let (transcript, vectors) = transcript;
    let Inputs {
        batch,
        claims: inputs,
        points,
    } = router_cycles::verify::from_upstream(checked, spartan_outer, router_slots)?;
    let (challenges, port_draws, straddle_draws) =
        router_cycles::verify::draw_links(checked, &batch, transcript, vectors)?;
    let links = checked.port_links();
    let has_straddles = straddle::admitted(checked);
    let mut straddles = None;
    // Port links and admitted straddle links read the same cycle cells.
    // On a device-resident witness without host `bits`/`host_replay_trace`,
    // `LinkCells::new_or_device` still registers all port/straddle `LinkGroup`s
    // and `RegisterCycleLinks` for GPU compilation without touching host rows.
    let mut attached = None;
    let mut records = Vec::new();
    if let Some(link) = witness.filter(|_| !links.is_empty() || has_straddles) {
        if has_straddles {
            straddles = Some((link.straddles, link.straddle_order));
        }
        let r_bit = router_slots.x.get(..6).ok_or_else(straddle::shape)?;
        let cells = LinkCells::new_or_device(checked, (kernels.session(), link.witness), r_bit)?;
        let advice = if links.is_empty() {
            &[][..]
        } else {
            records = link.records;
            link.advice
        };
        attached = Some(
            LinkCycleTerms::new(cells, advice)
                .map_err(|error| BinaryJoltProverError::Prover(error.into()))?,
        );
    }
    if !links.is_empty() {
        let attached = attached.as_mut().ok_or_else(straddle::shape)?;
        ports::host((links, &port_draws), &records, attached, kernels)?;
    }
    let straddles = straddles
        .zip(straddle_draws)
        .map(|((records, order), draws)| {
            straddle::prepare((records, attached.as_mut()), &order, draws)
        })
        .transpose()?;
    if let Some(attached) = attached.filter(|attached| !attached.is_empty()) {
        kernels
            .apply_state(RegisterCycleLinks(attached))
            .map_err(|error| BinaryJoltProverError::Prover(error.into()))?;
    }
    let straddle = straddles
        .map(|(prepared, members)| {
            let members = CycleMembers::new(members, None);
            kernels.apply_state(HostCycles(members)).map(|()| prepared)
        })
        .transpose()
        .map_err(|error| BinaryJoltProverError::Prover(error.into()))?;
    Ok(PreparedRouterCycles {
        batch,
        inputs,
        points,
        challenges,
        port_draws,
        straddle,
    })
}

const STAGE: &str = "router.cycles";

impl PreparedRouterCycles {
    /// Runs the CPU rounds after preparation has drawn the prelude and queued the hosted members.
    pub fn prove_host<
        D: DigitWord,
        S: BitsCommitmentScheme,
        T: FieldTranscript<F128> + ProverTranscript,
    >(
        self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut KernelContext<
            '_,
            F128,
            BinaryJoltBackend<F128, D>,
            BinaryJoltPlane,
            BinaryProofState<D>,
        >,
        transcript: &mut T,
    ) -> Result<(BatchProof<RouterCycleValues>, Output), BinaryJoltProverError> {
        let queued = kernels.apply_state(TakeCycles);
        // A structured caller queues the gather only when it proves one.
        let shape = self.queued_shape(checked, &queued, true)?;
        let steps = shape.plan(&self.batch, checked.log_T())?.events().collect::<Vec<_>>();
        let widths = shape.widths().collect();
        let (members, reads) = queued.into_members();
        let self_checks = kernels.session().prover_self_checks();
        let proved = self.batch.prove_with_recorder(
            kernels,
            &mut SequentialRounds,
            &self.inputs,
            &self.points,
            &self.challenges,
            |_| {
                let recorder = ClaimRecorder::new(Steps::new(STAGE, steps));
                HostedRecorder::new(recorder, members).with_widths(widths)
            },
            transcript,
            self_checks,
        )?;
        let claims = (proved.output_claims, proved.output_points);
        let (values, output) =
            self.finish_stream(checked, kernels, claims, (proved.outcomes, reads))?;
        let rounds = proved.recorded.proof;
        Ok((BatchProof { rounds, values }, output))
    }

    /// Hands each hosted outcome, in the shape's member order, to its
    /// consumer: the gather's fields go out split by source. Retains link
    /// cells for the later coverage and bytecode equations.
    pub fn finish_stream<D: DigitWord, S: BitsCommitmentScheme>(
        self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        (claims, points): (RouterCyclesBatchOutputClaims<F128>, RouterCyclesBatchOutputPoints<F128>),
        (outcomes, reads): (Vec<HostedOutcome>, Option<GatherReads>),
    ) -> Result<(RouterCycleValues, Output), BinaryJoltProverError> {
        let links = checked.port_links();
        let shape = Self::shape(&self.batch, checked, reads.as_ref())?;
        let members = shape.members().collect::<Vec<_>>();
        if members.len() != outcomes.len() {
            return Err(straddle::shape());
        }
        let (mut port_outcomes, mut straddle_outcomes) = (Vec::new(), Vec::new());
        for (identity, outcome) in members.into_iter().zip(outcomes) {
            match identity {
                CycleMember::Flag(_) | CycleMember::Class(_) => port_outcomes.push(outcome),
                CycleMember::Straddle(_) => straddle_outcomes.push(outcome),
                CycleMember::Gather => {
                    let split = reads.as_ref().and_then(|r| r.split(outcome.output_claims));
                    let pieces = split.ok_or_else(straddle::shape)?;
                    let point = outcome.point;
                    kernels.apply_state(PublishGather { point, pieces });
                }
            }
        }
        let Self {
            port_draws,
            straddle,
            ..
        } = self;
        let native = shape.sent(&claims);
        let counts = [claims.variant.straddle_load, claims.variant.straddle_store];
        let native_shape = (&PortLinks::default(), shape.presence, shape.exit);
        let (mut values, _) = read_links(&mut native.iter(), native_shape, (&[], counts))?;
        values.ports = ports::finish(links, &values, &port_outcomes)?;
        let straddle = straddle
            .map(|(draws, families)| {
                if straddle_outcomes.len() != families.iter().flatten().count() {
                    return Err(straddle::shape());
                }
                let values = straddle::output(families, &straddle_outcomes, counts)?;
                Ok((draws, values))
            })
            .transpose()?;
        values.straddle = straddle.as_ref().map(|(_, values)| values.clone());
        let output = Output {
            claims: claims.into(),
            points,
            straddle,
            ports: port_draws,
            reflected: None,
            port_inc_link: values.ports.inc_link,
        };
        Ok((values, output))
    }
}

pub use prepare_router_cycles as prepare_router_cycles_device;

binary_jolt_verifier::router_cycles_batch_sumchecks_members!(delegate_kernels stage=router_cycles,);
