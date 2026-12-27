//! Batch `memory.read` wiring: read checking followed by agreement with public I/O.

use super::ports::{RamMemoryRead, RamPortFamily, RamPortPlan, RamReadPorts};
use super::ram_output_check::{PublicInputEvaluation, RamOutputCheck, RamOutputCheckOutputClaims};
use super::ram_read_checking::RamReadCheckingOutputClaims;
use super::ram_read_checking::{RamReadChecking, RamReadCheckingInputClaims};
use super::registers_read_checking::{
    RegistersReadCheckingChallenges, RegistersReadCheckingInputClaims,
    RegistersReadCheckingOutputClaims,
};
pub use super::{
    MemoryReadBatchChallenges, MemoryReadBatchInputClaims, MemoryReadBatchInputPoints,
    MemoryReadBatchOutputClaims, MemoryReadBatchOutputPoints, MemoryReadBatchSumchecks,
};
use crate::advice::{AdviceError, AdviceRegion};
use crate::commitment::BitsCommitmentScheme;
use crate::error::BinaryJoltVerifierError;
use crate::grinding::{
    register_read_coefficients, GroupKind, PhaseGroups, PhaseSite, StreamPhases, VectorChallenges,
};
use crate::domain::{affine, affine_with, cell, terminal, Factor, StageDomain, Sum};
use crate::ids::{
    ChallengeId, DerivedId, FamilyExpr, OpeningId, ReadCheckingDerived, RelationId,
    VirtualPolynomial,
};
use crate::points::PointsError;
use crate::proof::stream::{Channel, Source};
use crate::proof::{ReadCheckingValues, ReadPortValues};
use crate::stages::engine::{self, Batch, Checked, Evidence, Instance, Wire};
use crate::stages::router::cycles::Output as RouterCyclesBatchOutput;
use crate::stages::router::slots::Output as RouterSlotsBatchOutput;
use crate::stages::wire::Part;
use crate::statement::{CheckedInputs, LOG_T_MAX};
use binary_jolt_arith::{word_mask::WordMask, Configuration};
use binary_jolt_transcript::event::Action;
use common::protected_words::ProtectedWords;
use jolt_field::{JoltField, Zero, F128};
use jolt_protocol_traits::claims::{OutputClaims, SumcheckChallenges};
use jolt_protocol_traits::expr::SymbolicSumcheck;
use jolt_sumcheck::BatchPrelude;
use jolt_transcript::FieldTranscript;
use jolt_verifier::stages::relations::ConcreteSumcheck;
use jolt_verifier::VerifierError;
use std::collections::BTreeMap;
use std::sync::Arc;

/// Read-checking cells and their low-variable-first points, consumed by batches `memory.value`, `memory.bytecode` and `reduce.cycles`.
pub struct Output<V = F128> {
    pub log_K_ram: usize,
    /// Register selectors and state values read by batches `memory.value` and `memory.bytecode`; RAM selector read by batch `reduce.cycles`.
    /// The RAM value cell is the protected endpoint `Z = Val + γ C(a_ram) U(r_4)`.
    pub claims: ReadClaims<V>,
    /// Address-first points, followed by bit and/or cycle coordinates, read by batches `memory.value`, `memory.bytecode` and `reduce.cycles`.
    pub points: MemoryReadBatchOutputPoints<F128>,
    /// The virtual read fold and protection point `reduce.ports` reads.
    pub ports: RamReadPorts<F128>,
    /// `γ C(a_ram)`, the public weight with which batch `memory.value`
    /// authenticates the protected term of `Z`.
    pub protection_weight: F128,
}
impl<V> Output<V> {
    /// The low-variable-first RAM address point consumed by batches `memory.value`, `memory.bytecode` and `reduce.cycles`.
    pub fn a_ram(&self) -> Result<&[F128], PointsError> {
        ram_address(&self.points, self.log_K_ram)
    }

    /// Address and bit prefix used by RAM boundary requests.
    pub fn final_point(&self) -> Result<&[F128], PointsError> {
        self.points
            .ram_read_checking
            .ram_val
            .get(..self.log_K_ram + 6)
            .ok_or(PointsError::Dimension {
                expected: self.log_K_ram + 6,
                actual: self.points.ram_read_checking.ram_val.len(),
            })
    }
    /// The final configured register-address coordinates of the RAM point, consumed by batch `memory.bytecode` as the register address point.
    pub fn a_reg(&self, configuration: Configuration) -> Result<&[F128], PointsError> {
        let address = self.a_ram()?;
        let start = address
            .len()
            .checked_sub(configuration.log_register_count())
            .ok_or(PointsError::Dimension {
                expected: configuration.log_register_count(),
                actual: address.len(),
            })?;
        address.get(start..).ok_or(PointsError::Dimension {
            expected: configuration.log_register_count(),
            actual: address.len(),
        })
    }
    /// The low-variable-first cycle point consumed by batches `memory.value`, `memory.bytecode` and `reduce.cycles`.
    pub fn r_4(&self) -> Result<&[F128], PointsError> {
        let a = self.a_ram()?.len();
        let point = &self.points.ram_read_checking.ram_ra;
        point.get(a..).ok_or(PointsError::Dimension {
            expected: a,
            actual: point.len(),
        })
    }
}

fn ram_address(
    points: &MemoryReadBatchOutputPoints<F128>,
    log_K_ram: usize,
) -> Result<&[F128], PointsError> {
    let point = &points.ram_read_checking.ram_ra;
    point.get(..log_K_ram).ok_or(PointsError::Dimension {
        expected: log_K_ram,
        actual: point.len(),
    })
}

/// The batch and consumed cells established by `from_upstream` from verified router outputs.
pub struct Inputs {
    pub batch: MemoryReadBatchSumchecks<F128>,
    pub claims: MemoryReadBatchInputClaims<F128>,
    pub points: MemoryReadBatchInputPoints<F128>,
}

/// Draws register coefficients, RAM protection and the shared virtual read fold.
pub fn finish_read<const INSTALL_MEMORY: bool, T: FieldTranscript<F128>>(
    checked: &CheckedInputs<'_, impl BitsCommitmentScheme>,
    batch: &mut MemoryReadBatchSumchecks<F128>,
    memory: Option<RamMemoryRead<F128, impl Into<Option<F128>>>>,
    transcript: &mut T,
    vectors: &mut impl VectorChallenges<T>,
) -> Result<(MemoryReadBatchChallenges<F128>, RamProtection), BinaryJoltVerifierError> {
    let pair = batch.registers_read_checking.has_pair_reads();
    let coefficients = vectors.phase(transcript, PhaseSite::RegisterRead, |draws| {
        draws.linear_scalars(register_read_coefficients(pair))
    })?;
    record!(fields("gamma.read", &coefficients));
    let challenges = MemoryReadBatchChallenges {
        registers_read_checking: RegistersReadCheckingChallenges::from_transcript_values(
            coefficients.into_iter(),
        )
        .map_err(VerifierError::from)?,
        ram_read_checking: Default::default(),
        ram_output_check: batch.ram_output_check.as_ref().map(|_| Default::default()),
    };
    let read = &mut batch.ram_read_checking;
    let protection =
        RamProtection::draw::<INSTALL_MEMORY, _>(checked, read, memory, transcript, vectors)?;
    Ok((challenges, protection))
}

/// The coefficient and public word mask shared by the read and value checks.
pub struct RamProtection {
    mask: WordMask<F128>,
    gamma: F128,
}

impl RamProtection {
    /// Draw after the native read challenges, before the first family coefficient.
    /// An occupied port writer draws `q` before `γ`.
    fn draw<const INSTALL_MEMORY: bool, T: FieldTranscript<F128>>(
        checked: &CheckedInputs<'_, impl BitsCommitmentScheme>,
        read: &mut RamReadChecking<F128>,
        memory_read: Option<RamMemoryRead<F128, impl Into<Option<F128>>>>,
        transcript: &mut T,
        vectors: &mut impl VectorChallenges<T>,
    ) -> Result<Self, BinaryJoltVerifierError> {
        let metadata = checked.preprocessing().program().metadata();
        let memory = &checked.statement().device.memory_layout;
        let words_in_domain = 1_u64 << checked.log_K_ram();
        for (address, bytes) in [
            (memory.trusted_advice_start, memory.max_trusted_advice_size),
            (
                memory.untrusted_advice_start,
                memory.max_untrusted_advice_size,
            ),
        ] {
            if bytes > 0 {
                let start = memory
                    .remapped_word_address(address)
                    .map_err(BinaryJoltVerifierError::MemoryLayout)?;
                let words = AdviceRegion::aligned_capacity_words(start, bytes)?;
                if start
                    .checked_add(words)
                    .is_none_or(|end| end > words_in_domain)
                {
                    return Err(AdviceError::Region.into());
                }
            }
        }
        let words = ProtectedWords::new(memory, metadata.pc_base, metadata.extent, words_in_domain)
            .map_err(BinaryJoltVerifierError::MemoryLayout)?;
        let gamma = if read.ports().plan().is_empty() {
            let gamma = transcript.challenge()?;
            if INSTALL_MEMORY {
                read.ports_mut().read_memory(memory_read)?;
            }
            gamma
        } else {
            vectors.phase(transcript, PhaseSite::RamProtect, |draws| {
                read.ports_mut()
                    .draw_address(checked.log_K_ram(), |len| draws.point(len))?;
                let gamma = draws.scalar()?;
                if INSTALL_MEMORY {
                    read.ports_mut().read_memory(memory_read)?;
                }
                if let Some(memory) = &mut read.ports_mut().memory {
                    memory.fold = draws.scalar()?;
                }
                Ok::<_, BinaryJoltVerifierError>(gamma)
            })?
        };
        record!(scalar("gamma.protect", gamma));
        read.set_protection(words.ranges().into(), gamma);
        Ok(Self {
            mask: WordMask::new(words.ranges()),
            gamma,
        })
    }

    /// The groups of the phase [`Self::draw`] opens with a port plan
    /// (`docs/book/src/07-soundness.md`): `q` over `log_K_ram`
    /// coordinates when a writer is occupied, `γ`, then the virtual read fold.
    /// The address and coefficients share a relation when a writer is present.
    pub fn groups(plan: &RamPortPlan, log_K_ram: usize) -> PhaseGroups {
        let mut phase = PhaseGroups::new(PhaseSite::RamProtect);
        let writer = plan.writers().next().is_some();
        if writer {
            phase.push(GroupKind::Point { len: log_K_ram }, 0);
        }
        phase.push(GroupKind::Linear { len: 1 }, 0);
        let virtual_read = plan.families().iter().any(RamPortFamily::reads_virtually);
        let folds = usize::from(virtual_read);
        phase.push(GroupKind::Linear { len: folds }, usize::from(!writer));
        phase
    }

    /// The output of `read`, with the protection weight `γ C(a_ram)` at its
    /// RAM address point.
    pub fn output<V>(
        self,
        read: &RamReadChecking<F128>,
        claims: ReadClaims<V>,
        points: MemoryReadBatchOutputPoints<F128>,
    ) -> Result<Output<V>, BinaryJoltVerifierError> {
        let ports = read.ports().output_metadata();
        self.output_with(read.a(), ports, claims, points)
    }

    /// [`Self::output`] for a caller done with its relation, which moves the
    /// ports instead of copying them.
    fn output_with<V>(
        mut self,
        log_K_ram: usize,
        ports: RamReadPorts<F128>,
        claims: ReadClaims<V>,
        points: MemoryReadBatchOutputPoints<F128>,
    ) -> Result<Output<V>, BinaryJoltVerifierError> {
        for &coordinate in ram_address(&points, log_K_ram).map_err(term_error)? {
            self.mask.bind_low(coordinate);
        }
        Ok(Output {
            log_K_ram,
            claims,
            points,
            ports,
            protection_weight: self.gamma * self.mask.at_suffix(0),
        })
    }
}

/// Converts batches `router.slots` and `router.cycles` at their verified bit-first, cycle-second points.
/// Rejects inconsistent read points before drawing the public output-check challenge.
pub fn from_upstream<S: BitsCommitmentScheme, T: FieldTranscript<F128>>(
    checked: &CheckedInputs<'_, S>,
    transcript: &mut T,
    vectors: &mut impl VectorChallenges<T>,
    router_slots: &RouterSlotsBatchOutput,
    router_cycles: &RouterCyclesBatchOutput,
) -> Result<Inputs, BinaryJoltVerifierError> {
    let (batch, points) = upstream_batch(checked, transcript, vectors, router_slots, router_cycles)?;
    let cells = ReadInputs::upstream(router_slots, router_cycles);
    let claims = MemoryReadBatchInputClaims {
        registers_read_checking: cells.registers,
        ram_read_checking: RamReadCheckingInputClaims {
            ram_read_value: cells.ram_read_value,
        },
        ram_output_check: batch.ram_output_check.as_ref().map(|_| Default::default()),
    };
    Ok(Inputs {
        batch,
        claims,
        points,
    })
}

/// [`from_upstream`]'s batch and input points, over any value domain.
fn upstream_batch<S: BitsCommitmentScheme, T: FieldTranscript<F128>, V>(
    checked: &CheckedInputs<'_, S>,
    transcript: &mut T,
    vectors: &mut impl VectorChallenges<T>,
    router_slots: &RouterSlotsBatchOutput<V>,
    router_cycles: &RouterCyclesBatchOutput<V>,
) -> Result<
    (
        MemoryReadBatchSumchecks<F128>,
        MemoryReadBatchInputPoints<F128>,
    ),
    BinaryJoltVerifierError,
> {
    let bit = router_slots.x.get(..6).ok_or_else(|| {
        term_error(PointsError::Dimension {
            expected: 6,
            actual: router_slots.x.len(),
        })
    })?;
    record!(fields("p", bit));
    let point = &router_cycles.points.memory.ram_read_value;
    let expected = 6 + checked.log_T();
    if point.len() != expected {
        return Err(term_error(PointsError::Dimension {
            expected,
            actual: point.len(),
        })
        .into());
    }
    for other in [
        &router_cycles.points.variant.rs1_value,
        &router_cycles.points.variant.rs2_value,
        &router_cycles.points.variant.rd_pre_value,
    ] {
        if other != point {
            return Err(VerifierError::StageClaimSumcheckFailed {
                stage: "memory.read".to_owned(),
                reason: "read claims do not share a bit and cycle point".to_owned(),
            }
            .into());
        }
    }
    if point.get(..6) != Some(bit) {
        return Err(VerifierError::StageClaimSumcheckFailed {
            stage: "memory.read".to_owned(),
            reason: "read points differ from the verified router bit point".to_owned(),
        }
        .into());
    }
    let (_, cycle) = point.split_at(6);
    let tau = if checked
        .continuation()
        .is_some_and(|continuation| continuation.has_output())
    {
        None
    } else {
        Some(vectors.draw(transcript, PhaseSite::Output, checked.layout().log_K_ram())?)
    };
    record!(fields("tau.out", tau.as_deref().unwrap_or_default()));
    let mut batch = MemoryReadBatchSumchecks::new_with_output(
        checked.layout(),
        bit.to_vec(),
        cycle.to_vec(),
        Arc::clone(checked.shared_io()),
        tau,
        checked.port_plan().clone(),
    )
    .map_err(term_error)?;
    batch.registers_read_checking = batch
        .registers_read_checking
        .with_pair_reads(router_cycles.reflected.is_some());
    let points = MemoryReadBatchInputPoints {
        registers_read_checking: batch.registers_read_checking.input_points(),
        ram_read_checking: batch.ram_read_checking.input_points(),
        ram_output_check: batch.ram_output_check.as_ref().map(|_| Default::default()),
    };
    Ok((batch, points))
}

pub struct VerifiedRead<V = F128> {
    pub output: Output<V>,
    pub(crate) input_evaluation: Option<PublicInputEvaluation<F128>>,
}

pub fn verify_stream<
    'a,
    B: BitsCommitmentScheme,
    S: Source<'a>,
    T: FieldTranscript<F128>,
    D: StageDomain,
>(
    checked: &CheckedInputs<'_, B>,
    channel: &mut Channel<'a, S, T>,
    phases: &mut StreamPhases,
    router_slots: &RouterSlotsBatchOutput<D::Value>,
    router_cycles: &RouterCyclesBatchOutput<D::Value>,
    cells: ReadInputs<D::Value>,
    domain: &mut D,
) -> Result<VerifiedRead<D::Value>, BinaryJoltVerifierError> {
    let (mut batch, points) = phases.with(
        &mut channel.stream,
        &mut channel.transcript,
        |transcript, vectors| {
            upstream_batch(checked, transcript, vectors, router_slots, router_cycles)
        },
    )?;
    if let Some(output) = &mut batch.ram_output_check {
        output.capture_public_input(&checked.statement().device.inputs);
    }
    let (challenges, protection) = phases.with(
        &mut channel.stream,
        &mut channel.transcript,
        |transcript, vectors| {
            let memory = (router_slots.memory.as_ref()).map(|_| RamMemoryRead {
                fold: F128::zero(),
                target: None,
                words: Vec::new(),
            });
            finish_read::<true, _>(checked, &mut batch, memory, transcript, vectors)
        },
    )?;
    let declared = Prepared::new(&batch, &points, &challenges, cells);
    let Checked {
        outputs: claims,
        points,
        ..
    } = engine::verify(Instance::new(&declared)?, channel, domain)?;
    let read = &mut batch.ram_read_checking;
    let ports = std::mem::take(read.ports_mut());
    Ok(VerifiedRead {
        output: protection.output_with(read.a(), ports, claims, points)?,
        input_evaluation: batch
            .ram_output_check
            .as_mut()
            .and_then(RamOutputCheck::take_public_input_evaluation),
    })
}

/// Read-checking cells over any value domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadClaims<V = F128> {
    pub registers_read_checking: RegistersReadCheckingOutputClaims<V>,
    pub ram_read_checking: RamReadCheckingOutputClaims<V>,
    pub ram_output_check: Option<RamOutputCheckOutputClaims<V>>,
}

impl<V: Clone> ReadClaims<V> {
    /// The output cells in plan order: the natives, then RA, then WA.
    pub fn cells(&self) -> Vec<V> {
        let registers = &self.registers_read_checking;
        let ram = &self.ram_read_checking;
        let pair = [
            &registers.pair,
            &registers.rs1_reflected,
            &registers.rs2_reflected,
            &registers.rd_reflected,
        ];
        [
            &registers.rs1_ra,
            &registers.rs2_ra,
            &registers.rd_wa,
            &registers.registers_val,
        ]
        .into_iter()
        .chain(pair.into_iter().flatten())
        .chain([&ram.ram_ra, &ram.ram_val])
        .chain(self.ram_output_check.iter().map(|output| &output.ram_final))
        .chain(&ram.port_ra)
        .chain(&ram.port_wa)
        .cloned()
        .collect()
    }
}

impl<F: JoltField> From<MemoryReadBatchOutputClaims<F>> for ReadClaims<F> {
    fn from(claims: MemoryReadBatchOutputClaims<F>) -> Self {
        Self {
            registers_read_checking: claims.registers_read_checking,
            ram_read_checking: claims.ram_read_checking,
            ram_output_check: claims.ram_output_check,
        }
    }
}

/// The private input cells of batch `memory.read`: those of batch
/// `router.cycles` and the bridge's `c_mem`.
#[derive(Clone)]
pub struct ReadInputs<V = F128> {
    pub registers: RegistersReadCheckingInputClaims<V>,
    pub ram_read_value: V,
    pub c_mem: Option<V>,
}

impl<V: Clone> ReadInputs<V> {
    /// The router cells of batches `router.slots` and `router.cycles`.
    pub fn upstream(slots: &RouterSlotsBatchOutput<V>, cycles: &RouterCyclesBatchOutput<V>) -> Self {
        let (claims, pair) = (&cycles.claims, cycles.reflected.as_ref());
        Self {
            registers: RegistersReadCheckingInputClaims {
                rs1_value: claims.variant.rs1_value.clone(),
                rs2_value: claims.variant.rs2_value.clone(),
                rd_pre_value: claims.variant.rd_pre_value.clone(),
                rs1_hi_value: pair.map(|[rs1, _, _]| rs1.clone()),
                rs2_hi_value: pair.map(|[_, rs2, _]| rs2.clone()),
                rd_hi_pre_value: pair.map(|[_, _, rd]| rd.clone()),
            },
            ram_read_value: claims.memory.ram_read_value.clone(),
            c_mem: slots.memory.as_ref().map(|memory| memory.target.clone()),
        }
    }
}

impl ReadInputs {

    /// The cells of `claims`, with the `c_mem` installed in `batch`.
    pub fn installed(
        batch: &MemoryReadBatchSumchecks<F128>,
        claims: &MemoryReadBatchInputClaims<F128>,
    ) -> Self {
        let memory = batch.ram_read_checking.ports().memory.as_ref();
        Self {
            registers: claims.registers_read_checking.clone(),
            ram_read_value: claims.ram_read_checking.ram_read_value,
            c_mem: memory.and_then(|memory| memory.target),
        }
    }
}

/// A structured caller's check of its typed claims, run where the hosted
/// expansion checked them: after the rounds, before the terminal check and
/// the output appends.
pub type TypedCheck<'a> = &'a dyn Fn() -> Result<(), BinaryJoltVerifierError>;

/// The declaration of batch `memory.read`: the checked instance and its
/// challenges, with its private input cells.
pub struct Prepared<'a, V = F128> {
    batch: &'a MemoryReadBatchSumchecks<F128>,
    points: &'a MemoryReadBatchInputPoints<F128>,
    challenges: &'a MemoryReadBatchChallenges<F128>,
    inputs: ReadInputs<V>,
    check: Option<TypedCheck<'a>>,
}

impl<'a, V> Prepared<'a, V> {
    pub fn new(
        batch: &'a MemoryReadBatchSumchecks<F128>,
        points: &'a MemoryReadBatchInputPoints<F128>,
        challenges: &'a MemoryReadBatchChallenges<F128>,
        inputs: ReadInputs<V>,
    ) -> Self {
        Self {
            batch,
            points,
            challenges,
            inputs,
            check: None,
        }
    }

    pub fn checking(self, check: TypedCheck<'a>) -> Self {
        Self {
            check: Some(check),
            ..self
        }
    }
}

pub(crate) fn cells_error(stage: &str) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: stage.to_owned(),
        reason: "output cells do not match the plan".to_owned(),
    }
}

impl<V> Prepared<'_, V> {
    /// Splits the output cells, in plan order, into the read claims.
    fn claims<C>(&self, cells: impl IntoIterator<Item = C>) -> Option<ReadClaims<C>> {
        let mut cells = cells.into_iter();
        let mut take = |width: usize| cells.by_ref().take(width).collect::<Vec<_>>();
        let [rs1_ra, rs2_ra, rd_wa, registers_val]: [C; 4] = take(4).try_into().ok()?;
        let [pair, rs1_reflected, rs2_reflected, rd_reflected] =
            if self.batch.registers_read_checking.has_pair_reads() {
                <[C; 4]>::try_from(take(4)).ok()?.map(Some)
            } else {
                [None, None, None, None]
            };
        let [ram_ra, ram_val]: [C; 2] = take(2).try_into().ok()?;
        let ram_output_check = match self.batch.ram_output_check {
            Some(_) => {
                let [ram_final]: [C; 1] = take(1).try_into().ok()?;
                Some(RamOutputCheckOutputClaims { ram_final })
            }
            None => None,
        };
        let ports = self.batch.ram_read_checking.ports().plan().fields(true);
        Some(ReadClaims {
            registers_read_checking: RegistersReadCheckingOutputClaims {
                rs1_ra,
                rs2_ra,
                rd_wa,
                registers_val,
                pair,
                rs1_reflected,
                rs2_reflected,
                rd_reflected,
            },
            ram_read_checking: RamReadCheckingOutputClaims {
                ram_ra,
                ram_val,
                port_ra: take(ports.ra()),
                port_wa: take(ports.read_writers),
            },
            ram_output_check,
        })
    }
}

impl<D: StageDomain> Batch<D> for Prepared<'_, D::Value> {
    const STAGE: &'static str = "memory.read";
    type Inputs = ();
    type Points = MemoryReadBatchOutputPoints<F128>;
    type Outputs = ReadClaims<D::Value>;

    fn prelude(&self) -> Result<BatchPrelude<F128>, BinaryJoltVerifierError> {
        Ok(self.batch.geometry()?)
    }

    fn parts(&self) -> Result<(Part, Part), BinaryJoltVerifierError> {
        let pair = 4 * usize::from(self.batch.registers_read_checking.has_pair_reads());
        let output = usize::from(self.batch.ram_output_check.is_some());
        let ports = self.batch.ram_read_checking.ports().plan().fields(true);
        let nonzero = |widths: Vec<usize>| widths.into_iter().filter(|&width| width > 0);
        let inputs = Part {
            reads: Vec::new(),
            events: vec![(Action::Skip, 2 + output)],
        };
        let outputs = Part {
            reads: nonzero(vec![4, pair, 2, output, ports.ra(), ports.read_writers]).collect(),
            events: nonzero(vec![6 + pair + output, ports.ra(), ports.read_writers])
                .map(|width| (Action::Send, width))
                .collect(),
        };
        Ok((inputs, outputs))
    }

    /// The input claims are derived; `c_mem` enters `PortTargets` privately.
    fn inputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
    ) -> Result<((), Vec<D::Value>), BinaryJoltVerifierError> {
        let domain: &D = wire.domain();
        let (batch, challenges) = (self.batch, self.challenges);
        let registers = &batch.registers_read_checking;
        let mut claims = vec![affine(
            domain,
            &registers.symbolic().input_expression(),
            |id| self.inputs.registers.cell(id),
            &challenges.registers_read_checking,
            |id| registers.derive_input_term(id, &challenges.registers_read_checking),
        )?];
        let read = &batch.ram_read_checking;
        let value = OpeningId::virtual_polynomial(
            VirtualPolynomial::RamReadValue,
            RelationId::RouterCycleMemory,
        );
        claims.push(affine_with(
            domain,
            &read.symbolic().input_expression(),
            |id| (*id == value).then(|| self.inputs.ram_read_value.clone()),
            &challenges.ram_read_checking,
            |id| {
                if *id != DerivedId::RamReadChecking(ReadCheckingDerived::PortTargets) {
                    let term = read.derive_input_term(id, &challenges.ram_read_checking);
                    return term.map(Factor::Public);
                }
                let memory = read.ports().memory.as_ref().zip(self.inputs.c_mem.as_ref());
                Ok(memory.map_or(Factor::Public(F128::zero()), |(memory, c_mem)| {
                    Factor::Private(domain.scale(c_mem, memory.fold))
                }))
            },
        )?);
        if let Some((output, challenges)) = batch
            .ram_output_check
            .as_ref()
            .zip(challenges.ram_output_check.as_ref())
        {
            claims.push(affine(
                domain,
                &output.symbolic().input_expression(),
                |_| None,
                challenges,
                |id| output.derive_input_term(id, challenges),
            )?);
        }
        Ok(((), claims))
    }

    fn points(
        &self,
        native_point: &[F128],
    ) -> Result<MemoryReadBatchOutputPoints<F128>, BinaryJoltVerifierError> {
        Ok(self
            .batch
            .derive_opening_points(native_point, self.points)?)
    }

    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        (): &(),
        _points: &MemoryReadBatchOutputPoints<F128>,
    ) -> Result<ReadClaims<D::Value>, BinaryJoltVerifierError> {
        self.check.map_or(Ok(()), |check| check())?;
        let sent = wire.read_all()?;
        record!(openings(&self.claims(sent.iter().copied()), _points));
        let width = sent.len();
        Ok(self.claims(wire.decode(width)?).ok_or_else(|| cells_error("memory.read"))?)
    }

    fn native_terminal(
        &self,
        claims: &ReadClaims<D::Value>,
        points: &MemoryReadBatchOutputPoints<F128>,
        domain: &mut D,
    ) -> Result<Vec<Sum<D::Value>>, BinaryJoltVerifierError> {
        let (batch, challenges, inputs) = (self.batch, self.challenges, self.points);
        let registers = &batch.registers_read_checking;
        let read = &batch.ram_read_checking;
        let mut terms = vec![
            terminal(
                domain,
                &registers.symbolic().output_expression(),
                |id| cell(&claims.registers_read_checking, id),
                &challenges.registers_read_checking,
                |id| {
                    registers.derive_output_term(
                        id,
                        &inputs.registers_read_checking,
                        &points.registers_read_checking,
                        &challenges.registers_read_checking,
                    )
                },
            )?,
            terminal(
                domain,
                &read.symbolic().output_expression(),
                |id| cell(&claims.ram_read_checking, id),
                &challenges.ram_read_checking,
                |id| {
                    read.derive_output_term(
                        id,
                        &inputs.ram_read_checking,
                        &points.ram_read_checking,
                        &challenges.ram_read_checking,
                    )
                },
            )?,
        ];
        if let (Some(output), Some(values), Some(input), Some(point), Some(challenges)) = (
            &batch.ram_output_check,
            &claims.ram_output_check,
            &inputs.ram_output_check,
            &points.ram_output_check,
            &challenges.ram_output_check,
        ) {
            terms.push(terminal(
                domain,
                &output.symbolic().output_expression(),
                |id| cell(values, id),
                challenges,
                |id| output.derive_output_term(id, input, point, challenges),
            )?);
        }
        for term in &terms {
            domain.record_scalar("claim.output", &term.affine);
        }
        Ok(terms)
    }
}

impl ReadClaims {
    pub fn into_wire(self) -> ReadCheckingValues {
        ReadCheckingValues {
            rs1_ra: self.registers_read_checking.rs1_ra,
            rs2_ra: self.registers_read_checking.rs2_ra,
            rd_wa: self.registers_read_checking.rd_wa,
            registers_val: self.registers_read_checking.registers_val,
            ram_ra: self.ram_read_checking.ram_ra,
            ram_val: self.ram_read_checking.ram_val,
            ram_final: self.ram_output_check.map(|output| output.ram_final),
            pair: self
                .registers_read_checking
                .pair
                .zip(self.registers_read_checking.rs1_reflected)
                .zip(self.registers_read_checking.rs2_reflected)
                .zip(self.registers_read_checking.rd_reflected)
                .map(|(((pair, rs1), rs2), rd)| [pair, rs1, rs2, rd]),
            ports: ReadPortValues {
                ra: self.ram_read_checking.port_ra,
                wa: self.ram_read_checking.port_wa,
            },
        }
    }
    pub fn from_wire(values: &ReadCheckingValues) -> Self {
        let (pair, rs1_reflected, rs2_reflected, rd_reflected) = values
            .pair
            .map_or((None, None, None, None), |[pair, rs1, rs2, rd]| {
                (Some(pair), Some(rs1), Some(rs2), Some(rd))
            });
        Self {
            registers_read_checking: RegistersReadCheckingOutputClaims {
                pair,
                rs1_reflected,
                rs2_reflected,
                rd_reflected,
                rs1_ra: values.rs1_ra,
                rs2_ra: values.rs2_ra,
                rd_wa: values.rd_wa,
                registers_val: values.registers_val,
            },
            ram_read_checking: RamReadCheckingOutputClaims {
                ram_ra: values.ram_ra,
                ram_val: values.ram_val,
                port_ra: values.ports.ra.clone(),
                port_wa: values.ports.wa.clone(),
            },
            ram_output_check: values
                .ram_final
                .map(|ram_final| RamOutputCheckOutputClaims { ram_final }),
        }
    }
}

pub(super) fn term_error(error: PointsError) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: "memory.read".to_owned(),
        reason: error.to_string(),
    }
}

pub(super) fn check_read_points<F>(r_bit: &[F], r_3: &[F]) -> Result<(), PointsError> {
    if r_bit.len() != 6 {
        return Err(PointsError::Dimension {
            expected: 6,
            actual: r_bit.len(),
        });
    }
    if r_3.is_empty() || r_3.len() > usize::from(LOG_T_MAX) {
        return Err(PointsError::Dimension {
            expected: usize::from(LOG_T_MAX),
            actual: r_3.len(),
        });
    }
    Ok(())
}

/// Evaluates `expression` with each distinct derived leaf computed once.
pub(crate) fn evaluate_output<F: JoltField>(
    expression: &FamilyExpr<F>,
    values: &impl OutputClaims<F, OpeningId>,
    challenges: &impl SumcheckChallenges<F, ChallengeId>,
    mut derive: impl FnMut(&DerivedId) -> Result<F, VerifierError>,
) -> Result<F, VerifierError> {
    let mut terms = BTreeMap::new();
    evaluate_with(expression, values, challenges, |id| {
        if let Some(term) = terms.get(id) {
            return Ok(*term);
        }
        let value = derive(id)?;
        let _ = terms.insert(*id, value);
        Ok(value)
    })
}

/// Evaluates `expression`, calling `derive` at every derived leaf. Suits
/// relations whose derived leaves are lookups into precomputed weights.
pub(crate) fn evaluate_with<F: JoltField>(
    expression: &FamilyExpr<F>,
    values: &impl OutputClaims<F, OpeningId>,
    challenges: &impl SumcheckChallenges<F, ChallengeId>,
    derive: impl FnMut(&DerivedId) -> Result<F, VerifierError>,
) -> Result<F, VerifierError> {
    expression.try_evaluate(
        |id| {
            values
                .resolve_output(id)
                .ok_or(VerifierError::MissingOpeningClaim { id: (*id).into() })
        },
        |id| {
            challenges
                .resolve_challenge(id)
                .ok_or(VerifierError::MissingStageClaimChallenge { id: (*id).into() })
        },
        derive,
    )
}
