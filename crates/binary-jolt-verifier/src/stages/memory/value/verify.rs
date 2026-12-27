//! Batch `memory.value` binds the batch `memory.read` values to canonical initial RAM.

use super::{
    MemoryValueBatchChallenges, MemoryValueBatchInputClaims, MemoryValueBatchInputPoints,
    MemoryValueBatchOutputClaims, MemoryValueBatchOutputPoints, MemoryValueBatchSumchecks,
    RamValEvaluationInputClaims, RamValEvaluationOutputClaims, RegistersValEvaluationInputClaims,
    RegistersValEvaluationOutputClaims,
};
use crate::commitment::BitsCommitmentScheme;
use crate::error::BinaryJoltVerifierError;
use crate::points::PointsError;
use crate::program::Program;
use crate::proof::stream::{Channel, Source};
use crate::public::ram_init;
use crate::stages::memory::image::Output as MemoryImageBatchOutput;
use crate::stages::memory::read::verify::Output as MemoryReadBatchOutput;
use crate::stages::router::slots::verify::Output as RouterSlotsBatchOutput;
use crate::domain::{affine, affine_with, cell, terminal, Factor, StageDomain, Sum};
use crate::ids::{DerivedId, OpeningId, RamValEvaluationDerived, RelationId, VirtualPolynomial};
use crate::stages::engine::{self, Batch, Checked, Evidence, Instance, Wire};
use crate::stages::memory::read::verify::{cells_error, TypedCheck};
use crate::stages::wire::Part;
use crate::statement::CheckedInputs;
use binary_jolt_transcript::event::Action;
use jolt_field::{JoltField, Zero, F128};
use jolt_protocol_traits::expr::SymbolicSumcheck;
use jolt_sumcheck::BatchPrelude;
use jolt_transcript::{ClearDomain, FieldTranscript};
use jolt_verifier::stages::relations::ConcreteSumcheck;
use jolt_verifier::VerifierError;

/// Update cells with low-variable-first points, consumed by batches `memory.bytecode` and `reduce.cycles`.
pub struct Output<V = F128> {
    /// Update values read by batches `memory.bytecode` and `reduce.cycles`.
    pub claims: ValueClaims<V>,
    /// Cycle points, prefixed by register/address or bit coordinates where appropriate, read by batches `memory.bytecode` and `reduce.cycles`.
    pub points: MemoryValueBatchOutputPoints<F128>,
}

impl<V> Output<V> {
    /// The low-variable-first cycle point consumed by batches `memory.bytecode` and `reduce.cycles`.
    pub fn r_5(&self) -> &[F128] {
        &self.points.registers_val_evaluation.store
    }
}

/// Evaluations of the transcript-bound snapshot columns at this chunk's RAM point.
#[derive(Clone, Copy, Default)]
pub struct SnapshotEvaluations<V = F128> {
    pub input: Option<V>,
    pub output: Option<V>,
}

/// Genesis may authenticate an advice contribution. The protected `Z` endpoint
/// is reduced on every proof, with the weight batch `memory.read` returns.
#[derive(Clone, Copy, Default)]
pub struct AdvisedRam<V = F128> {
    pub genesis: Option<V>,
}

/// The batch and consumed cells established by `from_upstream` from verified batch `memory.read` points.
pub struct Inputs<V = F128> {
    pub batch: MemoryValueBatchSumchecks<F128>,
    pub claims: ValueInputClaims<V>,
    pub points: MemoryValueBatchInputPoints<F128>,
}

/// The batch's input claims over any value domain.
#[derive(Clone)]
pub struct ValueInputClaims<V = F128> {
    pub registers_val_evaluation: RegistersValEvaluationInputClaims<V>,
    pub ram_val_evaluation: RamValEvaluationInputClaims<V>,
}

impl ValueInputClaims {
    pub fn concrete(&self) -> MemoryValueBatchInputClaims<F128> {
        let Self { registers_val_evaluation, ram_val_evaluation } = self.clone();
        MemoryValueBatchInputClaims { registers_val_evaluation, ram_val_evaluation }
    }
}

/// Checks the upstream points and derives the RAM terms.
/// The evaluator returns the canonical fold of the supplied words at the address and bit points.
pub fn from_upstream<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    router_slots: &RouterSlotsBatchOutput<impl Sized>,
    memory_read: &MemoryReadBatchOutput,
    memory_image: Option<&MemoryImageBatchOutput>,
    snapshots: &SnapshotEvaluations,
    advice: AdvisedRam,
    evaluate_words: impl Fn(
        &CheckedInputs<'_, S>,
        &[(u64, u64)],
        &[F128],
        &[F128],
    ) -> Result<F128, PointsError>,
) -> Result<Inputs, VerifierError> {
    let mut inputs = from_upstream_with_evaluators(
        checked,
        router_slots,
        memory_read,
        memory_image,
        snapshots,
        |checked, a_ram, r_bit| evaluate_words(checked, checked.input_words(), a_ram, r_bit),
        &evaluate_words,
        &ClearDomain,
    )?;
    let ram = &mut inputs.batch.ram_val_evaluation;
    *ram = (ram.clone())
        .with_snapshots(snapshots.input, snapshots.output)
        .with_advice_eval(advice.genesis);
    Ok(inputs)
}

#[expect(
    clippy::too_many_arguments,
    reason = "one argument per upstream claim source and evaluator"
)]
fn from_upstream_with_evaluators<S: BitsCommitmentScheme, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    router_slots: &RouterSlotsBatchOutput<impl Sized>,
    memory_read: &MemoryReadBatchOutput<D::Value>,
    memory_image: Option<&MemoryImageBatchOutput<D::Value>>,
    snapshots: &SnapshotEvaluations<D::Value>,
    evaluate_input: impl FnOnce(&CheckedInputs<'_, S>, &[F128], &[F128]) -> Result<F128, PointsError>,
    evaluate_image: impl FnOnce(
        &CheckedInputs<'_, S>,
        &[(u64, u64)],
        &[F128],
        &[F128],
    ) -> Result<F128, PointsError>,
    domain: &D,
) -> Result<Inputs<D::Value>, VerifierError> {
    let source = &memory_read.points;
    let short_bit = router_slots.x.get(..6).ok_or_else(|| {
        term_error(PointsError::Dimension {
            expected: 6,
            actual: router_slots.x.len(),
        })
    })?;
    let final_point = memory_read.final_point().map_err(term_error)?;
    let final_bit = final_point.get(checked.log_K_ram()..);
    if final_bit != Some(short_bit) {
        return Err(VerifierError::StageClaimSumcheckFailed {
            stage: "memory.value".to_owned(),
            reason: "value points differ from the verified router bit point".to_owned(),
        });
    }
    let mut batch = MemoryValueBatchSumchecks::from_points(
        checked,
        &source.registers_read_checking.registers_val,
        &source.ram_read_checking.ram_val,
        final_point,
        |checked, a_ram, r_bit| match snapshots.input {
            Some(_) => Ok(F128::zero()),
            None => evaluate_input(checked, a_ram, r_bit),
        },
    )?;
    let has_input = checked
        .continuation()
        .is_some_and(|continuation| continuation.has_input());
    let has_output = checked
        .continuation()
        .is_some_and(|continuation| continuation.has_output());
    if snapshots.input.is_some() != has_input || snapshots.output.is_some() != has_output {
        return Err(VerifierError::StageClaimSumcheckFailed {
            stage: "memory.value".to_owned(),
            reason: "snapshot evaluations do not match the continuation role".to_owned(),
        });
    }
    batch.ram_val_evaluation = batch
        .ram_val_evaluation
        .with_snapshot_sources(snapshots.input.is_some(), snapshots.output.is_some())
        .with_protection_weight(memory_read.protection_weight);
    {
        batch.ram_val_evaluation = batch.ram_val_evaluation.with_port_plan(checked.port_plan());
    }
    let ram_initial_image = if has_input {
        if memory_image.is_some() {
            return Err(VerifierError::StageClaimSumcheckFailed {
                stage: "memory.value".to_owned(),
                reason: "continuation input must not also supply a genesis image".to_owned(),
            });
        }
        domain.constant(F128::zero())
    } else {
        match (checked.preprocessing().program(), memory_image) {
            (Program::Committed(_), Some(memory_image)) => {
                memory_image.checked_ram_initial_image(final_point)?
            }
            (Program::Public(program), None) => {
                let (a_ram, r_bit) = final_point
                    .split_at_checked(checked.log_K_ram())
                    .ok_or_else(|| {
                        term_error(PointsError::Dimension {
                            expected: checked.log_K_ram() + 6,
                            actual: final_point.len(),
                        })
                    })?;
                let image = evaluate_image(checked, program.image(), a_ram, r_bit);
                domain.constant(image.map_err(term_error)?)
            }
            (Program::Committed(_), None) | (Program::Public(_), Some(_)) => {
                return Err(VerifierError::StageClaimSumcheckFailed {
                    stage: "memory.value".to_owned(),
                    reason: "image claim source differs from the program mode".to_owned(),
                });
            }
        }
    };
    domain.record_image(&ram_initial_image, final_point);
    let ram_final = match (&snapshots.output, &memory_read.claims.ram_output_check) {
        (Some(_), None) => domain.constant(F128::zero()),
        (None, Some(output)) => output.ram_final.clone(),
        _ => {
            return Err(VerifierError::StageClaimSumcheckFailed {
                stage: "memory.value".to_owned(),
                reason: "final RAM claim source differs from continuation role".to_owned(),
            });
        }
    };
    let claims = &memory_read.claims;
    Ok(Inputs {
        points: batch.input_points(),
        batch,
        claims: ValueInputClaims {
            registers_val_evaluation: RegistersValEvaluationInputClaims {
                registers_val: claims.registers_read_checking.registers_val.clone(),
            },
            ram_val_evaluation: RamValEvaluationInputClaims {
                ram_val: claims.ram_read_checking.ram_val.clone(),
                ram_final,
                ram_initial_image,
            },
        },
    })
}

fn prepared_inputs<S: BitsCommitmentScheme, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    router_slots: &RouterSlotsBatchOutput<impl Sized>,
    memory_read: &MemoryReadBatchOutput<D::Value>,
    memory_image: Option<&MemoryImageBatchOutput<D::Value>>,
    snapshots: &SnapshotEvaluations<D::Value>,
    cached_input: impl FnOnce(&[F128], &[F128]) -> Option<F128>,
    domain: &D,
) -> Result<Inputs<D::Value>, VerifierError> {
    from_upstream_with_evaluators(
        checked,
        router_slots,
        memory_read,
        memory_image,
        snapshots,
        |checked, a_ram, r_bit| {
            // from_points validates both point dimensions before this callback.
            if checked.statement().device.inputs.is_empty() {
                return Ok(F128::zero());
            }
            if let Some(value) = cached_input(a_ram, r_bit) {
                return Ok(value);
            }
            let words = checked.input_words();
            if words.is_empty() {
                return Ok(F128::zero());
            }
            ram_init::evaluate_words(checked, words, a_ram, r_bit)
        },
        ram_init::evaluate_words,
        domain,
    )
}

/// The register and RAM members share the Store and Inc openings on the wire.
#[expect(
    clippy::too_many_arguments,
    reason = "one argument per upstream claim source"
)]
pub fn verify_stream<
    'a,
    B: BitsCommitmentScheme,
    S: Source<'a>,
    T: FieldTranscript<F128>,
    D: StageDomain,
    C: FnOnce(&[F128], &[F128]) -> Option<F128>,
>(
    checked: &CheckedInputs<'_, B>,
    channel: &mut Channel<'a, S, T>,
    router_slots: &RouterSlotsBatchOutput<D::Value>,
    memory_read: &MemoryReadBatchOutput<D::Value>,
    memory_image: Option<&MemoryImageBatchOutput<D::Value>>,
    snapshots: &SnapshotEvaluations<D::Value>,
    advice: AdvisedRam<D::Value>,
    cached_input: C,
    domain: &mut D,
) -> Result<Output<D::Value>, BinaryJoltVerifierError> {
    let inputs = prepared_inputs(
        checked,
        router_slots,
        memory_read,
        memory_image,
        snapshots,
        cached_input,
        domain,
    )?;
    let challenges = inputs
        .batch
        .draw_ordered_challenges(&mut channel.transcript)?;
    record!(ram_val(&challenges.ram_val_evaluation));
    let declared = Prepared::new(&inputs, &challenges, snapshots, advice);
    let Checked {
        outputs: claims,
        points,
        ..
    } = engine::verify(Instance::new(&declared)?, channel, domain)?;
    Ok(Output { claims, points })
}

/// Update cells over any value domain. The RAM member's Store and Inc are
/// copies of the register cells.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueClaims<V = F128> {
    pub registers_val_evaluation: RegistersValEvaluationOutputClaims<V>,
    pub ram_val_evaluation: RamValEvaluationOutputClaims<V>,
}

impl<V: Clone> ValueClaims<V> {
    /// The output cells in plan order, the skipped RAM Store and Inc included.
    pub fn cells(&self) -> Vec<V> {
        let registers = &self.registers_val_evaluation;
        let ram = &self.ram_val_evaluation;
        [&registers.rd_wa, &registers.store, &registers.inc]
            .into_iter()
            .chain([&registers.rd_reflected, &registers.inc_hi].into_iter().flatten())
            .chain([&ram.ram_ra, &ram.store, &ram.inc])
            .chain(&ram.port_wa)
            .cloned()
            .collect()
    }
}

impl<F: JoltField> From<MemoryValueBatchOutputClaims<F>> for ValueClaims<F> {
    fn from(claims: MemoryValueBatchOutputClaims<F>) -> Self {
        Self {
            registers_val_evaluation: claims.registers_val_evaluation,
            ram_val_evaluation: claims.ram_val_evaluation,
        }
    }
}

/// The declaration of batch `memory.value`: the checked instance and its
/// challenges, with the private cells of batches `memory.read` and
/// `memory.image` and the private genesis and snapshot leaves.
pub struct Prepared<'a, V = F128> {
    inputs: &'a Inputs<V>,
    challenges: &'a MemoryValueBatchChallenges<F128>,
    snapshots: SnapshotEvaluations<V>,
    genesis: Option<V>,
    check: Option<TypedCheck<'a>>,
}

impl<'a, V: Clone> Prepared<'a, V> {
    pub fn new(
        inputs: &'a Inputs<V>,
        challenges: &'a MemoryValueBatchChallenges<F128>,
        snapshots: &SnapshotEvaluations<V>,
        advice: AdvisedRam<V>,
    ) -> Self {
        Self {
            inputs,
            challenges,
            snapshots: snapshots.clone(),
            genesis: advice.genesis,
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

impl<V> Prepared<'_, V> {
    /// Splits the output cells, in plan order, into the update claims.
    fn claims<C: Clone>(&self, cells: impl IntoIterator<Item = C>) -> Option<ValueClaims<C>> {
        let mut cells = cells.into_iter();
        let mut take = |width: usize| cells.by_ref().take(width).collect::<Vec<_>>();
        let [rd_wa, store, inc]: [C; 3] = take(3).try_into().ok()?;
        let [rd_reflected, inc_hi] = if self.inputs.batch.registers_val_evaluation.has_pair_writes() {
            <[C; 2]>::try_from(take(2)).ok()?.map(Some)
        } else {
            [None, None]
        };
        let [ram_ra]: [C; 1] = take(1).try_into().ok()?;
        let writers = self.inputs.batch.ram_val_evaluation.ports().fields(false).value_writers;
        Some(ValueClaims {
            ram_val_evaluation: RamValEvaluationOutputClaims {
                ram_ra,
                store: store.clone(),
                inc: inc.clone(),
                port_wa: take(writers),
            },
            registers_val_evaluation: RegistersValEvaluationOutputClaims {
                rd_wa,
                store,
                inc,
                rd_reflected,
                inc_hi,
            },
        })
    }
}

impl<D: StageDomain> Batch<D> for Prepared<'_, D::Value> {
    const STAGE: &'static str = "memory.value";
    type Inputs = ();
    type Points = MemoryValueBatchOutputPoints<F128>;
    type Outputs = ValueClaims<D::Value>;

    fn prelude(&self) -> Result<BatchPrelude<F128>, BinaryJoltVerifierError> {
        Ok(self.inputs.batch.geometry()?)
    }

    fn parts(&self) -> Result<(Part, Part), BinaryJoltVerifierError> {
        let pair = 2 * usize::from(self.inputs.batch.registers_val_evaluation.has_pair_writes());
        let writers = self.inputs.batch.ram_val_evaluation.ports().fields(false).value_writers;
        let mut outputs = Part {
            reads: vec![3, pair, 1, writers],
            events: vec![(Action::Send, 4 + pair), (Action::Skip, 2)],
        };
        outputs.reads.retain(|&width| width > 0);
        if writers > 0 {
            outputs.events.push((Action::Send, writers));
        }
        let inputs = Part {
            reads: Vec::new(),
            events: vec![(Action::Skip, 2)],
        };
        Ok((inputs, outputs))
    }

    /// The input claims are derived; genesis and the snapshots enter them privately.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "the other derived leaves are public"
    )]
    fn inputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
    ) -> Result<((), Vec<D::Value>), BinaryJoltVerifierError> {
        let domain: &D = wire.domain();
        let (batch, challenges) = (&self.inputs.batch, self.challenges);
        let (claims, ram_cells) = (&self.inputs.claims, &self.inputs.claims.ram_val_evaluation);
        let registers = &batch.registers_val_evaluation;
        let registers_val = OpeningId::virtual_polynomial(
            VirtualPolynomial::RegistersVal,
            RelationId::RegistersReadChecking,
        );
        let registers = affine(
            domain,
            &registers.symbolic().input_expression(),
            |id| (*id == registers_val).then(|| claims.registers_val_evaluation.registers_val.clone()),
            &challenges.registers_val_evaluation,
            |id| registers.derive_input_term(id, &challenges.registers_val_evaluation),
        )?;
        let ram = &batch.ram_val_evaluation;
        let cells = [
            (VirtualPolynomial::RamVal, RelationId::RamReadChecking, &ram_cells.ram_val),
            (VirtualPolynomial::RamFinal, RelationId::RamOutputCheck, &ram_cells.ram_final),
            (
                VirtualPolynomial::RamInitialImage,
                RelationId::ImageInitEval,
                &ram_cells.ram_initial_image,
            ),
        ];
        let private = |value: Option<&D::Value>, id: &DerivedId| {
            let value = value.ok_or(VerifierError::MissingStageClaimDerived { id: (*id).into() });
            value.map(|value| Factor::Private(value.clone()))
        };
        let ram = affine_with(
            domain,
            &ram.symbolic().input_expression(),
            |id| {
                cells.iter().find_map(|&(polynomial, relation, value)| {
                    (*id == OpeningId::virtual_polynomial(polynomial, relation))
                        .then(|| value.clone())
                })
            },
            &challenges.ram_val_evaluation,
            |id| match id {
                DerivedId::RamValEvaluation(RamValEvaluationDerived::RamInitialInput) => {
                    let public = ram.ram_initial_input();
                    Ok(match &self.genesis {
                        Some(genesis) => {
                            Factor::Private(domain.add(&domain.constant(public), genesis))
                        }
                        None => Factor::Public(public),
                    })
                }
                DerivedId::RamValEvaluation(RamValEvaluationDerived::RamInitialSnapshot) => {
                    private(self.snapshots.input.as_ref(), id)
                }
                DerivedId::RamValEvaluation(RamValEvaluationDerived::RamFinalSnapshot) => {
                    private(self.snapshots.output.as_ref(), id)
                }
                _ => ram
                    .derive_input_term(id, &challenges.ram_val_evaluation)
                    .map(Factor::Public),
            },
        )?;
        Ok(((), vec![registers, ram]))
    }

    fn points(
        &self,
        native_point: &[F128],
    ) -> Result<MemoryValueBatchOutputPoints<F128>, BinaryJoltVerifierError> {
        let inputs = self.inputs;
        Ok(inputs.batch.derive_opening_points(native_point, &inputs.points)?)
    }

    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        (): &(),
        _points: &MemoryValueBatchOutputPoints<F128>,
    ) -> Result<ValueClaims<D::Value>, BinaryJoltVerifierError> {
        self.check.map_or(Ok(()), |check| check())?;
        let sent = wire.read_all()?;
        record!(openings(&self.claims(sent.iter().copied()), _points));
        let width = sent.len();
        Ok(self.claims(wire.decode(width)?).ok_or_else(|| cells_error("memory.value"))?)
    }

    fn native_terminal(
        &self,
        claims: &ValueClaims<D::Value>,
        points: &MemoryValueBatchOutputPoints<F128>,
        domain: &mut D,
    ) -> Result<Vec<Sum<D::Value>>, BinaryJoltVerifierError> {
        let (batch, challenges, inputs) = (&self.inputs.batch, self.challenges, &self.inputs.points);
        let registers = &batch.registers_val_evaluation;
        let ram = &batch.ram_val_evaluation;
        let terms = vec![
            terminal(
                domain,
                &registers.symbolic().output_expression(),
                |id| cell(&claims.registers_val_evaluation, id),
                &challenges.registers_val_evaluation,
                |id| {
                    registers.derive_output_term(
                        id,
                        &inputs.registers_val_evaluation,
                        &points.registers_val_evaluation,
                        &challenges.registers_val_evaluation,
                    )
                },
            )?,
            terminal(
                domain,
                &ram.symbolic().output_expression(),
                |id| cell(&claims.ram_val_evaluation, id),
                &challenges.ram_val_evaluation,
                |id| {
                    ram.derive_output_term(
                        id,
                        &inputs.ram_val_evaluation,
                        &points.ram_val_evaluation,
                        &challenges.ram_val_evaluation,
                    )
                },
            )?,
        ];
        for term in &terms {
            domain.record_scalar("claim.output", &term.affine);
        }
        Ok(terms)
    }
}

fn term_error(error: PointsError) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: "memory.value".to_owned(),
        reason: error.to_string(),
    }
}
