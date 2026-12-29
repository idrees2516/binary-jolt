//! Batch `reduce.cycles`: the four native members over the trace columns, with the
//! family member hosted in its tail rounds.
use super::bits_reduction::BitsColumnClaim;
use super::bytecode_read_cycle::fold;
use super::{
    BitsReduction, BitsReductionInputClaims, BytecodeReadCycle, BytecodeReadCycleInputClaims,
    ChunkMirror, ChunkMirrorInputClaims, Projected, RamRaProduct, RamRaProductInputClaims,
    ReduceCyclesBatchChallenges, ReduceCyclesBatchInputClaims, ReduceCyclesBatchInputPoints,
    ReduceCyclesBatchOutputPoints, ReduceCyclesBatchSumchecks,
};
use crate::commitment::BitsCommitmentScheme;
use crate::domain::{
    affine_with, cell, clear_ref, terminal, terminal_with, Factor, StageDomain,
    Sum,
};
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
use crate::grinding::RoundBatch;
use crate::ids::{BitsReductionDerived, BytecodeCycleDerived, CycleWeight, DerivedId, OpeningId};
use crate::proof::stream::ProofChannel;
use crate::stages::engine::{self, Batch, Checked, Evidence, Hosted, Instance, Members, Wire};
use crate::stages::memory::bytecode::{BytecodeFolds, Output as MemoryBytecodeBatchOutput};
use crate::stages::memory::read::Output as MemoryReadBatchOutput;
use crate::stages::memory::value::Output as MemoryValueBatchOutput;
use crate::stages::reduce::cycles::family::{Deferred, FamilyClaims, FamilyMember, FAMILY_DEGREE};
use crate::stages::router::cycles::Output as RouterCyclesBatchOutput;
use crate::stages::router::slots::Output as RouterSlotsBatchOutput;
use crate::stages::wire::Part;
use crate::statement::CheckedInputs;
#[cfg(feature = "test-utils")]
use crate::test_utils::transcript_inventory::record_family_claim_count;
use binary_jolt_transcript::event::Action;
use jolt_field::{One, Zero, F128};
use jolt_protocol_traits::claims::InputClaims;
use jolt_protocol_traits::expr::SymbolicSumcheck;
use jolt_sumcheck::BatchPrelude;
#[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
use jolt_transcript::ClearDomain;
use jolt_transcript::{ClaimDomain, FieldTranscript};
use jolt_verifier::stages::relations::ConcreteSumcheck;
use jolt_verifier::VerifierError;
use std::sync::Arc;

/// The terminal cycle point consumed by the shared commitment opening.
pub struct Output {
    /// Low-variable-first cycle coordinates shared by all column evaluations.
    pub point: Vec<F128>,
}

/// Terminal members and the nine consumed cells at their earlier points.
pub struct Inputs<V = F128> {
    pub batch: ReduceCyclesBatchSumchecks<F128>,
    pub claims: CyclesClaims<V>,
    pub points: ReduceCyclesBatchInputPoints<F128>,
}

/// The batch's input claims over any value domain.
#[derive(Clone)]
pub struct CyclesClaims<V = F128> {
    pub bytecode_read_cycle: BytecodeReadCycleInputClaims<V>,
    pub ram_ra_product: RamRaProductInputClaims<V>,
    pub bits_reduction: BitsReductionInputClaims<V>,
    pub chunk_mirror: ChunkMirrorInputClaims<V>,
    /// The straddle columns' values, in `BitsReduction`'s straddle order.
    pub straddle: Vec<V>,
    /// Sent bytecode folds that the domain holds as values. Their relation
    /// coefficients are then one; otherwise the relation holds the folds.
    pub bytecode_folds: Option<[V; 5]>,
    /// A zero-knowledge row's stall term of the router fold, which the domain
    /// holds as a value beside the public folds.
    pub stall: Option<V>,
}

impl<V> CyclesClaims<V> {
    /// Each present consumed cell with its opening id, in the claims types' field order.
    fn cells(&self) -> Vec<(OpeningId, &V)> {
        let (ram, bits) = (&self.ram_ra_product, &self.bits_reduction);
        let present = |cell: &Option<V>| cell.as_ref().map(|_| F128::zero());
        let bits_ids = BitsReductionInputClaims {
            inc_link: present(&bits.inc_link),
            bridge: present(&bits.bridge),
            ..Default::default()
        };
        let ids = [
            BytecodeReadCycleInputClaims::<F128>::default().canonical_order(),
            RamRaProductInputClaims::<F128>::default().canonical_order(),
            bits_ids.canonical_order(),
        ];
        let values = [
            &self.bytecode_read_cycle.address_claim,
            &ram.ram_ra_read,
            &ram.ram_ra_val,
            &bits.variant_bits,
            &bits.pos_ra_0,
            &bits.pos_ra_1,
            &bits.should_branch,
            &bits.inc,
        ];
        let values = values.into_iter().chain(&bits.inc_link).chain(&bits.bridge);
        ids.into_iter().flatten().zip(values).collect()
    }
}

impl From<ReduceCyclesBatchInputClaims<F128>> for CyclesClaims {
    fn from(claims: ReduceCyclesBatchInputClaims<F128>) -> Self {
        Self {
            bytecode_read_cycle: claims.bytecode_read_cycle,
            ram_ra_product: claims.ram_ra_product,
            bits_reduction: claims.bits_reduction,
            chunk_mirror: claims.chunk_mirror,
            straddle: Vec::new(),
            bytecode_folds: None,
            stall: None,
        }
    }
}

impl CyclesClaims {
    pub fn concrete(&self) -> ReduceCyclesBatchInputClaims<F128> {
        ReduceCyclesBatchInputClaims {
            bytecode_read_cycle: self.bytecode_read_cycle.clone(),
            ram_ra_product: self.ram_ra_product.clone(),
            bits_reduction: self.bits_reduction.clone(),
            chunk_mirror: self.chunk_mirror.clone(),
        }
    }
}

impl<V> Inputs<V> {
    /// Adds a BitZ bridge's column reads to `BitsReduction`.
    #[must_use]
    pub fn with_bridge(mut self, claim: Option<BitsColumnClaim<F128, V>>) -> Self {
        if let Some(BitsColumnClaim { support, value }) = claim {
            self.batch.bits_reduction = self.batch.bits_reduction.with_bridge(support);
            self.points.bits_reduction.bridge = Some(self.batch.bits_reduction.r_3().to_vec());
            self.claims.bits_reduction.bridge = Some(value);
        }
        self
    }
}

/// The hosted group of `reduce.cycles`, from public data: the family member's
/// rounds, present when the statement has live records.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReductionShape {
    pub family: Option<Vec<usize>>,
}

impl ReductionShape {
    /// The shape with a family member hosted over `log_T` cycles.
    pub fn hosted(log_T: usize) -> Self {
        Self {
            family: Some(vec![FAMILY_DEGREE; log_T]),
        }
    }

    /// Checks the gate against the statement's hosting.
    pub fn new<S: BitsCommitmentScheme>(
        checked: &CheckedInputs<'_, S>,
    ) -> Result<Self, BinaryJoltVerifierError> {
        let shape = if checked.families().has_live_records() {
            Self::hosted(checked.log_T())
        } else {
            Self::default()
        };
        let hosting = checked.hosting()?;
        if !hosting.members(RoundBatch::Reduction).eq(shape.family.as_deref()) {
            return Err(ProofDecodeError::ProofShape.into());
        }
        Ok(shape)
    }
}

/// Converts the five earlier outputs it reads to the terminal relations and their consumed cells.
/// Member constructors establish matching cycle dimensions and bounded chunk and short points.
pub fn from_upstream<S: BitsCommitmentScheme, V: Clone + 'static>(
    checked: &CheckedInputs<'_, S>,
    router_slots: &RouterSlotsBatchOutput<V>,
    router_cycles: &RouterCyclesBatchOutput<V>,
    memory_read: &MemoryReadBatchOutput<V>,
    memory_value: &MemoryValueBatchOutput<V>,
    memory_bytecode: &MemoryBytecodeBatchOutput<V>,
) -> Result<Inputs<V>, BinaryJoltVerifierError> {
    let fail = BytecodeReadCycle::<F128>::term_error;
    let r_3 = Arc::new(router_cycles.r_3().to_vec());
    let r_4 = Arc::new(memory_read.r_4().map_err(fail)?.to_vec());
    let r_5 = Arc::new(memory_value.r_5().to_vec());
    let (mut folds, bytecode_folds, mut stall) = match &memory_bytecode.bytecode_folds {
        BytecodeFolds::Public { folds, router } => (*folds, None, router.clone()),
        BytecodeFolds::Sent(folds) => match clear_ref::<_, [F128; 5]>(folds, "bytecode folds") {
            Ok(folds) => (*folds, None, None),
            Err(_) => ([F128::one(); 5], Some(folds.clone()), None),
        },
    };
    if let (Some(Ok(term)), [router, ..]) = (stall.as_ref().map(|t| clear_ref::<_, F128>(t, "")), &mut folds) {
        *router += *term;
        stall = None;
    }
    let bytecode_read_cycle = BytecodeReadCycle::new_shared(
        checked.layout(),
        folds,
        memory_bytecode
            .points
            .bytecode_read_address
            .address_claim
            .clone(),
        Arc::clone(&r_3),
        Arc::clone(&r_4),
        Arc::clone(&r_5),
    )
    .map_err(fail)?;
    let chunk_mirror = ChunkMirror::new_shared(
        checked.layout(),
        &memory_bytecode.points.bytecode_read_address.address_claim,
        memory_read.a_ram().map_err(fail)?,
        &router_slots.x,
        Arc::clone(&r_3),
    )
    .map_err(fail)?;
    let ram_ra_product = RamRaProduct::new_shared(
        checked.layout(),
        memory_read.a_ram().map_err(fail)?.to_vec(),
        r_4,
        Arc::clone(&r_5),
    )
    .map_err(fail)?;
    let bits_reduction =
        BitsReduction::new_shared(checked.layout(), r_3, r_5, router_slots.x.clone())
            .map_err(fail)?;
    let (bits_reduction, straddle) = if let Some((_, values)) = &router_cycles.straddle {
        let r_bit = router_slots
            .x
            .get(..6)
            .ok_or(ProofDecodeError::ProofShape)?;
        let columns = values.column_claims(checked.layout(), r_bit)?;
        let (supports, straddle): (_, Vec<_>) =
            columns.into_iter().map(|c| (c.support, c.value)).unzip();
        let clear = clear_ref::<_, Vec<F128>>(&straddle, "").ok().cloned();
        (bits_reduction.with_straddle(supports, clear), straddle)
    } else {
        (bits_reduction, Vec::new())
    };
    let inc_link = (router_cycles.claims.memory.inc.clone())
        .or_else(|| router_cycles.port_inc_link.clone());
    let bits_reduction = if inc_link.is_some() {
        bits_reduction.with_inc_link()
    } else {
        bits_reduction
    };
    let points = ReduceCyclesBatchInputPoints {
        bytecode_read_cycle: bytecode_read_cycle.input_points(),
        ram_ra_product: ram_ra_product.input_points(),
        bits_reduction: bits_reduction.input_points(),
        chunk_mirror: chunk_mirror.input_points(),
    };
    let cycles = &router_cycles.claims;
    let claims = CyclesClaims {
        bytecode_read_cycle: BytecodeReadCycleInputClaims {
            address_claim: memory_bytecode.claims.address_claim.clone(),
        },
        ram_ra_product: RamRaProductInputClaims {
            ram_ra_read: memory_read.claims.ram_read_checking.ram_ra.clone(),
            ram_ra_val: memory_value.claims.ram_val_evaluation.ram_ra.clone(),
        },
        bits_reduction: BitsReductionInputClaims {
            variant_bits: cycles.variant.variant_bits.clone(),
            pos_ra_0: cycles.shift.pos_ra_0.clone(),
            pos_ra_1: cycles.shift.pos_ra_1.clone(),
            should_branch: cycles.branch.should_branch.clone(),
            inc: memory_value.claims.registers_val_evaluation.inc.clone(),
            inc_link,
            bridge: None,
        },
        chunk_mirror: ChunkMirrorInputClaims::new(),
        straddle,
        bytecode_folds,
        stall,
    };
    Ok(Inputs {
        batch: ReduceCyclesBatchSumchecks {
            bytecode_read_cycle,
            ram_ra_product,
            bits_reduction,
            chunk_mirror,
        },
        claims,
        points,
    })
}


type Drawn<V> = Option<(ReduceCyclesBatchChallenges<F128>, FamilyMember<V>)>;

fn draw_family<S: BitsCommitmentScheme, T: FieldTranscript<F128>, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    batch: &ReduceCyclesBatchSumchecks<F128>,
    transcript: &mut T,
    families: impl FnOnce(&mut T, &D) -> Result<Option<FamilyClaims<D::Value>>, BinaryJoltVerifierError>,
    domain: &D,
) -> Result<Drawn<D::Value>, BinaryJoltVerifierError> {
    if !checked.families().has_live_records() {
        return Ok(None);
    }
    let family_claims = families(transcript, domain)?;
    let challenges = batch.draw_challenges(transcript)?;
    #[cfg(feature = "test-utils")]
    if let Some(claims) = &family_claims {
        record_family_claim_count(claims.len());
    }
    let member = FamilyMember::draw_admitted::<D, _>(
        family_claims.ok_or(BinaryJoltVerifierError::ProofShape(
            ProofDecodeError::ProofShape,
        ))?,
        checked.family_terminal.as_deref(),
        (
            checked.log_T(),
            checked.families().placement().log_committed_sheets(),
            checked.layout().log_sheets(),
        ),
        transcript,
    )?;
    Ok(Some((challenges, member)))
}

#[expect(
    clippy::too_many_arguments,
    reason = "the terminal batch consumes five earlier outputs and the family claims"
)]
pub(crate) fn verify_stream<S: BitsCommitmentScheme, T: FieldTranscript<F128>, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    channel: &mut ProofChannel<'_, T>,
    router_slots: &RouterSlotsBatchOutput<D::Value>,
    router_cycles: &RouterCyclesBatchOutput<D::Value>,
    memory_read: &MemoryReadBatchOutput<D::Value>,
    memory_value: &MemoryValueBatchOutput<D::Value>,
    memory_bytecode: &MemoryBytecodeBatchOutput<D::Value>,
    bridge: Option<BitsColumnClaim<F128, D::Value>>,
    families: impl FnOnce(&mut T, &D) -> Result<Option<FamilyClaims<D::Value>>, BinaryJoltVerifierError>,
    domain: &mut D,
) -> Result<Reduced<D::Value>, BinaryJoltVerifierError> {
    let inputs = from_upstream(
        checked,
        router_slots,
        router_cycles,
        memory_read,
        memory_value,
        memory_bytecode,
    )?;
    verify_in(checked, channel, inputs.with_bridge(bridge), families, domain)
}

/// What the batch leaves: the opening point, every output point, the family's deferred terminal
/// under growth, and the trace column vector.
pub struct Reduced<V> {
    pub output: Output,
    pub points: ReduceCyclesBatchOutputPoints<F128>,
    pub deferred: Option<Deferred<V>>,
    pub columns: Vec<V>,
}

/// Verifies the batch from its prepared inputs over any evidence: the family
/// and native draws, then the engine, then the family's closure checks.
pub fn verify_in<S: BitsCommitmentScheme, D: StageDomain, E: Evidence<D>>(
    checked: &CheckedInputs<'_, S>,
    evidence: &mut E,
    inputs: Inputs<D::Value>,
    families: impl FnOnce(
        &mut E::Transcript,
        &D,
    ) -> Result<Option<FamilyClaims<D::Value>>, BinaryJoltVerifierError>,
    domain: &mut D,
) -> Result<Reduced<D::Value>, BinaryJoltVerifierError> {
    let shape = ReductionShape::new(checked)?;
    let drawn = draw_family(checked, &inputs.batch, evidence.transcript(), families, domain)?;
    let (challenges, member) = match drawn {
        Some((challenges, member)) => (challenges, Some(member)),
        None => (inputs.batch.draw_challenges(evidence.transcript())?, None),
    };
    record!(reduce(&challenges));
    verify_drawn(&shape, evidence, inputs, &challenges, member, domain)
}

/// [`verify_in`] after the draws, from the batch challenges and the drawn
/// family member.
pub fn verify_drawn<D: StageDomain, E: Evidence<D>>(
    shape: &ReductionShape,
    evidence: &mut E,
    inputs: Inputs<D::Value>,
    challenges: &ReduceCyclesBatchChallenges<F128>,
    family: Option<FamilyMember<D::Value>>,
    domain: &mut D,
) -> Result<Reduced<D::Value>, BinaryJoltVerifierError> {
    let shape_error = || BinaryJoltVerifierError::ProofShape(ProofDecodeError::ProofShape);
    let host = match (&family, shape.family.as_deref()) {
        (Some(member), Some(degrees)) if member.degrees() == degrees => {
            Some(FamilyHost { member, degrees })
        }
        (None, None) => None,
        _ => return Err(shape_error()),
    };
    let declared = Prepared {
        inputs: &inputs,
        challenges,
        family: host,
    };
    let Checked {
        outputs,
        points,
        endpoints,
        ..
    } = engine::verify(Instance::new(&declared)?, evidence, domain)?;
    let point = (points.bits_reduction.columns.first().cloned()).ok_or_else(shape_error)?;
    let deferred = match (family, <[_; 1]>::try_from(endpoints)) {
        (Some(member), Ok([endpoint])) => member.defer(endpoint)?,
        (None, Err(endpoints)) if endpoints.is_empty() => None,
        _ => return Err(shape_error()),
    };
    Ok(Reduced {
        output: Output { point },
        points,
        deferred,
        columns: outputs.bits_reduction.columns,
    })
}

/// The declaration of batch `reduce.cycles`: the prepared members, their
/// challenges and the drawn family member with its rounds.
struct Prepared<'a, V> {
    inputs: &'a Inputs<V>,
    challenges: &'a ReduceCyclesBatchChallenges<F128>,
    family: Option<FamilyHost<'a, V>>,
}

/// The family member over the batch's column vector. Under growth its
/// terminal reads columns outside the trace, and it defers to `open.columns`.
struct FamilyHost<'a, V> {
    member: &'a FamilyMember<V>,
    degrees: &'a [usize],
}

impl<D: StageDomain> Hosted<D, (), Projected<D::Value>> for FamilyHost<'_, D::Value> {
    fn degrees(&self) -> &[usize] {
        self.degrees
    }

    /// `v = Σ_i γ_i v_i`.
    fn input(&self, (): &(), domain: &mut D) -> Result<D::Value, BinaryJoltVerifierError> {
        Ok(weighted(domain, self.member.input_terms()))
    }

    fn terminal(
        &self,
        outputs: &Projected<D::Value>,
        point: &[F128],
        domain: &mut D,
    ) -> Result<Option<Sum<D::Value>>, BinaryJoltVerifierError> {
        if self.member.defers_columns() {
            return Ok(None);
        }
        let columns = &outputs.bits_reduction.columns;
        let terminal = self.member.trace_terminal_in(domain, point, columns);
        terminal.map(|value| Some(Sum::new(value)))
    }
}

impl<D: StageDomain> Batch<D> for Prepared<'_, D::Value> {
    const STAGE: &'static str = "reduce.cycles";
    type Inputs = ();
    type Points = ReduceCyclesBatchOutputPoints<F128>;
    type Outputs = Projected<D::Value>;

    fn prelude(&self) -> Result<BatchPrelude<F128>, BinaryJoltVerifierError> {
        Ok(self.inputs.batch.geometry()?)
    }

    fn parts(&self) -> Result<(Part, Part), BinaryJoltVerifierError> {
        Ok(parts(self.inputs.batch.bits_reduction.columns(), self.family.is_some()))
    }

    fn hosted(&self) -> Result<Members<'_, Self, D>, BinaryJoltVerifierError> {
        let host = self.family.as_ref().map(|host| -> Box<dyn Hosted<D, (), _>> {
            let (member, degrees) = (host.member, host.degrees);
            Box::new(FamilyHost { member, degrees })
        });
        Ok(host.into_iter().collect())
    }

    /// The input claims are derived; the straddle value enters `BitsReduction` privately.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "the other derived leaves are public"
    )]
    fn inputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
    ) -> Result<((), Vec<D::Value>), BinaryJoltVerifierError> {
        let domain: &D = wire.domain();
        let (batch, claims, challenges) = (&self.inputs.batch, &self.inputs.claims, self.challenges);
        let bytecode = &batch.bytecode_read_cycle;
        let ram = &batch.ram_ra_product;
        let bits = &batch.bits_reduction;
        let mirror = &batch.chunk_mirror;
        let public = |value: Result<F128, VerifierError>| value.map(Factor::Public);
        let cells = claims.cells();
        let opening = |id: &OpeningId| {
            let found = cells.iter().find(|(cell, _)| cell == id);
            found.map(|&(_, value)| value.clone())
        };
        let values = vec![
            affine_with(
                domain,
                &bytecode.symbolic().input_expression(),
                opening,
                &challenges.bytecode_read_cycle,
                |id| public(bytecode.derive_input_term(id, &challenges.bytecode_read_cycle)),
            )?,
            affine_with(
                domain,
                &ram.symbolic().input_expression(),
                opening,
                &challenges.ram_ra_product,
                |id| public(ram.derive_input_term(id, &challenges.ram_ra_product)),
            )?,
            affine_with(
                domain,
                &bits.symbolic().input_expression(),
                opening,
                &challenges.bits_reduction,
                |id| match id {
                    DerivedId::BitsReduction(BitsReductionDerived::StraddleColumns) => {
                        let drawn = &challenges.bits_reduction;
                        let coefficients = &drawn.straddle_coefficients;
                        if drawn.straddle.is_none() || coefficients.len() != claims.straddle.len() {
                            return Err(VerifierError::MissingStageClaimDerived { id: (*id).into() });
                        }
                        let terms = coefficients.iter().copied().zip(&claims.straddle);
                        Ok(Factor::Private(weighted(domain, terms)))
                    }
                    _ => public(bits.derive_input_term(id, &challenges.bits_reduction)),
                },
            )?,
            affine_with(
                domain,
                &mirror.symbolic().input_expression(),
                opening,
                &challenges.chunk_mirror,
                |id| public(mirror.derive_input_term(id, &challenges.chunk_mirror)),
            )?,
        ];
        Ok(((), values))
    }

    fn points(
        &self,
        native_point: &[F128],
    ) -> Result<ReduceCyclesBatchOutputPoints<F128>, BinaryJoltVerifierError> {
        let inputs = self.inputs;
        Ok(inputs.batch.derive_opening_points(native_point, &inputs.points)?)
    }

    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        (): &(),
        _points: &ReduceCyclesBatchOutputPoints<F128>,
    ) -> Result<Projected<D::Value>, BinaryJoltVerifierError> {
        let sent = wire.read_all()?;
        let width = sent.len();
        record!(openings(&self.inputs.batch.project(&ClearDomain, sent.to_vec()).ok(), _points));
        let columns = wire.decode(width)?;
        Ok(self.inputs.batch.project(wire.domain(), columns)?)
    }

    fn native_terminal(
        &self,
        outputs: &Projected<D::Value>,
        points: &ReduceCyclesBatchOutputPoints<F128>,
        domain: &mut D,
    ) -> Result<Vec<Sum<D::Value>>, BinaryJoltVerifierError> {
        let (batch, challenges, inputs) = (&self.inputs.batch, self.challenges, &self.inputs.points);
        let bytecode = &batch.bytecode_read_cycle;
        let ram = &batch.ram_ra_product;
        let mirror = &batch.chunk_mirror;
        let folds = self.inputs.claims.bytecode_folds.as_ref();
        let router = DerivedId::BytecodeReadCycle(BytecodeCycleDerived::BytecodeFold(CycleWeight::Router));
        let derive = |id: &DerivedId| {
            bytecode.derive_output_term(
                id,
                &inputs.bytecode_read_cycle,
                &points.bytecode_read_cycle,
                &challenges.bytecode_read_cycle,
            )
        };
        let stall = (self.inputs.claims.stall.as_ref())
            .map(|stall| Ok::<_, VerifierError>(domain.add(&domain.constant(derive(&router)?), stall)))
            .transpose()?;
        let terms = vec![
            terminal_with(
                domain,
                &bytecode.symbolic().output_expression(),
                |id| cell(&outputs.bytecode_read_cycle, id),
                &challenges.bytecode_read_cycle,
                |id| match (id, folds) {
                    (
                        DerivedId::BytecodeReadCycle(BytecodeCycleDerived::BytecodeFold(weight)),
                        Some(folds),
                    ) => Ok(Factor::Private(fold(folds, *weight).clone())),
                    (id, _) => match stall.as_ref().filter(|_| *id == router) {
                        Some(stall) => Ok(Factor::Private(stall.clone())),
                        None => derive(id).map(Factor::Public),
                    },
                },
            )?,
            terminal(
                domain,
                &ram.symbolic().output_expression(),
                |id| cell(&outputs.ram_ra_product, id),
                &challenges.ram_ra_product,
                |id| {
                    ram.derive_output_term(
                        id,
                        &inputs.ram_ra_product,
                        &points.ram_ra_product,
                        &challenges.ram_ra_product,
                    )
                },
            )?,
            Sum::new(batch.bits_reduction.terminal_in(
                domain,
                &outputs.bits_reduction,
                &points.bits_reduction,
                &challenges.bits_reduction,
            )?),
            terminal(
                domain,
                &mirror.symbolic().output_expression(),
                |id| cell(&outputs.chunk_mirror, id),
                &challenges.chunk_mirror,
                |id| {
                    mirror.derive_output_term(
                        id,
                        &inputs.chunk_mirror,
                        &points.chunk_mirror,
                        &challenges.chunk_mirror,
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

/// `Σ_k c_k·v_k`, scaled and added in the domain.
fn weighted<'v, D: ClaimDomain<F128>>(
    domain: &D,
    terms: impl IntoIterator<Item = (F128, &'v D::Value)>,
) -> D::Value
where
    D::Value: 'v,
{
    let zero = domain.constant(F128::zero());
    terms.into_iter().fold(zero, |sum, (c, v)| domain.add(&sum, &domain.scale(v, c)))
}

/// The batch's parts: four derived native inputs and the family's, then the
/// column vector, sent once.
pub fn parts(columns: usize, family: bool) -> (Part, Part) {
    let mut events = vec![(Action::Skip, 4)];
    if family {
        events.push((Action::Skip, 1));
    }
    let inputs = Part {
        reads: Vec::new(),
        events,
    };
    let outputs = Part {
        reads: vec![columns],
        events: vec![(Action::Send, columns)],
    };
    (inputs, outputs)
}
