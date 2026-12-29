//! Verifies the address batch and computes the five public folds for batch `reduce.cycles`.

use super::{
    BytecodeReadAddress, BytecodeReadAddressInputClaims, BytecodeReadAddressOutputClaims,
    BytecodeReadPoints, MemoryBytecodeBatchChallenges, MemoryBytecodeBatchInputClaims,
    MemoryBytecodeBatchInputPoints, MemoryBytecodeBatchOutputClaims,
    MemoryBytecodeBatchOutputPoints, MemoryBytecodeBatchSumchecks,
};
use crate::bitz::bigint::BigintClassPlacement;
use crate::bitz::bridge::bigint_record::BigintRecordReduction;
use crate::bitz::bridge::certificate::PointerCertificate;
use crate::bitz::bridge::coverage::RecordReduction as IntegerReduction;
use crate::bitz::bridge::records::RecordRelation;
use crate::claims::bytecode_read::FamilyOccupancy;
use crate::commitment::{BitsCommitmentScheme, Face, FaceClaim};
use crate::continuation::Continuation;
use crate::domain::{clear_ref, StageDomain, Sum, TraceRead};
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
use crate::grinding::RoundBatch;
use crate::hosting::{bigint_record_bits, Hosting};
use crate::points::PointsError;
use crate::program::Program;
use crate::proof::stream::{Channel, Source};
use crate::public::bytecode::{packed_bytecode_columns, BytecodeView, HaltSuccessor};
use crate::stages::engine::{self, Batch, Endpoint, Evidence, Hosted, Instance, Members, Wire};
use crate::stages::link::binary::gf::RecordReduction as ProductReduction;
use crate::stages::link::binary::{self, BinaryRecordShape};
use crate::stages::link::keccak_port::link::{LinkMember, LinkOutput, LINK_MEMBER_COUNT};
use crate::stages::link::keccak_port::KeccakPortShape;
use crate::stages::link::record::RecordRelation as Relation;
use crate::stages::memory::read::Output as MemoryReadBatchOutput;
use crate::stages::memory::value::Output as MemoryValueBatchOutput;
use crate::stages::reduce::ports::PortFamilies;
use crate::stages::router::cycles::Output as RouterCyclesBatchOutput;
use crate::stages::router::slots::Output as RouterSlotsBatchOutput;
use crate::stages::wire::Part;
use crate::statement::{check_final_pc, CheckedInputs, FamilyDescriptor};
use crate::transcript::{absorb_send, absorb_tag, static_columns};
use binary_jolt_arith::integer::placement::RecordPlacement;
use binary_jolt_arith::keccak::KeccakPartition;
use binary_jolt_arith::{Grid, SHEET_COLUMNS};
use binary_jolt_transcript::event::{Action, Encoding, EventId, Message};
use jolt_field::{One, Zero, F128};
use jolt_sumcheck::BatchPrelude;
use jolt_transcript::{ClaimDomain, ClearDomain, FieldTranscript};
use jolt_verifier::VerifierError;
use std::borrow::Cow;

/// Verified address cells consumed by batch `reduce.cycles` at a low-variable-first bytecode point.
pub struct Output<V = F128> {
    /// The address claim consumed by batch `reduce.cycles`.
    pub claims: BytecodeReadAddressOutputClaims<V>,
    /// The bytecode address point consumed by batch `reduce.cycles`.
    pub points: MemoryBytecodeBatchOutputPoints<F128>,
    /// The bytecode folds in cycle-weight order, consumed by batch `reduce.cycles`.
    pub bytecode_folds: BytecodeFolds<V>,
    /// The static column point of a committed program's bytecode face.
    pub column_point: Option<Vec<F128>>,
}

/// The five bytecode folds: coefficients of a public program's rows, with a
/// zero-knowledge row's private stall term `ω·E(h, r)` added to the router fold,
/// or domain values, the affine folds of a committed program's sent columns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BytecodeFolds<V> {
    Public { folds: [F128; 5], router: Option<V> },
    Sent([V; 5]),
}

impl<V: Clone> BytecodeFolds<V> {
    /// The folds as domain values.
    pub fn values(&self, domain: &impl ClaimDomain<F128, Value = V>) -> [V; 5] {
        match self {
            Self::Public { folds, router } => {
                let mut values = folds.map(|fold| domain.constant(fold));
                if let ([first, ..], Some(router)) = (&mut values, router) {
                    *first = domain.add(first, router);
                }
                values
            }
            Self::Sent(folds) => folds.clone(),
        }
    }
}

impl<V> Output<V> {
    /// Borrows a committed program's checked bytecode face for the joint opening request.
    pub fn face_claim(&self) -> Option<FaceClaim<'_, V>> {
        self.column_point.as_ref().map(|column_point| FaceClaim {
            row_point: &self.points.bytecode_read_address.address_claim,
            column_point,
            columns: &self.claims.columns,
        })
    }
}

/// Concrete address member and consumed cells at their earlier low-variable-first points.
pub struct Inputs {
    pub batch: MemoryBytecodeBatchSumchecks<F128>,
    pub claims: MemoryBytecodeBatchInputClaims<F128>,
    pub points: MemoryBytecodeBatchInputPoints<F128>,
}

/// The bytecode batch's input claims in a claim domain, at the points of [`Inputs`].
pub struct AddressInputs<'a, V> {
    pub batch: &'a MemoryBytecodeBatchSumchecks<F128>,
    pub claims: &'a BytecodeReadAddressInputClaims<V>,
    pub points: &'a MemoryBytecodeBatchInputPoints<F128>,
    pub straddle: Option<&'a V>,
    /// A zero-knowledge row's endpoint lanes, which carry the private final PC.
    pub endpoint: Option<&'a HaltEndpoint<V>>,
}

impl<V> Clone for AddressInputs<'_, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<V> Copy for AddressInputs<'_, V> {}

/// Bigint's lane evaluation at the router cycle point and its tag when it owns the wire.
#[derive(Clone, Copy)]
pub struct BigintLaneClaims {
    pub lane: F128,
    pub owned_tag: Option<F128>,
}

/// Converts the upstream outputs and optional bigint lane claims into checked bytecode inputs.
/// A zero-knowledge row's endpoint term takes the prover's own final PC.
pub fn from_upstream<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    router_slots: &RouterSlotsBatchOutput,
    router_cycles: &RouterCyclesBatchOutput,
    memory_read: &MemoryReadBatchOutput,
    memory_value: &MemoryValueBatchOutput,
    bigint_lanes: Option<BigintLaneClaims>,
) -> Result<Inputs, BinaryJoltVerifierError> {
    let upstream = (router_slots, router_cycles, memory_read, memory_value);
    let (mut batch, bytecode_read_address, straddle) =
        upstream_cells(checked, upstream, bigint_lanes)?;
    if let Some(&kind) = straddle {
        batch.bytecode_read_address = batch.bytecode_read_address.with_straddle(kind);
    }
    if checked.is_zero_knowledge() {
        let address = batch.bytecode_read_address;
        batch.bytecode_read_address = address.with_endpoint(checked.final_pc());
    }
    let claims = MemoryBytecodeBatchInputClaims {
        bytecode_read_address,
    };
    Ok(Inputs::assemble(batch, claims))
}

/// [`from_upstream`]'s batch, address cells and straddle kind over any value
/// domain; the batch has the straddle's shape but not its kind.
type Cells<'u, V> = (
    MemoryBytecodeBatchSumchecks<F128>,
    BytecodeReadAddressInputClaims<V>,
    Option<&'u V>,
);

/// [`Cells`] from the upstream outputs.
pub(crate) fn upstream_cells<'u, S: BitsCommitmentScheme, V: Clone>(
    checked: &CheckedInputs<'_, S>,
    (router_slots, router_cycles, memory_read, memory_value): (
        &RouterSlotsBatchOutput<V>,
        &'u RouterCyclesBatchOutput<V>,
        &MemoryReadBatchOutput<V>,
        &MemoryValueBatchOutput<V>,
    ),
    bigint_lanes: Option<BigintLaneClaims>,
) -> Result<Cells<'u, V>, BinaryJoltVerifierError> {
    let configuration = checked.bytecode_view()?.configuration();
    let points = BytecodeReadPoints::configured(
        configuration,
        &router_slots.x,
        memory_read
            .a_reg(configuration)
            .map_err(term_error)?
            .to_vec(),
        router_cycles.r_3().to_vec(),
        memory_read.r_4().map_err(term_error)?.to_vec(),
        memory_value.r_5().to_vec(),
    )
    .map_err(term_error)?;
    let variant = &router_cycles.claims.variant;
    let read = &memory_read.claims.registers_read_checking;
    let update = &memory_value.claims.registers_val_evaluation;
    let occupancy = FamilyOccupancy {
        advice: variant.advice.is_some(),
        bigint: checked.families().occupied_bigint().is_some(),
        pair: read.pair.is_some(),
    };
    let tag_from_bigint = bigint_lanes.and_then(|claims| claims.owned_tag);
    if bigint_lanes.is_some() != occupancy.bigint || tag_from_bigint.is_some() != occupancy.bigint {
        return Err(ProofDecodeError::ProofShape.into());
    }
    let claims = BytecodeReadAddressInputClaims {
        imm: variant.imm.clone(),
        fall_through_pc: variant.fall_through_pc.clone(),
        pc_plus_imm: variant.pc_plus_imm.clone(),
        pc: variant.pc.clone(),
        next_pc: variant.next_pc.clone(),
        variant: variant.variant.clone(),
        shift_kind: router_cycles.claims.shift.shift_kind.clone(),
        access_kind: router_cycles.claims.memory.access_kind.clone(),
        key_kind: router_cycles.claims.compare.key_kind.clone(),
        branch: router_cycles.claims.branch.branch.clone(),
        rs1_ra: read.rs1_ra.clone(),
        rs2_ra: read.rs2_ra.clone(),
        rd_wa_read: read.rd_wa.clone(),
        rd_wa_write: update.rd_wa.clone(),
        store: update.store.clone(),
        exit: router_cycles.claims.branch.exit.clone(),
        advice: variant.advice.clone(),
        pair: read.pair.clone(),
        rs1_reflected: read.rs1_reflected.clone(),
        rs2_reflected: read.rs2_reflected.clone(),
        rd_read_reflected: read.rd_reflected.clone(),
        rd_write_reflected: update.rd_reflected.clone(),
    };
    let mut batch = batch_from_points(checked, points, occupancy)?;
    let straddle = (router_cycles.straddle.as_ref()).and_then(|(_, values)| values.cells.as_ref());
    let kind = straddle.map(|[kind, _]| kind);
    if kind.is_some() {
        batch.bytecode_read_address = batch.bytecode_read_address.with_straddle_shape();
    }
    Ok((batch, claims, kind))
}

impl Inputs {
    fn assemble(
        batch: MemoryBytecodeBatchSumchecks<F128>,
        claims: MemoryBytecodeBatchInputClaims<F128>,
    ) -> Self {
        let points = input_points(&batch);
        Self {
            batch,
            claims,
            points,
        }
    }

    /// The clear inputs as a view in [`ClearDomain`].
    pub fn view(&self) -> AddressInputs<'_, F128> {
        AddressInputs {
            batch: &self.batch,
            claims: &self.claims.bytecode_read_address,
            points: &self.points,
            straddle: self.batch.bytecode_read_address.straddle(),
            endpoint: None,
        }
    }
}

/// The address member's input points.
pub(crate) fn input_points(
    batch: &MemoryBytecodeBatchSumchecks<F128>,
) -> MemoryBytecodeBatchInputPoints<F128> {
    MemoryBytecodeBatchInputPoints {
        bytecode_read_address: batch.bytecode_read_address.input_points(),
    }
}

/// Constructs the same address member for independently evaluated batch-local inputs.
/// Points use bit, kind or address variables before cycle variables; malformed dimensions fail.
pub fn from_points<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    points: BytecodeReadPoints<F128>,
    claims: MemoryBytecodeBatchInputClaims<F128>,
) -> Result<Inputs, BinaryJoltVerifierError> {
    let batch = batch_from_points(checked, points, FamilyOccupancy::EMPTY)?;
    Ok(Inputs::assemble(batch, claims))
}

pub fn batch_from_points<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    points: BytecodeReadPoints<F128>,
    occupancy: FamilyOccupancy,
) -> Result<MemoryBytecodeBatchSumchecks<F128>, BinaryJoltVerifierError> {
    if points.r_3.len() != checked.log_T() {
        return Err(term_error(PointsError::Dimension {
            expected: checked.log_T(),
            actual: points.r_3.len(),
        })
        .into());
    }
    let view = checked.bytecode_view()?;
    let zero_knowledge = checked.is_zero_knowledge();
    let mut batch = MemoryBytecodeBatchSumchecks {
        bytecode_read_address: BytecodeReadAddress::new(
            view.pc_base(),
            view.log_K(),
            points,
            checked.entry_pc(),
            (!zero_knowledge).then(|| {
                (checked.continuation())
                    .and_then(Continuation::pc_out)
                    .unwrap_or(checked.final_pc())
            }),
            view.configuration(),
            view.extent(),
        )?
        .with_occupancy(occupancy),
    };
    if zero_knowledge {
        return Ok(batch);
    }
    if !checked.role().has_output()
        && matches!(checked.preprocessing().program(), Program::Committed(_))
    {
        batch.bytecode_read_address = batch
            .bytecode_read_address
            .with_halt_check(checked.statement().device.panic);
    }
    if let Some(block) = checked.continuation() {
        if let (Some(t_c), Some(pc_out)) = (block.t_c(), block.pc_out()) {
            if t_c < (1_u64 << checked.log_T()) {
                batch.bytecode_read_address =
                    batch
                        .bytecode_read_address
                        .with_cut(checked.final_pc(), t_c, pc_out)?;
            }
        }
    }
    Ok(batch)
}

/// Checks that the terminal successor of a public-program proof is the halt its
/// panic bit claims.
pub fn check_public_halt<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    inputs: &MemoryBytecodeBatchSumchecks<F128>,
) -> Result<(), BinaryJoltVerifierError> {
    let view = checked.bytecode_view()?;
    let Some(rows) = view.rows() else {
        return Ok(());
    };
    if !checked.role().has_output()
        && !rows
            .get(inputs.bytecode_read_address.final_index()?)
            .is_some_and(|row| {
                HaltSuccessor::matches_encoded(
                    view.configuration(),
                    checked.statement().device.panic,
                    row,
                )
            })
    {
        return Err(BinaryJoltVerifierError::FinalPcNotHalt {
            final_pc: checked.final_pc(),
        });
    }
    Ok(())
}

/// Checks a clear row's public halt successor and draws the native coefficients;
/// a zero-knowledge row's endpoint lookup checks its halt. The prover and the
/// verifier both call it.
pub fn draw_host_challenges<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    batch: &MemoryBytecodeBatchSumchecks<F128>,
    transcript: &mut impl FieldTranscript<F128>,
) -> Result<MemoryBytecodeBatchChallenges<F128>, BinaryJoltVerifierError> {
    if !checked.is_zero_knowledge() {
        check_public_halt(checked, batch)?;
    }
    Ok(batch.draw_challenges(transcript)?)
}

/// The endpoint of a zero-knowledge row: the final PC bits `f` and the bits `h` of its
/// bytecode index, each low first, which the prover derives from its final PC and the
/// endpoint lookup binds, then the stall column's evaluation `p(r_3)`, which the address
/// batch binds to `E(h, x)`.
pub struct HaltEndpoint<V> {
    pub f: [V; 64],
    pub h: Vec<V>,
    pub p: V,
}

/// The endpoint vector of a zero-knowledge row, `64 + n + 1` fields; a clear row sends none.
fn endpoint_event<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
) -> Result<Option<EventId<'static>>, BinaryJoltVerifierError> {
    if !checked.is_zero_knowledge() {
        return Ok(None);
    }
    Ok(Some(EventId {
        stage: "memory.endpoint",
        message: Message::Input,
        member: 0,
        occurrence: 0,
        encoding: Encoding::Vector,
        width: endpoint_width(checked)?,
    }))
}

/// The width `64 + n + 1` of a zero-knowledge row's endpoint vector.
pub(super) fn endpoint_width<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
) -> Read<usize> {
    Ok(64 + checked.bytecode_view()?.log_K() + 1)
}

/// The prover's clear endpoint bits: those of its final PC, then those of its bytecode
/// index, which the stall read `p(r_3)` follows on the wire.
pub fn endpoint_bits<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
) -> Result<Vec<F128>, BinaryJoltVerifierError> {
    let (index, log_K) = (final_index(checked)?, checked.bytecode_view()?.log_K());
    let bits = |word: u64, width| (0..width).map(move |l| F128::from_raw(u128::from(word >> l & 1)));
    Ok(bits(checked.final_pc(), 64).chain(bits(index, log_K)).collect())
}

/// The bytecode index `h` of the prover's final PC.
pub fn final_index<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
) -> Result<u64, BinaryJoltVerifierError> {
    let view = checked.bytecode_view()?;
    let grid = Grid::for_configuration(view.pc_base(), view.extent(), view.configuration());
    Ok(check_final_pc(&grid, view.log_K(), checked.final_pc())? as u64)
}

/// The verifier's [`exchange_endpoint`], which decodes the wire fields through its domain.
pub(crate) fn receive_endpoint<'a, S: BitsCommitmentScheme, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    r_3: &[F128],
    channel: &mut Channel<'a, impl Source<'a>, impl FieldTranscript<F128>>,
    domain: &mut D,
) -> Result<Option<HaltEndpoint<D::Value>>, BinaryJoltVerifierError> {
    let stream = &mut channel.stream;
    exchange_endpoint(checked, r_3, &mut channel.transcript, domain, |event| {
        let sent = stream.vector(event.width)?;
        Ok((sent.clone(), sent))
    })
}

/// Exchanges a zero-knowledge row's endpoint vector before the `memory.bytecode` inputs.
/// `exchange` returns the lanes that `domain` reads and the wire fields, which the transcript
/// binds as `Tag(shape)` then `New(stage-send, V)`; the prover passes its clear lanes, the
/// verifier the wire fields. Checks `v(v + 1) = 0` on each lane in order but the last,
/// `p(r_3)`, which it obliges to the stall column at the router cycle point `r_3`.
pub fn exchange_endpoint<S: BitsCommitmentScheme, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    r_3: &[F128],
    transcript: &mut impl FieldTranscript<F128>,
    domain: &mut D,
    exchange: impl FnOnce(
        &EventId<'_>,
    ) -> Result<(Vec<F128>, Vec<F128>), BinaryJoltVerifierError>,
) -> Result<Option<HaltEndpoint<D::Value>>, BinaryJoltVerifierError> {
    let Some(event) = endpoint_event(checked)? else {
        return Ok(None);
    };
    let (lanes, sent) = exchange(&event)?;
    if lanes.len() != event.width || sent.len() != event.width {
        return Err(ProofDecodeError::ProofShape.into());
    }
    absorb_tag(transcript, "shape");
    absorb_send(transcript, &sent);
    domain.receive(&event);
    let mut f = domain.private_vector(lanes)?.values;
    let p = f.pop().ok_or(ProofDecodeError::ProofShape)?;
    let read = TraceRead::Cycle {
        column: 0,
        point: r_3.to_vec(),
        shift: false,
    };
    domain.oblige_trace(|_| (p.clone(), read));
    let (zero, one) = (domain.constant(F128::zero()), domain.constant(F128::one()));
    for lane in &f {
        let flipped = domain.add(lane, &one);
        domain
            .product_into(lane.clone(), flipped, zero.clone())
            .map_err(|error| {
                D::error(error, || {
                    VerifierError::StageClaimSumcheckFailed {
                        stage: event.stage.to_owned(),
                        reason: "an endpoint lane is not a bit".to_owned(),
                    }
                    .into()
                })
            })?;
    }
    let h = f.split_off(64);
    let f = f.try_into().map_err(|_| ProofDecodeError::ProofShape)?;
    Ok(Some(HaltEndpoint { f, h, p }))
}

/// Computes the public folds after an accepted address batch. The verifier and
/// the prover's batch `memory.bytecode` both call it, under every prover registry.
pub fn finish<S: BitsCommitmentScheme, D: ClaimDomain<F128, Value: 'static>>(
    domain: &D,
    checked: &CheckedInputs<'_, S>,
    batch: &MemoryBytecodeBatchSumchecks<F128>,
    (claims, points): (BytecodeReadAddressOutputClaims<D::Value>, MemoryBytecodeBatchOutputPoints<F128>),
    challenges: &MemoryBytecodeBatchChallenges<F128>,
    column_point: Option<Vec<F128>>,
) -> Result<Output<D::Value>, BinaryJoltVerifierError> {
    let view = checked.bytecode_view()?;
    let point = &points.bytecode_read_address.address_claim;
    let weights = (batch.bytecode_read_address)
        .public_weights(&challenges.bytecode_read_address)
        .map_err(term_error)?;
    let bytecode_folds = if let Some(rows) = view.rows() {
        // A domain whose values are not field elements holds the rows'
        // columns as constants; the folds need them as coefficients.
        let columns = if let Ok(columns) = clear_ref::<_, Vec<F128>>(&claims.columns, "") {
                Cow::Borrowed(columns.as_slice())
            } else {
                let columns = packed_bytecode_columns(rows, point, view.configuration());
                Cow::Owned(columns.map_err(term_error)?)
            };
        let folds = weights.fold_columns_in(&ClearDomain, &columns, view.codec(), point);
        BytecodeFolds::Public {
            folds: folds.map_err(term_error)?,
            router: None,
        }
    } else {
        let folds = weights.fold_columns_in(domain, &claims.columns, view.codec(), point);
        BytecodeFolds::Sent(folds.map_err(term_error)?)
    };
    Ok(Output {
        claims,
        points,
        bytecode_folds,
        column_point,
    })
}

pub(super) fn term_error(error: PointsError) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: "BytecodeReadAddress".to_owned(),
        reason: error.to_string(),
    }
}

/// A family whose members batch `memory.bytecode` hosts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Family {
    Keccak(KeccakPartition),
    IntegerM,
    Binary { kind: u16 },
    BigintRecord { class: usize },
    Port { id: usize },
}

/// A hosted member's identity: its family, the relation it checks and its
/// round degrees. An integer, binary or bigint record family hosts one
/// check, which names no relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Member {
    pub family: Family,
    pub relation: Option<Relation>,
    pub degrees: Vec<usize>,
}

/// One family's hosted members in member order: their round degrees and
/// relations, the member that sends the family's outputs, and how many
/// fields it sends.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Group {
    pub family: Family,
    pub degrees: Vec<Vec<usize>>,
    pub relations: Vec<Option<Relation>>,
    pub sender: usize,
    pub fields: usize,
}

impl Group {
    /// Each member's identity, in member order.
    pub fn members(&self) -> impl Iterator<Item = Member> + '_ {
        let members = self.relations.iter().zip(&self.degrees);
        members.map(|(&relation, degrees)| Member {
            family: self.family,
            relation,
            degrees: degrees.clone(),
        })
    }

    /// The fields each member sends.
    pub fn widths(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.degrees.len()).map(|i| if i == self.sender { self.fields } else { 0 })
    }

    /// The groups before the bigint records, in member order: each Keccak
    /// partition, the integer records, then each binary record shape.
    pub fn records<'a>(
        keccak: impl IntoIterator<Item = &'a KeccakPortShape>,
        integer: Option<&RecordPlacement>,
        binary: &[BinaryRecordShape],
    ) -> Result<Vec<Self>, ProofDecodeError> {
        let shape = |_| ProofDecodeError::ProofShape;
        let mut groups = Vec::new();
        // The Keccak GroupFlags check sends last. Every other group sends first.
        for keccak in keccak {
            let checks = keccak.link_checks().map_err(shape)?;
            let (relations, degrees) = checks.into_iter().map(|(r, d)| (Some(r), d)).unzip();
            groups.push(Self {
                family: Family::Keccak(keccak.partition()),
                degrees,
                relations,
                sender: LINK_MEMBER_COUNT - 1,
                fields: keccak.link_outputs().len(),
            });
        }
        if let Some((placement, (pointer, rounds))) =
            integer.and_then(|p| Some((p, p.pointer().zip(p.log_records())?)))
        {
            let degree = RecordRelation::new(pointer.widths().len())
                .map_err(shape)?
                .masked_degree();
            groups.push(Self::sending(
                Family::IntegerM,
                vec![vec![degree; rounds as usize]],
                PointerCertificate::planned_read_count(placement),
            ));
        }
        for binary in binary {
            groups.push(Self::sending(
                Family::Binary { kind: binary.kind() },
                binary.degrees().map_err(shape)?,
                binary.record_outputs(),
            ));
        }
        Ok(groups)
    }

    pub(crate) fn bigint(class: &BigintClassPlacement) -> Result<Self, ProofDecodeError> {
        let height = 1u64
            .checked_shl(bigint_record_bits(class)?)
            .filter(|&height| class.live() <= height)
            .ok_or(ProofDecodeError::ProofShape)?;
        let pointer = class.pointer().ok_or(ProofDecodeError::ProofShape)?;
        let degrees = BigintRecordReduction::degrees_for(height, pointer.pointer())
            .map_err(|_| ProofDecodeError::ProofShape)?;
        Ok(Self::sending(
            Family::BigintRecord {
                class: class.ordinal(),
            },
            vec![degrees],
            BigintRecordReduction::planned_claim_count(class),
        ))
    }

    /// The groups of a checked statement, which the prover's queued members follow.
    pub fn for_checked<S: BitsCommitmentScheme>(
        checked: &CheckedInputs<'_, S>,
    ) -> Result<Vec<Self>, ProofDecodeError> {
        let hosting = checked.hosting()?;
        Self::for_descriptor(checked.families(), &hosting, checked.port_families())
    }

    /// Every hosted group of a statement's batch `memory.bytecode` in member
    /// order, with each member's degrees taken from `hosting`: the
    /// [`records`](Self::records), each bigint record class, then each port
    /// family with the relations of its admitted plan.
    pub fn for_descriptor(
        descriptor: &FamilyDescriptor,
        hosting: &Hosting,
        ports: &PortFamilies,
    ) -> Result<Vec<Self>, ProofDecodeError> {
        let shape = |_| ProofDecodeError::ProofShape;
        let keccak = descriptor.keccak_ports().iter().map(|table| &table.shape);
        let binary = binary::shapes(descriptor).map_err(shape)?;
        let mut groups = Self::records(keccak, descriptor.integer_placement(), &binary)?;
        for class in descriptor.bigint_placement().map_or(&[][..], |p| p.classes()) {
            groups.push(Self::bigint(class)?);
        }
        let families = ports.families().iter().zip(ports.relations());
        for ((geometry, relations), &fields) in families.zip(&ports.schedule().fields) {
            let degrees = vec![Vec::new(); relations.len()];
            groups.push(Self {
                relations: relations.into_iter().map(Some).collect(),
                ..Self::sending(Family::Port { id: geometry.id }, degrees, fields)
            });
        }
        let mut profiles = hosting.members(RoundBatch::Bytecode);
        for degrees in groups.iter_mut().flat_map(|group| &mut group.degrees) {
            *degrees = profiles.next().ok_or(ProofDecodeError::ProofShape)?.to_vec();
        }
        if profiles.next().is_some() || ports.families().len() != ports.schedule().fields.len() {
            return Err(ProofDecodeError::ProofShape);
        }
        Ok(groups)
    }

    /// A family whose first member sends `fields` and whose members name no relation.
    pub fn sending(family: Family, degrees: Vec<Vec<usize>>, fields: usize) -> Self {
        Self {
            family,
            relations: vec![None; degrees.len()],
            degrees,
            sender: 0,
            fields,
        }
    }
}

/// A family that batch `memory.bytecode` hosts: members that share one sent
/// span, each with its degrees, its input claim and its terminal over the
/// span.
pub trait Sender<D: StageDomain> {
    /// The fields the family sends.
    fn width(&self) -> usize;
    /// Each member's round degrees, in member order.
    fn degrees(&self) -> Vec<&[usize]>;
    fn input(&self, member: usize, domain: &mut D) -> Read<D::Value>;
    fn terminal(
        &self,
        member: usize,
        span: &[D::Value],
        point: &[F128],
        domain: &mut D,
    ) -> Read<Sum<D::Value>>;
}

type Read<T> = Result<T, BinaryJoltVerifierError>;
type ReadSum<D> = Read<Sum<<D as ClaimDomain<F128>>::Value>>;

impl<D: StageDomain, S: Sender<D> + ?Sized> Sender<D> for &S {
    fn width(&self) -> usize {
        (**self).width()
    }
    fn degrees(&self) -> Vec<&[usize]> {
        (**self).degrees()
    }
    fn input(&self, member: usize, domain: &mut D) -> Read<D::Value> {
        (**self).input(member, domain)
    }
    fn terminal(
        &self,
        member: usize,
        span: &[D::Value],
        point: &[F128],
        domain: &mut D,
    ) -> Read<Sum<D::Value>> {
        (**self).terminal(member, span, point, domain)
    }
}

/// One Keccak partition: its sent outputs in wire order and its early
/// members with their degrees and inputs.
pub type Partition<'h, V = F128> = (&'h [LinkOutput], Vec<(&'h LinkMember, &'h [usize], V)>);

impl<D: StageDomain> Sender<D> for Partition<'_, D::Value> {
    fn width(&self) -> usize {
        self.0.len()
    }
    fn degrees(&self) -> Vec<&[usize]> {
        self.1.iter().map(|&(_, degrees, _)| degrees).collect()
    }
    fn input(&self, member: usize, _: &mut D) -> Read<D::Value> {
        Ok(self.1.get(member).ok_or(ProofDecodeError::ProofShape)?.2.clone())
    }
    fn terminal(&self, member: usize, span: &[D::Value], point: &[F128], domain: &mut D) -> ReadSum<D> {
        let (member, ..) = self.1.get(member).ok_or(ProofDecodeError::ProofShape)?;
        member.terminal_in((self.0, span), point, domain)
    }
}

impl<D: StageDomain> Sender<D> for IntegerReduction<D::Value> {
    fn width(&self) -> usize {
        self.certificate().read_count()
    }
    fn degrees(&self) -> Vec<&[usize]> {
        vec![IntegerReduction::degrees(self)]
    }
    fn input(&self, _: usize, _: &mut D) -> Read<D::Value> {
        Ok(self.input_claim())
    }
    fn terminal(&self, _: usize, span: &[D::Value], point: &[F128], domain: &mut D) -> ReadSum<D> {
        self.terminal(span, domain, point)
    }
}

impl<D: StageDomain> Sender<D> for BigintRecordReduction<D::Value> {
    fn width(&self) -> usize {
        self.read_count::<D>()
    }
    fn degrees(&self) -> Vec<&[usize]> {
        vec![BigintRecordReduction::degrees(self)]
    }
    fn input(&self, _: usize, _: &mut D) -> Read<D::Value> {
        Ok(self.input_claim())
    }
    fn terminal(&self, _: usize, span: &[D::Value], point: &[F128], domain: &mut D) -> ReadSum<D> {
        self.terminal(span, domain, point)
    }
}

impl<D: StageDomain> Sender<D> for ProductReduction<D::Value> {
    fn width(&self) -> usize {
        self.read_count()
    }
    fn degrees(&self) -> Vec<&[usize]> {
        vec![ProductReduction::degrees(self)]
    }
    fn input(&self, _: usize, _: &mut D) -> Read<D::Value> {
        Ok(self.input_claim())
    }
    fn terminal(
        &self,
        _: usize,
        span: &[D::Value],
        point: &[F128],
        domain: &mut D,
    ) -> Read<Sum<D::Value>> {
        self.terminal(span, domain, point)
    }
}

/// The hosted families of batch `memory.bytecode` in member order: each
/// Keccak partition's early members, the integer, binary and bigint records,
/// then the port families.
pub struct Shape<'h, D: StageDomain> {
    pub senders: Vec<Box<dyn Sender<D> + 'h>>,
    /// How many static columns a structured proof carries, if any. The
    /// batch checks their presence against the program mode after the
    /// rounds and keeps their count through the terminal and the fold. The
    /// stream's plan fixes them, so it leaves this `None`.
    pub columns: Option<Option<usize>>,
}

impl<D: StageDomain> Default for Shape<'_, D> {
    fn default() -> Self {
        Self {
            senders: Vec::new(),
            columns: None,
        }
    }
}

impl<D: StageDomain> Shape<'_, D> {
    /// Each member's family index, family, index in its family and degrees,
    /// in member order.
    pub fn members(&self) -> impl Iterator<Item = (usize, &dyn Sender<D>, usize, &[usize])> {
        (self.senders.iter().enumerate()).flat_map(|(index, sender)| {
            let sender = sender.as_ref();
            (sender.degrees().into_iter().enumerate())
                .map(move |(member, degrees)| (index, sender, member, degrees))
        })
    }
}

/// The batch's native claims and each family's decoded span.
pub struct Outputs<V> {
    claims: BytecodeReadAddressOutputClaims<V>,
    spans: Vec<Vec<V>>,
}

enum Slot<'h, D: StageDomain> {
    /// The `member`-th member of the `index`-th family.
    Sent {
        sender: &'h dyn Sender<D>,
        degrees: &'h [usize],
        index: usize,
        member: usize,
    },
    /// A public group's member, for a plan that runs no checks.
    Planned(&'h [usize]),
}

impl<D: StageDomain> Hosted<D, (), Outputs<D::Value>> for Slot<'_, D> {
    fn degrees(&self) -> &[usize] {
        match self {
            Self::Sent { degrees, .. } | Self::Planned(degrees) => degrees,
        }
    }

    fn input(&self, &(): &(), domain: &mut D) -> Read<D::Value> {
        match self {
            Self::Sent { sender, member, .. } => sender.input(*member, domain),
            Self::Planned(_) => Err(ProofDecodeError::ProofShape.into()),
        }
    }

    fn terminal(
        &self,
        outputs: &Outputs<D::Value>,
        point: &[F128],
        domain: &mut D,
    ) -> Read<Option<Sum<D::Value>>> {
        let Self::Sent {
            sender,
            index,
            member,
            ..
        } = self
        else {
            return Err(ProofDecodeError::ProofShape.into());
        };
        let span = outputs.spans.get(*index).ok_or(ProofDecodeError::ProofShape)?;
        sender.terminal(*member, span, point, domain).map(Some)
    }
}

struct Bytecode<'h, D: StageDomain> {
    inputs: AddressInputs<'h, D::Value>,
    challenges: &'h MemoryBytecodeBatchChallenges<F128>,
    view: BytecodeView<'h>,
    input: D::Value,
    shape: &'h Shape<'h, D>,
    planned: &'h [Group],
}

impl<'h, D: StageDomain> Bytecode<'h, D> {
    /// Computes the native input claim in `domain`, which can fail, before
    /// the engine admits the rounds.
    fn new<S: BitsCommitmentScheme>(
        checked: &'h CheckedInputs<'_, S>,
        (inputs, challenges): (AddressInputs<'h, D::Value>, &'h MemoryBytecodeBatchChallenges<F128>),
        shape: &'h Shape<'h, D>,
        planned: &'h [Group],
        domain: &D,
    ) -> Read<Self> {
        let batch = &inputs.batch.bytecode_read_address;
        let draws = &challenges.bytecode_read_address;
        let input = batch.input_in(domain, inputs.claims, inputs.straddle, inputs.endpoint, draws)?;
        Ok(Self {
            inputs,
            challenges,
            view: checked.bytecode_view()?,
            input,
            shape,
            planned,
        })
    }

    /// The static columns the proof sends, which a public program derives.
    fn columns(&self) -> usize {
        let committed = self.view.rows().is_none();
        let sent = self.shape.columns.map_or(SHEET_COLUMNS, Option::unwrap_or_default);
        if committed {
            sent
        } else {
            0
        }
    }

    fn widths(&self) -> Vec<usize> {
        let planned = self.planned.iter().flat_map(Group::widths);
        let sent = self.shape.senders.iter().map(|sender| sender.width());
        sent.chain(planned).collect()
    }

    fn slots(&self) -> impl Iterator<Item = Slot<'_, D>> {
        let sent = (self.shape.members()).map(|(index, sender, member, degrees)| Slot::Sent {
            sender,
            degrees,
            index,
            member,
        });
        let planned = (self.planned.iter().flat_map(|group| &group.degrees))
            .map(|degrees| Slot::Planned(degrees));
        sent.chain(planned)
    }
}

impl<D: StageDomain> Batch<D> for Bytecode<'_, D> {
    const STAGE: &'static str = "memory.bytecode";
    type Inputs = ();
    type Points = MemoryBytecodeBatchOutputPoints<F128>;
    type Outputs = Outputs<D::Value>;

    fn prelude(&self) -> Read<BatchPrelude<F128>> {
        Ok(self.inputs.batch.geometry()?)
    }

    fn parts(&self) -> Read<(Part, Part)> {
        let hosted = self.slots().count();
        let sent: usize = self.widths().iter().sum();
        let mut reads = vec![1];
        reads.extend(Some(self.columns()).filter(|&width| width > 0));
        reads.extend(self.widths().into_iter().filter(|&width| width > 0));
        let events = if self.view.rows().is_none() {
            vec![(Action::Send, 1 + self.columns() + sent)]
        } else {
            let hosted = (sent > 0).then_some((Action::Send, sent));
            [(Action::Send, 1), (Action::Skip, SHEET_COLUMNS)]
                .into_iter()
                .chain(hosted)
                .collect()
        };
        let inputs = [(Action::Skip, 1)]
            .into_iter()
            .chain((hosted > 0).then_some((Action::Skip, hosted)));
        Ok((
            Part {
                reads: Vec::new(),
                events: inputs.collect(),
            },
            Part { reads, events },
        ))
    }

    fn hosted(&self) -> Read<Members<'_, Self, D>> {
        Ok(self
            .slots()
            .map(|slot| Box::new(slot) as Box<dyn Hosted<_, _, _> + '_>)
            .collect())
    }

    fn inputs<E: Evidence<D>>(&self, _: &mut Wire<'_, D, E>) -> Read<((), Vec<D::Value>)> {
        record!(bytecode(&self.challenges.bytecode_read_address));
        Ok(((), vec![self.input.clone()]))
    }

    fn points(&self, native_point: &[F128]) -> Read<MemoryBytecodeBatchOutputPoints<F128>> {
        let inputs = self.inputs;
        Ok(inputs
            .batch
            .derive_opening_points(native_point, inputs.points)?)
    }

    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        &(): &(),
        points: &MemoryBytecodeBatchOutputPoints<F128>,
    ) -> Read<Outputs<D::Value>> {
        let committed = self.view.rows().is_none();
        if (self.shape.columns).is_some_and(|sent| sent.is_some() != committed) {
            return Err(VerifierError::StageClaimSumcheckFailed {
                stage: "BytecodeReadAddress".to_owned(),
                reason: "static columns differ from the program mode".to_owned(),
            }
            .into());
        }
        let address_claim = *wire.read(1)?.first().ok_or(ProofDecodeError::ProofShape)?;
        let [address] = wire.decode_array()?;
        let point = &points.bytecode_read_address.address_claim;
        let columns = match self.view.rows() {
            Some(rows) => packed_bytecode_columns(rows, point, self.view.configuration())
                .map_err(term_error)?,
            None if self.columns() > 0 => wire.read(self.columns())?.to_vec(),
            None => Vec::new(),
        };
        let claims = MemoryBytecodeBatchOutputClaims {
            bytecode_read_address: BytecodeReadAddressOutputClaims {
                address_claim,
                columns,
            },
        };
        // Structured columns keep their length until the terminal and the fold
        // check it, as the hosted entry always has.
        if self.shape.columns.is_none() {
            let batch = &self.inputs.batch;
            batch.validate_output_claims(&claims)?;
            batch.validate_aliases(&claims)?;
        }
        record!(openings(&claims, points));
        let columns = if committed {
            wire.decode(self.columns())?
        } else {
            let public = claims.bytecode_read_address.columns;
            wire.domain().public_vector(public).values
        };
        let mut spans = Vec::with_capacity(self.shape.senders.len());
        for sender in &self.shape.senders {
            let width = sender.width();
            if width > 0 {
                let _ = wire.read(width)?;
            }
            spans.push(wire.decode(width)?);
        }
        let claims = BytecodeReadAddressOutputClaims {
            address_claim: address,
            columns,
        };
        Ok(Outputs { claims, spans })
    }

    fn native_terminal(
        &self,
        outputs: &Outputs<D::Value>,
        points: &MemoryBytecodeBatchOutputPoints<F128>,
        domain: &mut D,
    ) -> Read<Vec<Sum<D::Value>>> {
        let claims = &outputs.claims;
        let term = self.inputs.batch.bytecode_read_address.expected_in(
            domain,
            &claims.address_claim,
            &claims.columns,
            &points.bytecode_read_address.address_claim,
            &self.challenges.bytecode_read_address,
        )?;
        domain.record_scalar("claim.output", &term);
        Ok(vec![Sum::new(term)])
    }
}

/// The output claims and points of batch `memory.bytecode`, each hosted
/// family's decoded span, and every hosted endpoint in member order.
pub type Reduced<V> = (
    BytecodeReadAddressOutputClaims<V>,
    MemoryBytecodeBatchOutputPoints<F128>,
    Vec<Vec<V>>,
    Vec<Endpoint<V>>,
);

/// Verifies batch `memory.bytecode` after [`draw_host_challenges`].
pub fn verify_batch<'h, S: BitsCommitmentScheme, D: StageDomain, E: Evidence<D>>(
    checked: &'h CheckedInputs<'_, S>,
    inputs: AddressInputs<'h, D::Value>,
    challenges: &'h MemoryBytecodeBatchChallenges<F128>,
    shape: &'h Shape<'h, D>,
    (evidence, domain): (&mut E, &mut D),
) -> Read<Reduced<D::Value>> {
    let batch = Bytecode::new(checked, (inputs, challenges), shape, &[], domain)?;
    let reduced = engine::verify(Instance::new(&batch)?, evidence, domain)?;
    let Outputs { claims, spans } = reduced.outputs;
    Ok((claims, reduced.points, spans, reduced.endpoints))
}

/// The plan of batch `memory.bytecode` for the public `groups`, which the
/// prover's steps follow.
pub fn events<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    inputs: &Inputs,
    challenges: &MemoryBytecodeBatchChallenges<F128>,
    groups: &[Group],
) -> Read<Vec<(Action, EventId<'static>)>> {
    let shape = Shape::<ClearDomain>::default();
    let batch = Bytecode::new(checked, (inputs.view(), challenges), &shape, groups, &ClearDomain)?;
    let events = Instance::new(&batch)?.plan().events().collect();
    Ok(events)
}

/// The output, each hosted family's span and every hosted endpoint.
pub type Verified<V> = (Output<V>, Vec<Vec<V>>, Vec<Endpoint<V>>);

/// Verifies batch `memory.bytecode` by [`verify_batch`], then draws a
/// committed program's static column point and computes the folds.
pub fn verify<'h, S: BitsCommitmentScheme, D: StageDomain, E: Evidence<D>>(
    checked: &'h CheckedInputs<'_, S>,
    inputs: AddressInputs<'h, D::Value>,
    challenges: &'h MemoryBytecodeBatchChallenges<F128>,
    shape: &'h Shape<'h, D>,
    (evidence, domain): (&mut E, &mut D),
) -> Read<Verified<D::Value>> {
    let (claims, points, spans, endpoints) =
        verify_batch(checked, inputs, challenges, shape, (&mut *evidence, &mut *domain))?;
    let column_point = (checked.preprocessing().program().key())
        .map(|_| static_columns(evidence.transcript(), Face::Bytecode))
        .transpose()?;
    let mut output = finish(
        domain,
        checked,
        inputs.batch,
        (claims, points),
        challenges,
        column_point,
    )?;
    if let Some(endpoint) = inputs.endpoint {
        add_stall(&mut output, &endpoint.h, challenges, domain)?;
    }
    Ok((output, spans, endpoints))
}

/// Adds a zero-knowledge row's stall term `ω·E(h, r)` at the address point `r` to
/// the router fold. The factors of `E` fold from the left in increasing bit order.
pub fn add_stall<D: StageDomain>(
    output: &mut Output<D::Value>,
    h: &[D::Value],
    challenges: &MemoryBytecodeBatchChallenges<F128>,
    domain: &mut D,
) -> Read<()> {
    let weight = (challenges.bytecode_read_address.stall).ok_or(ProofDecodeError::ProofShape)?;
    let point = &output.points.bytecode_read_address.address_claim;
    if h.len() != point.len() {
        return Err(ProofDecodeError::ProofShape.into());
    }
    let factors = h.iter().zip(point);
    let factors: Vec<_> = factors.map(|(h, r)| domain.add(h, &domain.constant(*r + F128::one()))).collect();
    let mut factors = factors.into_iter();
    let mut eq = factors.next().ok_or(ProofDecodeError::ProofShape)?;
    for factor in factors {
        let product = domain.product(eq, factor);
        eq = product.map_err(|error| D::error(error, || ProofDecodeError::ProofShape.into()))?;
    }
    let term = domain.scale(&eq, weight);
    match &mut output.bytecode_folds {
        BytecodeFolds::Public { router, .. } if router.is_none() => *router = Some(term),
        BytecodeFolds::Public { .. } => return Err(ProofDecodeError::ProofShape.into()),
        BytecodeFolds::Sent([first, ..]) => *first = domain.add(first, &term),
    }
    Ok(())
}
