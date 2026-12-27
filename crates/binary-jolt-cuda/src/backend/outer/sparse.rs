//! Each sparse member sees only its suffix of the outer point.

mod joint;
mod program;
#[cfg(test)]
mod tests;

#[cfg(all(test, feature = "test-utils"))]
use binary_jolt_arith::integer::placement::RecordPlacement;
use binary_jolt_arith::integer::{Key, MOpcode, Record, RecordWord};
use binary_jolt_prover::bitz::front::PlacedGeometry;
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_prover::state::ProofScope;
use binary_jolt_verifier::bitz::bridge::weights::MAX_TERMS;
use binary_jolt_verifier::bitz::leaves::{rectangle_low_log, PieceClass};
use binary_jolt_verifier::bitz::piop::IntegerLayout;
use binary_jolt_verifier::bitz::plan::BitzPlan;
#[cfg(test)]
use binary_jolt_verifier::bitz::sparse::{ComparisonRelation, SparseError};
#[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
use binary_jolt_verifier::bitz::sparse::{DecoderSource, DecoderWeights};
use binary_jolt_verifier::bitz::sparse::{EndpointValues, MemberShape};
pub(crate) use joint::JointBatch;
use joint::Layout as JointLayout;
pub(in crate::backend) use joint::{JointOuter, SparseWriter};
use jolt_field::F128;
#[cfg(any(test, feature = "cuda"))]
use jolt_poly::UnivariatePoly;
use jolt_sumcheck::SumcheckError;
use program::{pack, raw_record, Program};

#[cfg(all(test, feature = "test-utils"))]
use std::error::Error;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, PoisonError};

use super::OuterError;
use crate::backend::bitz::{resident_fault, BitzError};
use crate::backend::CudaSession;
use crate::bitz::aux_reduce::records_projection::{PlacedRows, ScatterRows};
use crate::bitz::compact::{CompactLayout, CompactSource, FoldedRecordLayout};
use crate::device::encoding::from_limbs;
use crate::device::whir::RowsClaim;
use crate::device::{DeviceTable, ProofContext, Shape, TableId, OUTER};

const THREADS: usize = 256;
const MAX_ROUNDS: usize = 44;
const NODES: usize = 8;
const TABLES: usize = 8;

#[derive(Clone, Copy)]
#[repr(C)]
struct Args {
    pointers: [u64; TABLES],
    member: [u64; 7],
    tiles: u64,
    history: u64,
    round: u64,
    op: u64,
    point: [[u64; 2]; MAX_ROUNDS],
    dummy: [u64; 5],
}
const _: () = assert!(size_of::<Args>() == 896);

#[derive(Clone, Copy)]
pub(in crate::backend) enum Records<'a> {
    Placed(&'a PlacedLease),
}

pub(in crate::backend) struct SparseReplay<'a> {
    pub(in crate::backend) rows: ScatterRows<'a>,
    pub(in crate::backend) writer: Option<Arc<JointOuter>>,
}

#[derive(Debug)]
pub(in crate::backend) struct PlacedLease {
    pub(in crate::backend) rows: PlacedRows,
    pub(in crate::backend) writer: Option<Arc<JointOuter>>,
}

#[derive(Debug)]
pub(in crate::backend) struct PlacedCarry {
    proof: ProofScope,
    claim: RowsClaim,
    slab: DeviceTable<F128>,
}

impl PlacedCarry {
    pub(in crate::backend) fn retired(&self) -> bool {
        self.claim.retired()
    }
}

impl CudaSession<'_> {
    pub(in crate::backend) fn retain_placed(&self, lease: PlacedLease) -> Result<(), BitzError> {
        let mut slot = self
            .placed_carry
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot.is_some() || lease.rows.rows.retired() {
            return Err(BitzError::Shape);
        }
        *slot = Some(PlacedCarry {
            proof: lease.rows.proof(),
            claim: lease.rows.rows,
            slab: lease.rows.slab,
        });
        Ok(())
    }

    pub(in crate::backend) fn placed_for_reduction(
        &self,
        proof: ProofScope,
    ) -> Result<Option<PlacedCarry>, BitzError> {
        let mut slot = self
            .placed_carry
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot.as_ref().is_some_and(|carry| {
            carry.proof != proof
                || carry.retired()
                || !carry.claim.belongs_to(self.context.whir_workspace())
                || !carry.slab.ctx.same_context(&self.context)
                || !carry.slab.is_read_only()
        }) {
            return Err(BitzError::Shape);
        }
        Ok(slot.take())
    }

    pub(in crate::backend) fn install_placed_sparse<R>(
        &self,
        input: SparseReplay<'_>,
        layout: &FoldedRecordLayout,
        slab: &DeviceTable<F128>,
        submit: impl FnOnce(&PlacedRows) -> Result<R, BitzError>,
    ) -> Result<R, BitzError> {
        let SparseReplay { rows, writer } = input;
        self.bind_scope(rows.proof).map_err(|_| BitzError::Shape)?;
        let rows = PlacedRows::bind(&self.context, rows, layout, slab)
            .map_err(|error| BitzError::Device(Box::new(error)))?;
        let mut slot = self
            .placed_sparse
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot.is_some()
            || rows.rows.retired()
            || self
                .placed_carry
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .is_some()
        {
            return Err(BitzError::Shape);
        }
        let result = submit(&rows)?;
        if rows.rows.retired() {
            return Err(BitzError::Shape);
        }
        *slot = Some(PlacedLease { rows, writer });
        Ok(result)
    }
}

type Stamp = [u64; 6];
const STAMP_FIELDS: usize = size_of::<Stamp>() / size_of::<F128>();

#[derive(Clone, Copy)]
#[repr(C)]
struct Terminal {
    destination: u64,
    ticket: u64,
    source: u64,
    generation: u64,
    completed: u64,
}

impl Terminal {
    fn new(destination: u64, source: CompactSource) -> Result<Self, OuterError> {
        // One launch sequence per bound proof, including when the arena and
        // the caller's source generation are reused.
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let ticket = NEXT
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .map_err(|_| OuterError::Relation)?;
        Ok(Self {
            destination,
            ticket,
            source: source.source_id,
            generation: source.epoch,
            completed: 0,
        })
    }

    fn publish<T>(
        self,
        members: usize,
        fault: u64,
        returned: Stamp,
        result: T,
    ) -> Result<T, OuterError> {
        if self.completed == 0
            || self.completed != members as u64
            || returned[..5]
                != [
                    self.ticket,
                    self.source,
                    self.generation,
                    fault,
                    self.completed,
                ]
        {
            return Err(OuterError::Relation);
        }
        if returned[5] != 0 {
            let code = u32::try_from(returned[5]).map_err(|_| OuterError::Relation)?;
            return Err(OuterError::Sumcheck(SumcheckError::backend(
                resident_fault(code),
            )));
        }
        Ok(result)
    }
}

#[derive(Debug)]
pub(crate) struct SparseLayout {
    pub(in crate::backend) member: MemberShape,
    first: usize,
    descriptor: [u64; 7],
    plan: Box<FactorPlan>,
    tables: [TableId<F128>; TABLES - 1],
    completion: Option<Box<JointLayout>>,
    lengths: [usize; TABLES],
}

impl SparseLayout {
    pub(crate) fn placed(
        shape: &mut Shape,
        geometry: &PlacedGeometry<'_>,
        classes: &[PieceClass],
        windows: &[[u64; 10]],
    ) -> Result<Vec<Self>, BitzError> {
        let integer = geometry.layout;
        if geometry.sparse.members().is_empty() {
            return Ok(Vec::new());
        }
        let mut completion = Some(Box::new(JointLayout::new(
            shape,
            geometry.sparse,
            geometry.auxiliary,
        )?));
        let catalogue = Catalogue {
            compact: CompactLayout::new(integer).map_err(|_| BitzError::Shape)?,
            plan: geometry.plan,
            classes,
            windows,
        };
        geometry
            .sparse
            .members()
            .iter()
            .cloned()
            .enumerate()
            .map(|(index, member)| {
                let descriptor = descriptor(&member)?;
                let factors = FactorPlan::new(index, member.opcode(), descriptor, &catalogue)?;
                let lengths = factors.lengths(descriptor);
                Self::allocate(
                    shape,
                    integer,
                    member,
                    descriptor,
                    lengths,
                    Box::new(factors),
                    completion.take(),
                )
            })
            .collect()
    }

    fn allocate(
        shape: &mut Shape,
        integer: &IntegerLayout,
        member: MemberShape,
        descriptor: [u64; 7],
        lengths: [usize; TABLES],
        plan: Box<FactorPlan>,
        completion: Option<Box<JointLayout>>,
    ) -> Result<Self, BitzError> {
        let member_opcode = member.opcode();
        let mut table = |index: usize| shape.table(lengths[index], OUTER..=OUTER);
        Ok(Self {
            completion,
            member,
            first: integer
                .m_blocks()
                .take_while(|(opcode, _)| *opcode != member_opcode)
                .map(|(_, block)| block.records as usize)
                .sum(),
            descriptor,
            lengths,
            plan,
            tables: [
                table(1)?,
                table(2)?,
                table(3)?,
                table(4)?,
                table(5)?,
                table(6)?,
                table(7)?,
            ],
        })
    }
}

fn key_code(key: Key) -> u64 {
    let index = |word| match word {
        RecordWord::Rs1 => 0_u64,
        RecordWord::Rs2 => 1,
        RecordWord::Rd => 2,
        RecordWord::Advice => 3,
    };
    match key {
        Key::Word(word) => index(word),
        Key::Complement { word, sign } => index(word) | (index(sign) << 2) | 16,
    }
}

fn descriptor(member: &MemberShape) -> Result<[u64; 7], BitzError> {
    let block = member.block();
    let opcode = member.opcode();
    if block.records == 0
        || member.degrees().len() > MAX_ROUNDS
        || block.records > 1 << block.log_capacity
    {
        return Err(BitzError::Shape);
    }
    let (kind, left, right) = if let EndpointValues::Decoder(_) = member.endpoint() {
        (2, 0, 0)
    } else {
        let c = opcode.class().comparison().ok_or(BitzError::Shape)?;
        (
            u64::from(matches!(
                member.endpoint(),
                EndpointValues::SignedComparison(_)
            )),
            key_code(c.left),
            key_code(c.right),
        )
    };
    Ok([
        kind,
        member.bit_rounds() as u64,
        block.log_capacity as u64,
        block.records,
        u64::from(opcode.width().bits()),
        left,
        right,
    ])
}

struct Catalogue<'a> {
    compact: CompactLayout,
    plan: &'a BitzPlan,
    classes: &'a [PieceClass],
    windows: &'a [[u64; 10]],
}

// The normalized quotient and gap each admit MAX_TERMS windows. Each window
// maps consecutive source bits into the original (table zero) leaf tensor.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
struct Window {
    base: u64,
    first_rank: u32,
    height_log: u8,
    start: u8,
    width: u8,
    stride_log: u8,
    low_log: u8,
    gap: u8,
    reserved: [u8; 6],
}

#[derive(Debug)]
#[repr(C)]
struct FactorPlan {
    ordinal: u64,
    row_log: u64,
    column_log: u64,
    pieces: [u64; 2],
    count: u64,
    windows: [Window; 2 * MAX_TERMS],
}
const _: () = assert!(size_of::<FactorPlan>() == 3120);

impl FactorPlan {
    fn new(
        ordinal: usize,
        opcode: MOpcode,
        member: [u64; 7],
        catalogue: &Catalogue<'_>,
    ) -> Result<Self, BitzError> {
        let [kind, _, log, _, width, ..] = member;
        let mut out = Self {
            ordinal: ordinal as u64,
            row_log: 0,
            column_log: 0,
            pieces: [0; 2],
            count: 0,
            windows: [Window::default(); 2 * MAX_TERMS],
        };
        if kind != 2 {
            return Ok(out);
        }
        let Catalogue {
            compact,
            plan,
            classes,
            windows,
        } = catalogue;
        let level = plan.schedule.levels.first().ok_or(BitzError::Shape)?;
        out.row_log = u64::from(level.r());
        out.column_log = u64::from(level.column_log());
        for (gap, class) in [PieceClass::Quotient(opcode), PieceClass::Gap(opcode)]
            .into_iter()
            .enumerate()
        {
            let piece = classes
                .iter()
                .position(|c| *c == class)
                .ok_or(BitzError::Shape)? as u64;
            out.pieces[gap] = piece;
            let mut seen = vec![0u64; compact.blocks().len()];
            for &[_, _, r, _, _, _, logical, start, n, step] in
                windows.iter().filter(|w| w[0] == piece)
            {
                let rect = compact.rectangles.get(r as usize).ok_or(BitzError::Shape)?;
                let block = compact.block(rect.block).ok_or(BitzError::Shape)?;
                let height = block.log_capacity;
                if n == 0
                    || start + n > width
                    || step != 1
                    || rect.log_size != rect.log_width + height
                    || height > log as usize
                    || block.opcode() != Some(opcode)
                {
                    return Err(BitzError::Shape);
                }
                let mask = (u64::MAX >> (64 - n)) << start;
                let covered = seen.get_mut(rect.block).ok_or(BitzError::Shape)?;
                if mask & *covered != 0 {
                    return Err(BitzError::Shape);
                }
                *covered |= mask;
                let stride_log = rect.log_width as u64;
                let low_log = rectangle_low_log(out.row_log as usize, rect.log_width, height);
                let window = out
                    .windows
                    .get_mut(out.count as usize)
                    .ok_or(BitzError::Shape)?;
                *window = Window {
                    base: rect.offset + (logical - u64::from(rect.first_bit)),
                    first_rank: u32::try_from(
                        compact.rank_start(rect.block).ok_or(BitzError::Shape)?,
                    )
                    .map_err(|_| BitzError::Shape)?,
                    height_log: height as u8,
                    start: start as u8,
                    width: n as u8,
                    stride_log: stride_log as u8,
                    low_log: low_log as u8,
                    gap: gap as u8,
                    reserved: [0; 6],
                };
                out.count += 1;
            }
            let expected = u64::MAX >> (64 - width + gap as u64);
            if compact
                .blocks()
                .zip(seen)
                .any(|(block, covered)| block.opcode() == Some(opcode) && covered != expected)
            {
                return Err(BitzError::Shape);
            }
        }
        Ok(out)
    }

    fn lengths(&self, member: [u64; 7]) -> [usize; TABLES] {
        let log = member[2] as usize;
        let (metadata, fields) = if member[0] != 2 {
            (0, log + 192)
        } else {
            (
                3 + 8 * self.count as usize,
                self.windows[..self.count as usize]
                    .iter()
                    .map(|w| usize::from(w.height_log - w.low_log) + 1 + (64usize << w.low_log))
                    .sum(),
            )
        };
        let mut lengths = Program::sizes(member, metadata, fields);
        lengths[4] += 4; // bjc_sparse::Cursor
        lengths
    }

    #[cfg(all(test, feature = "test-utils"))]
    fn input_len(&self, member: [u64; 7]) -> usize {
        // Four replay fields followed by the transcript draws. A decoder
        // additionally borrows normalized IDs, values and the first tensor.
        if member[0] == 2 {
            4 + 2 + 3 + (1usize << self.row_log) + self.column_log as usize
        } else {
            4 + member[2] as usize + 8
        }
    }
}

#[derive(Debug, thiserror::Error)]
#[error("placed sparse members require the shared outer device writer")]
struct MissingSparseWriter;

struct ResidentMember<'a> {
    plan: &'a FactorPlan,
    first: u64,
    pointers: u64,
    tables: Vec<DeviceTable<F128>>,
    args: Args,
    shape: &'a MemberShape,
}

impl<'a> ResidentMember<'a> {
    fn reserve(
        ctx: &ProofContext,
        layout: &'a SparseLayout,
        first: u64,
        pointers: u64,
    ) -> Result<Self, OuterError> {
        let plan = &layout.plan;
        let lengths = layout.lengths;
        let descriptor = layout.descriptor;
        let mut args = Args {
            pointers: [0; TABLES],
            member: descriptor,
            tiles: 0,
            history: lengths[4] as u64,
            round: 0,
            op: 0,
            point: [[0; 2]; MAX_ROUNDS],
            dummy: raw_record(if descriptor[0] == 2 {
                Record::default()
            } else {
                layout.member.opcode().dummy()
            }),
        };
        let mut tables = Vec::with_capacity(TABLES - 1);
        for (i, id) in (1..TABLES).zip(layout.tables) {
            let table = ctx.reserve(id, lengths[i])?;
            args.pointers[i] = table.device().addr() as u64;
            tables.push(table);
        }
        Ok(Self {
            plan,
            first,
            pointers,
            tables,
            args,
            shape: &layout.member,
        })
    }
}

pub(in crate::backend) fn lower<'a>(
    ctx: &ProofContext,
    members: &mut [Box<dyn HostedProver>],
    layouts: &'a [SparseLayout],
    records: Option<Records<'a>>,
) -> Result<Option<SparseWriter<'a>>, OuterError> {
    if let (Some(Records::Placed(lease)), Some(first)) = (records, layouts.first()) {
        // The resident writer binds the public shapes to device draws and
        // endpoints. A hosted sparse member already consumed host challenges.
        let writer = lease
            .writer
            .as_deref()
            .ok_or_else(|| OuterError::Sumcheck(SumcheckError::backend(MissingSparseWriter)))?;
        let plan = first.completion.as_deref().ok_or(OuterError::Relation)?;
        if !plan.joint.accepts(members) {
            return Err(OuterError::Relation);
        }
        return SparseWriter::new(ctx, &lease.rows, writer, layouts, plan).map(Some);
    }
    if !layouts.is_empty() {
        return Err(OuterError::Relation);
    }
    Ok(None)
}

#[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
fn run_step<E>(
    descriptor: [u64; 7],
    degree: Option<usize>,
    endpoint: usize,
    round: usize,
    mut launch: impl FnMut(u64, usize) -> Result<(), E>,
) -> Result<usize, E> {
    let [kind, bits, _, live, ..] = descriptor;
    let bits = bits as usize;
    let records = bits + 6;
    if kind == 2 && (bits..=records).contains(&round) {
        launch(1, 128 << (records - round))?;
    } else if kind != 2 && round == records {
        launch(1, 533)?;
    }
    let Some(degree) = degree else {
        tracing::info_span!("bitz.sparse.finish").in_scope(|| launch(3, 1))?;
        return Ok(endpoint);
    };
    let work = if round >= records {
        (live as usize).div_ceil(1 << (round - records + 1))
    } else if kind == 2 {
        live as usize
    } else {
        THREADS
    };
    launch(2, work)?;
    Ok(degree + 1)
}

#[cfg(any(test, feature = "cuda"))]
fn interpolate(values: &[F128]) -> UnivariatePoly<F128> {
    let samples = values
        .iter()
        .enumerate()
        .map(|(i, &x)| (F128::from_raw(i as u128), x))
        .collect::<Vec<_>>();
    UnivariatePoly::interpolate(&samples)
}
