use std::error::Error;
use std::ops::RangeInclusive;

use binary_jolt_arith::{BitLinearMap, Layout};
use binary_jolt_kernels::source::layout::TraceLayout;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::plane::BinaryWitnessView;
use binary_jolt_prover::recorder::ClaimRecorder;
use binary_jolt_transcript::event::{Action, ClearSends, EventId, Message, Sends};
use binary_jolt_transcript::schedule::{
    extract, replay_filtered, Channel, ClaimChannels, EndState, ExtractionTranscript, Failure,
    FieldSource, Op, Output, ReducedClaim, Run, Schedule, ScheduleRecorder, ValueRange, Values,
};
use binary_jolt_verifier::points::equality_table;
use binary_jolt_verifier::stages::append_output_values;
use binary_jolt_verifier::statement::FamilyDescriptor;
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use jolt_field::{Zero, F128};
use jolt_poly::CompressedPoly;
use jolt_sumcheck::{BatchPrelude, CompressedSumcheckProof, DegreeSchedule};
use tracing::Span;

use super::registers::{gf_capacity, PairLayout, PairSource};
use super::CudaSession;
use crate::device::schedule::ram::batch::{Batch, BoundMember};
use crate::device::schedule::ram::{RamTrace, MAX_POINT_BITS};
use crate::device::schedule::registers::{
    gather_operands, lift_inc, pack_paired_operands, INC_MAP_FIELDS,
};
use crate::device::schedule::ScheduleError;
use crate::device::{
    DeviceTable, ExpandedTrace, GpuError, ProofContext, Shape, StaticInput, TableId,
};

pub(crate) fn shape_error() -> ScheduleError {
    ScheduleError::Op {
        op_index: 0,
        kind: Failure::TableShape,
    }
}

/// A plan's events as a device route makes them: the device sends the rounds
/// and the native cells, the first output event, and the host sends each later
/// output `Send` as a tail. Every sent field passes through the clear sink
/// under its plan identity. A skipped cell is a copy that the device does not
/// compute.
pub(crate) struct Translated {
    derived: ValueRange,
    rounds: Vec<EventId<'static>>,
    native: EventId<'static>,
    tails: Vec<(Action, EventId<'static>)>,
}

impl Translated {
    /// Checks the device schedule against a plan's events: the plan skips
    /// every input, as many as the batch claim's inputs, names one round per
    /// round absorb, and its first output event sends exactly the computed
    /// absorbs.
    pub(crate) fn new(
        events: impl Iterator<Item = (Action, EventId<'static>)>,
        schedule: &Schedule,
    ) -> Option<Self> {
        let (mut inputs, mut rounds, mut outputs) = (0, Vec::new(), Vec::new());
        for (action, id) in events {
            match (id.message, action) {
                (Message::Input, Action::Skip) => inputs += id.width,
                (Message::Round, _) => rounds.push(id),
                (Message::Output, _) => outputs.push((action, id)),
                (Message::Input | Message::Exit, _) => return None,
            }
        }
        let computed = schedule.computed_slots().count();
        let absorbs = (schedule.ops().iter())
            .filter(|op| matches!(op, Op::AbsorbRound { .. }))
            .count();
        let derived = schedule.batch_claim()?.inputs;
        match outputs.split_first()? {
            (&(Action::Send, native), tails)
                if inputs == derived.len as usize
                    && rounds.len() == absorbs
                    && native.width == computed =>
            {
                Some(Self {
                    derived,
                    rounds,
                    native,
                    tails: tails.to_vec(),
                })
            }
            _ => None,
        }
    }

    /// Refuses `values` unless they omit exactly the inputs the plan skips.
    pub(crate) fn bound(&self, values: &Values) -> Result<(), BinaryJoltProverError> {
        (values.derived_ranges() == [self.derived])
            .then_some(())
            .ok_or_else(|| device_error(shape_error()))
    }

    /// The widths of the host tails.
    pub(super) fn tails(&self) -> impl Iterator<Item = usize> + '_ {
        (self.tails.iter())
            .filter(|(action, _)| *action == Action::Send)
            .map(|(_, id)| id.width)
    }

    /// The sent cells of `cells`, all of a batch's output cells in plan order.
    pub(super) fn sent(&self, cells: &[F128]) -> Option<Vec<F128>> {
        let mut sent = cells.get(..self.native.width)?.to_vec();
        let mut rest = cells.get(self.native.width..)?;
        for (action, id) in &self.tails {
            let (cells, next) = rest.split_at_checked(id.width)?;
            if *action == Action::Send {
                sent.extend_from_slice(cells);
            }
            rest = next;
        }
        rest.is_empty().then_some(sent)
    }

    /// Writes and binds the host tails of `fields`, the sent cells in plan order.
    pub(super) fn send_tails(
        &self,
        label: &'static str,
        fields: &[F128],
        out: &mut Output,
        transcript: &mut BinaryJoltTranscript,
    ) -> Result<(), ScheduleError> {
        let mut rest = fields.get(self.native.width..).ok_or_else(shape_error)?;
        for (_, id) in (self.tails.iter()).filter(|(action, _)| *action == Action::Send) {
            let (tail, next) = rest.split_at_checked(id.width).ok_or_else(shape_error)?;
            let tail = ClearSends.send(id, tail);
            out.fields(label, &tail);
            append_output_values(transcript, &tail);
            rest = next;
        }
        rest.is_empty().then_some(()).ok_or_else(shape_error)
    }
}

pub(crate) fn device_error(error: impl Error + Send + Sync + 'static) -> BinaryJoltProverError {
    BinaryJoltProverError::Device(Box::new(error))
}

pub(super) fn capture<E>(
    degrees: &DegreeSchedule,
    outputs: usize,
    begin: impl FnOnce(
        &mut ScheduleRecorder<ClaimRecorder>,
        &mut ExtractionTranscript,
    ) -> Result<BatchPrelude<F128>, E>,
    head: &BatchPrelude<F128>,
) -> Result<(Schedule, Values), ScheduleError> {
    let schedule = extract(
        ClaimRecorder::default(),
        ClaimChannels {
            inputs: Channel::Private,
            outputs: Channel::Public,
        },
        degrees,
        &vec![F128::zero(); outputs],
        begin,
    )
    .map_err(|error| ScheduleError::Op {
        op_index: error.op_index,
        kind: error.kind,
    })?;
    let claim = schedule.batch_claim().ok_or_else(shape_error)?;
    let total = schedule.slot_counts().0 as usize;
    let mut slots = vec![None; total];
    let start = claim.inputs.start as usize;
    let len = claim.inputs.len as usize;
    let inputs = slots.get_mut(start..start + len).ok_or_else(shape_error)?;
    if inputs.len() != head.members.len() {
        return Err(shape_error());
    }
    for (slot, member) in inputs.iter_mut().zip(&head.members) {
        *slot = Some(member.input_claim);
    }
    let mut values = Values::new(slots, Vec::new());
    values
        .mark_derived(claim.inputs)
        .map_err(|_| shape_error())?;
    Ok((schedule, values))
}

pub(crate) type Receipt = (CompressedSumcheckProof<F128>, ReducedClaim, Vec<F128>);

fn device_run(
    batch: &Batch,
    ctx: &ProofContext,
    transcript: &BinaryJoltTranscript,
    values: &mut Values,
    members: &[BoundMember<'_>],
    run_span: Span,
) -> Result<Run, BinaryJoltProverError> {
    let start = EndState::capture(transcript)
        .map_err(|kind| device_error(ScheduleError::Op { op_index: 0, kind }))?;
    run_span
        .in_scope(|| batch.run(ctx, &start, values, members))
        .map_err(device_error)
}

/// The round fields a batch replays and, per computed field in absorb order,
/// whether the replay writes it.
pub(crate) type Sent = (Vec<F128>, Vec<bool>);

/// Writes every round and computed field of a batch as the device made it.
pub(in crate::backend) fn send_all(
    rounds: &[F128],
    computed: &[F128],
) -> Result<Sent, BinaryJoltProverError> {
    Ok((rounds.to_vec(), vec![true; computed.len()]))
}

/// Runs `batch` on the device, passes its round fields and computed fields
/// to `send`, and replays the fields `send` returns on the host.
pub(in crate::backend) fn run_batch(
    batch: &Batch,
    ctx: &ProofContext,
    (transcript, out, send): (
        &mut BinaryJoltTranscript,
        &mut Output,
        impl FnOnce(&[F128], &[F128]) -> Result<Sent, BinaryJoltProverError>,
    ),
    values: &mut Values,
    members: &[BoundMember<'_>],
    run_span: Span,
    replay_span: Span,
) -> Result<Receipt, BinaryJoltProverError> {
    let run = device_run(batch, ctx, transcript, values, members, run_span)?;
    let _replay = replay_span.entered();
    let reduced = replay(batch.schedule(), (transcript, out, send), values, &run)?;
    Ok(receipt(run, reduced))
}

/// [`run_batch`] on a route that [`Translated::new`] checked: the rounds and
/// the native cells pass through the clear sink under their plan identities,
/// and the replay writes the native cells.
pub(super) fn run_sent(
    batch: &Batch,
    ctx: &ProofContext,
    io: (&mut BinaryJoltTranscript, &mut Output),
    values: &mut Values,
    members: &[BoundMember<'_>],
    (run_span, replay_span): (Span, Span),
    sent: &Translated,
) -> Result<Receipt, BinaryJoltProverError> {
    sent.bound(values)?;
    let run = device_run(batch, ctx, io.0, values, members, run_span)?;
    let _replay = replay_span.entered();
    sent.replay(batch.schedule(), io, values, run)
}

impl Translated {
    pub(crate) fn replay(
        &self,
        schedule: &Schedule,
        io: (&mut BinaryJoltTranscript, &mut Output),
        values: &mut Values,
        mut run: Run,
    ) -> Result<Receipt, BinaryJoltProverError> {
        if run.records.rounds.len() != self.rounds.len() {
            return Err(device_error(shape_error()));
        }
        let wire = (run.records.rounds.iter().zip(&self.rounds))
            .flat_map(|(round, id)| ClearSends.send(id, &round.compressed).into_owned())
            .collect::<Vec<_>>();
        run.records.computed = ClearSends
            .send(&self.native, &run.records.computed)
            .into_owned();
        let reduced = replay_wire(schedule, io, values, &run, &wire, |index| {
            self.writes(index)
        })?;
        Ok(receipt(run, reduced))
    }

    /// Whether the replay writes the computed field at absorb-order `index`.
    pub(crate) fn writes(&self, index: usize) -> bool {
        index < self.native.width
    }
}

fn receipt(run: Run, reduced: ReducedClaim) -> Receipt {
    let proof = CompressedSumcheckProof {
        round_polynomials: (run.records.rounds.into_iter())
            .map(|round| CompressedPoly::new(round.compressed))
            .collect(),
        pow_nonces: run.records.nonces.into_iter().flatten().collect(),
    };
    (proof, reduced, run.records.computed)
}

/// Passes `run`'s round fields and computed fields to `send` and replays the
/// fields `send` returns on `schedule`, writing the computed fields its mask
/// selects.
pub(crate) fn replay(
    schedule: &Schedule,
    (transcript, out, send): (
        &mut BinaryJoltTranscript,
        &mut Output,
        impl FnOnce(&[F128], &[F128]) -> Result<Sent, BinaryJoltProverError>,
    ),
    values: &mut Values,
    run: &Run,
) -> Result<ReducedClaim, BinaryJoltProverError> {
    let wire = (run.records.rounds.iter())
        .flat_map(|round| round.compressed.iter().copied())
        .collect::<Vec<_>>();
    let (wire, written) = send(&wire, &run.records.computed)?;
    let write = |index: usize| written.get(index).copied().unwrap_or(false);
    replay_wire(schedule, (transcript, out), values, run, &wire, write)
}

/// Replays `wire` and `run`'s computed fields on `schedule`, writing the
/// computed fields whose absorb-order index `write` selects.
fn replay_wire(
    schedule: &Schedule,
    (transcript, out): (&mut BinaryJoltTranscript, &mut Output),
    values: &mut Values,
    run: &Run,
    wire: &[F128],
    mut write: impl FnMut(usize) -> bool,
) -> Result<ReducedClaim, BinaryJoltProverError> {
    let mut computed = (schedule.computed_slots()).zip(run.records.computed.iter().copied());
    let mut index = 0;
    replay_filtered(
        schedule,
        transcript,
        values,
        run,
        wire,
        |slot, _| {
            let (at, value) = computed.next().ok_or(Failure::UnsetValue)?;
            (slot == at).then_some(value).ok_or(Failure::UnsetValue)
        },
        (out, |source, _| {
            if source != FieldSource::Computed {
                return false;
            }
            index += 1;
            write(index - 1)
        }),
    )
    .map_err(|error| {
        device_error(ScheduleError::Op {
            op_index: error.0.op_index,
            kind: error.0.kind,
        })
    })?
    .ok_or_else(|| device_error(shape_error()))
}

#[derive(Debug)]
pub(super) struct SourceLayout {
    pair: Option<PairLayout>,
    operands: TableId<F128>,
    static_operands: TableId<F128>,
    inc: TableId<F128>,
    inc_map: TableId<F128>,
    log_t: usize,
    ram_bits: usize,
    log_bytecode: usize,
}

pub(super) struct SourceTables {
    pub(super) pair: Option<PairSource>,
    pub(super) operands: DeviceTable<F128>,
    pub(super) inc: DeviceTable<F128>,
    pub(super) trace: RamTrace,
}

impl SourceLayout {
    pub(super) fn declare(
        shape: &mut Shape,
        layout: &Layout,
        capacity: Option<usize>,
        live: RangeInclusive<u32>,
    ) -> Result<Self, ScheduleError> {
        let ram_bits = layout.log_K_ram();
        let log_t = shape.log_t() as usize;
        if !(1..=32).contains(&log_t) || !(1..=MAX_POINT_BITS).contains(&ram_bits) {
            return Err(shape_error());
        }
        let cycles = 1_usize << log_t;
        let bytecode_capacity = 1_usize
            .checked_shl(layout.log_K_bytecode() as u32)
            .ok_or_else(shape_error)?;
        let _ = shape.declare_memory_trace()?;
        Ok(Self {
            pair: capacity
                .map(|cap| PairLayout::declare(shape, cap, live.clone()))
                .transpose()?,
            operands: shape.table(cycles.div_ceil(4), live.clone())?,
            static_operands: shape.static_input(
                StaticInput::Operands,
                bytecode_capacity.div_ceil(4),
                live.clone(),
            )?,
            inc: shape.table(cycles, live.clone())?,
            inc_map: shape.table(INC_MAP_FIELDS, live)?,
            log_t,
            ram_bits,
            log_bytecode: layout.log_K_bytecode(),
        })
    }

    pub(super) fn capacity(&self) -> Option<usize> {
        self.pair.as_ref().map(PairLayout::capacity)
    }

    pub(super) fn holds(&self, families: &FamilyDescriptor) -> bool {
        let layout = families.layout();
        self.capacity() == gf_capacity(families)
            && self.ram_bits == layout.log_K_ram()
            && self.log_bytecode == layout.log_K_bytecode()
    }

    pub(super) fn prepare(
        &self,
        session: &CudaSession<'_>,
        witness: BinaryWitnessView<'_>,
        r_bit: &[F128],
        expanded: &ExpandedTrace,
    ) -> Result<SourceTables, BinaryJoltProverError> {
        let ctx = session.context();
        let cycles = 1usize << self.log_t;
        if witness.cycle_count() > cycles {
            return Err(device_error(shape_error()));
        }
        let trace = expanded
            .ram_trace()
            .filter(|trace| trace.address_bits() == self.ram_bits && trace.log_t() == self.log_t)
            .ok_or_else(|| device_error(shape_error()))?;
        let raw = expanded
            .words()
            .get(TraceLayout::inc_word())
            .filter(|table| table.len() == cycles)
            .ok_or_else(|| device_error(shape_error()))?;
        let index = expanded.index();
        if index.len() != cycles || witness.cycle_count() != cycles {
            return Err(device_error(shape_error()));
        }
        let static_words = witness.bytecode().rows();
        let pack = || {
            pack_paired_operands(static_words.iter().map(|row| {
                (
                    [row.rs1.into(), row.rs2.into(), row.rd.into()],
                    row.variant.is_some_and(|variant| variant.is_store()),
                    row.pair,
                )
            }))
        };
        let statics = match expanded.rows().and_then(|rows| rows.stream.as_ref()) {
            Some(cache) => cache.source_fields(
                ctx,
                self.static_operands,
                static_words.len().div_ceil(4),
                static_words,
                pack,
            ),
            None => upload(ctx, self.static_operands, &pack()),
        }
        .map_err(device_error)?;
        let map = self.inc_map(ctx, r_bit)?;
        let inc = lift_inc(ctx, raw, &map, self.inc).map_err(device_error)?;
        let pair = self
            .pair
            .as_ref()
            .map(|layout| layout.prepare(ctx, witness, map))
            .transpose()
            .map_err(device_error)?;
        let operands = gather_operands(
            ctx,
            index,
            &statics,
            static_words.len(),
            witness.cycle_count(),
            self.operands,
        )
        .map_err(device_error)?;
        Ok(SourceTables {
            pair,
            operands,
            inc,
            trace: trace.clone(),
        })
    }

    fn inc_map(
        &self,
        ctx: &ProofContext,
        r_bit: &[F128],
    ) -> Result<DeviceTable<F128>, BinaryJoltProverError> {
        let weights: [F128; 64] = equality_table(r_bit)?
            .try_into()
            .map_err(|_| device_error(shape_error()))?;
        let map = BitLinearMap::new(&weights);
        upload(ctx, self.inc_map, map.tables().as_flattened()).map_err(device_error)
    }
}

pub(super) fn bank_ids<const N: usize>(
    shape: &mut Shape,
    len: usize,
    live: RangeInclusive<u32>,
) -> Result<[TableId<F128>; N], ScheduleError> {
    (0..N)
        .map(|_| shape.table(len.max(1), live.clone()))
        .collect::<Result<Vec<_>, _>>()?
        .try_into()
        .map_err(|_| shape_error())
}

pub(super) fn reserve_banks<const N: usize>(
    ctx: &ProofContext,
    ids: [TableId<F128>; N],
    len: usize,
) -> Result<[DeviceTable<F128>; N], ScheduleError> {
    ids.into_iter()
        .map(|id| ctx.reserve(id, len.max(1)))
        .collect::<Result<Vec<_>, _>>()?
        .try_into()
        .map_err(|_| shape_error())
}

pub(super) fn upload(
    ctx: &ProofContext,
    id: TableId<F128>,
    values: &[F128],
) -> Result<DeviceTable<F128>, GpuError> {
    DeviceTable::from_host(ctx, id, values).map(DeviceTable::into_read_only)
}
