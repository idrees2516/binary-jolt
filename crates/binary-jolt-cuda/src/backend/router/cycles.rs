mod prove;
mod terminals;

use crate::device::telemetry::Phase;
use binary_jolt_transcript::event::{Action, ClearSends, Message, Sends};
use binary_jolt_transcript::schedule::Output as WireOutput;
use std::ffi::c_int;
use std::fmt::{Debug, Formatter, Result as FmtResult};
use std::sync::{Arc, OnceLock};

use binary_jolt_arith::straddle::Family;
use binary_jolt_arith::{Bytecode, BytecodeRow, Layout};
use binary_jolt_kernels::router::{
    cycle::{RouterRoundPlan, SparseCycleColumn},
    lift::{lift_plan_dimensions, LiftPlan},
    shape::RouterShape,
};
use binary_jolt_kernels::source::{layout::TraceLayout, trace::TraceShape, SourceDimensions};
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::optimized::routers::router_shapes;
use binary_jolt_prover::plane::DigitWord;
use binary_jolt_prover::prover::CpuKernels;
use binary_jolt_prover::recorder::{ClaimRecorder, Step};
use binary_jolt_prover::stages::hosted::device::{
    AttachedLinkSpec, CycleLinkSpec, CycleProjectionSpec, CycleTermsSpec, DeviceMemberTerminal,
    HostedDeviceSpec, NativeCyclesSpec, ResidentJoinPosition,
};
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_prover::stages::router::cycles::{
    prepare_router_cycles_device, LinkWitness, PortLinkRecords, PreparedRouterCycles,
};
use binary_jolt_prover::state::{device_outcomes, HostCycles, TakeCycles};
use binary_jolt_transcript::schedule::{
    extract, Channel, ClaimChannels, EndState, Failure, Run, Schedule, Values,
};
use binary_jolt_verifier::bitz::bridge::bigint::BigintCycleValues;
use binary_jolt_verifier::bitz::bridge::gather::CYCLE_DEGREE;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::VectorProver;
use binary_jolt_verifier::ids::Router;
use binary_jolt_verifier::proof::{LinkPresence, RouterCycleValues, RouterFoldValues};
use binary_jolt_verifier::public::routes::{
    variant_count_weights, RouteTensors, ROUTERS, SHORT_VARIABLES,
};
use binary_jolt_verifier::stages::router::{
    cycles::ports::{IncOwner, PortLinks},
    cycles::{output_claims, verify, CycleMember, CyclesShape, Output, RouterCyclesBatchSumchecks},
    slots::Output as Slots,
};
use binary_jolt_verifier::stages::spartan::lane::Output as Outer;
use binary_jolt_verifier::stages::wire::Plan;
use binary_jolt_verifier::statement::{CheckedInputs, FamilyDescriptor};
use binary_jolt_verifier::transcript::PreparedTranscript;
use jolt_field::{One, Zero, F128};
use jolt_sumcheck::GroupMemberInput;

use super::schedule::{error, hosted_schedule, HostedWindow};
use super::{device, finish_and_replay, mark_skipped, prover, seed, shape_error, values, CYCLES};
use crate::device::schedule::{
    router_cycles::{
        bridge::{BridgeError, ProjectedCycleWeights},
        hosted::{HostedCycles, HostedCyclesCapacity, HostedCyclesLayout, HostedCyclesProgram},
        CycleAttachmentProducer, HostedCycleMember, ResidentProgram, RouterCyclesImage,
        RouterCyclesInputs, RouterCyclesLayout, RouterCyclesOpening, RouterCyclesResident, DEGREE,
        ROUTER_CYCLES,
    },
    router_slots::TraceOrigin,
    ProducerStep, ScheduleError, TailMode,
};
use crate::device::{DeviceTable, StreamArtifacts};
use crate::{CudaSession, Shape};

use terminals::NativeTerminals;

const BATCH: &str = "router.cycles";

/// Resident descriptor identity matched against a staged `router.cycles` producer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResidentCycleKind {
    BigintCycle {
        log_t: usize,
        ported_classes: usize,
        sends_scalar_cells: bool,
    },
    PortLink {
        family_id: usize,
        rounds: usize,
        output_slots: usize,
    },
}

/// Device-resident producer for a `ResidentBigintCycle` or `ResidentPortLink`
/// hosted member in `router.cycles`.
pub trait ResidentCycleProducer: Send + Sync {
    fn wire_fields(&self) -> usize;

    fn bind_coefficient_draw(&self, _draw_slot: usize) -> Result<(), Failure> {
        Ok(())
    }

    fn check_fault(&self) -> Result<(), ScheduleError> {
        Ok(())
    }

    fn collect_inputs<'a>(&'a self, inputs: &mut Vec<&'a DeviceTable<F128>>);

    fn enqueue_round(
        &self,
        step: &ProducerStep<'_>,
        resident: RouterCyclesResident,
        round: usize,
        first_round_draw: usize,
        coefficient_draw: usize,
        degree: u8,
    ) -> Result<c_int, Failure>;

    fn enqueue_terminal(
        &self,
        step: &ProducerStep<'_>,
        resident: RouterCyclesResident,
        first_round_draw: usize,
        first: usize,
        len: usize,
        offset: usize,
    ) -> Result<c_int, Failure>;

    fn terminal(
        &self,
        coefficient: F128,
        wire: &[F128],
        native_wire: Option<&RouterCycleValues>,
    ) -> Result<DeviceMemberTerminal, ScheduleError>;
}

/// One staged resident producer bound to its validated descriptor kind.
pub struct ResidentCycleAttachment {
    pub kind: ResidentCycleKind,
    pub producer: Arc<dyn ResidentCycleProducer>,
}

impl Debug for ResidentCycleAttachment {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        f.debug_struct("ResidentCycleAttachment")
            .field("kind", &self.kind)
            .field("wire_fields", &self.producer.wire_fields())
            .finish()
    }
}

enum CycleProducer {
    Hosted(Box<HostedCycles>),
    Resident(Arc<dyn ResidentCycleProducer>),
    Joined {
        hosted: Box<HostedCycles>,
        producer: Arc<dyn ResidentCycleProducer>,
        hosted_before: usize,
    },
}

impl CycleProducer {
    fn wire_fields(&self) -> usize {
        match self {
            Self::Hosted(hosted) => hosted.wire_fields(),
            Self::Resident(resident) => resident.wire_fields(),
            Self::Joined {
                hosted, producer, ..
            } => hosted.wire_fields() + producer.wire_fields(),
        }
    }

    fn is_straddle_load(&self) -> bool {
        match self {
            Self::Hosted(hosted) | Self::Joined { hosted, .. } => hosted.is_straddle_load(),
            Self::Resident(_) => false,
        }
    }

    fn bind_coefficient_draw(&self, draw_slot: usize) -> Result<(), Failure> {
        match self {
            Self::Hosted(_) => Ok(()),
            Self::Resident(resident)
            | Self::Joined {
                producer: resident, ..
            } => resident.bind_coefficient_draw(draw_slot),
        }
    }

    fn check_fault(&self) -> Result<(), ScheduleError> {
        match self {
            Self::Hosted(_) => Ok(()),
            Self::Resident(resident)
            | Self::Joined {
                producer: resident, ..
            } => resident.check_fault(),
        }
    }

    fn terminal(
        &self,
        coefficient: F128,
        wire: &[F128],
        native_wire: Option<&RouterCycleValues>,
    ) -> Result<DeviceMemberTerminal, ScheduleError> {
        match self {
            Self::Hosted(hosted) => hosted.terminal(coefficient, wire),
            Self::Resident(resident) => resident.terminal(coefficient, wire, native_wire),
            Self::Joined {
                hosted,
                producer,
                hosted_before,
            } => {
                let (before, rest) = wire
                    .split_at_checked(*hosted_before)
                    .ok_or_else(shape_error)?;
                let (mid, after) =
                    (rest.split_at_checked(producer.wire_fields())).ok_or_else(shape_error)?;
                let mut terminal = hosted.terminal(coefficient, &[before, after].concat())?;
                terminal.final_claim += producer
                    .terminal(coefficient, mid, native_wire)?
                    .final_claim;
                // Both parts publish every field, so the outcome is the wire in order.
                if terminal.output_claims.len() != before.len() + after.len() {
                    return Err(shape_error());
                }
                terminal.output_claims = wire.to_vec();
                Ok(terminal)
            }
        }
    }
}

impl CycleAttachmentProducer for CycleProducer {
    fn collect_inputs<'a>(&'a self, inputs: &mut Vec<&'a DeviceTable<F128>>) {
        match self {
            Self::Hosted(hosted) => hosted.collect_inputs(inputs),
            Self::Resident(resident) => resident.collect_inputs(inputs),
            Self::Joined {
                hosted, producer, ..
            } => {
                hosted.collect_inputs(inputs);
                producer.collect_inputs(inputs);
            }
        }
    }

    fn enqueue_round(
        &self,
        step: &ProducerStep<'_>,
        resident: RouterCyclesResident,
        round: usize,
        first_round_draw: usize,
        coefficient_draw: usize,
        degree: u8,
    ) -> Result<c_int, Failure> {
        match self {
            Self::Hosted(hosted) => hosted.enqueue_round(
                step,
                resident,
                round,
                first_round_draw,
                coefficient_draw,
                degree,
            ),
            Self::Resident(producer) => producer.enqueue_round(
                step,
                resident,
                round,
                first_round_draw,
                coefficient_draw,
                degree,
            ),
            Self::Joined {
                hosted, producer, ..
            } => {
                let status = hosted.enqueue_round(
                    step,
                    resident,
                    round,
                    first_round_draw,
                    coefficient_draw,
                    degree,
                )?;
                if status != 0 {
                    return Ok(status);
                }
                producer.enqueue_round(
                    step,
                    resident,
                    round,
                    first_round_draw,
                    coefficient_draw,
                    degree,
                )
            }
        }
    }

    fn enqueue_terminal(
        &self,
        step: &ProducerStep<'_>,
        resident: RouterCyclesResident,
        first_round_draw: usize,
        first: usize,
        len: usize,
        offset: usize,
    ) -> Result<c_int, Failure> {
        match self {
            Self::Hosted(hosted) => {
                hosted.enqueue_terminal(step, resident, first_round_draw, first, len, offset)
            }
            Self::Resident(producer) => {
                producer.enqueue_terminal(step, resident, first_round_draw, first, len, offset)
            }
            Self::Joined {
                hosted,
                producer,
                hosted_before,
            } => {
                let before_end = *hosted_before;
                let mid_end = before_end
                    .checked_add(producer.wire_fields())
                    .ok_or(Failure::TableShape)?;
                let end = first.checked_add(len).ok_or(Failure::TableShape)?;
                if first < before_end {
                    let before_len = end.min(before_end) - first;
                    let status = hosted.enqueue_terminal(
                        step,
                        resident,
                        first_round_draw,
                        first,
                        before_len,
                        offset,
                    )?;
                    if status != 0 {
                        return Ok(status);
                    }
                }
                if first < mid_end && end > before_end {
                    let mid_start = first.max(before_end);
                    let mid_first = mid_start - before_end;
                    let mid_offset = offset + (mid_start - first);
                    let mid_len = end.min(mid_end) - mid_start;
                    let status = producer.enqueue_terminal(
                        step,
                        resident,
                        first_round_draw,
                        mid_first,
                        mid_len,
                        mid_offset,
                    )?;
                    if status != 0 {
                        return Ok(status);
                    }
                }
                if end > mid_end {
                    let after_start = first.max(mid_end);
                    let after_first = before_end + (after_start - mid_end);
                    let after_offset = offset + (after_start - first);
                    let after_len = end - after_start;
                    return hosted.enqueue_terminal(
                        step,
                        resident,
                        first_round_draw,
                        after_first,
                        after_len,
                        after_offset,
                    );
                }
                Ok(0)
            }
        }
    }
}

enum AdmittedCycleMember<'a> {
    Native(HostedCyclesProgram<'a>, &'a HostedCyclesLayout),
    Resident(ResidentCycleKind, usize),
    Joined(
        HostedCyclesProgram<'a>,
        &'a HostedCyclesLayout,
        ResidentCycleKind,
        usize,
        usize,
    ),
}

fn has_resident_cycle(members: &[Box<dyn HostedProver>]) -> bool {
    members.iter().any(|member| {
        matches!(
            member.device_spec(),
            Some(
                HostedDeviceSpec::ResidentBigintCycle(_)
                    | HostedDeviceSpec::JoinedResidentBigintCycle(..)
                    | HostedDeviceSpec::ResidentPortLink(_)
            )
        )
    })
}

fn has_resident_port_links(records: &[PortLinkRecords]) -> bool {
    records
        .iter()
        .any(|record| matches!(record, PortLinkRecords::Resident { .. }))
}

fn all_port_links_resident(port_links: &PortLinks, records: &[PortLinkRecords]) -> bool {
    let flags = port_links.flags.len();
    !port_links.is_empty()
        && records.len() == flags + port_links.classes.len()
        && records[..flags]
            .iter()
            .all(|record| matches!(record, PortLinkRecords::Host(_)))
        && port_links
            .classes
            .iter()
            .zip(&records[flags..])
            .all(|(link, record)| {
                matches!(
                    record,
                    PortLinkRecords::Resident { family_id, .. } if *family_id == link.family
                )
            })
}

#[derive(Debug)]
pub(crate) struct CyclesLayout {
    pub(super) origin: TraceOrigin,
    columns: Arc<TraceLayout>,
    shapes: Vec<RouterShape>,
    terminals: NativeTerminals,
    job: RouterCyclesLayout,
    pub(crate) program: Arc<ResidentProgram>,
    straddle_codes: OnceLock<Vec<F128>>,
    pub(super) binary: bool,
    hosted: Vec<(HostedCyclesCapacity, Option<HostedCyclesLayout>)>,
}

impl CyclesLayout {
    pub(super) fn prepare_codes(&self) {
        if self.terminals.has_straddle() {
            let _ = self.straddle_codes.get_or_init(|| {
                let _span = tracing::info_span!("cuda.router_cycles.straddle_codes").entered();
                HostedCyclesProgram::straddle_codes(
                    self.origin.layout.configuration(),
                    self.program.rows(),
                )
            });
        }
    }

    pub(crate) fn declare(
        shape: &mut Shape,
        layout: &Layout,
        bytecode: &Bytecode,
        families: &FamilyDescriptor,
        hosted_capacity: &[HostedCyclesCapacity],
        artifacts: Option<&mut StreamArtifacts>,
    ) -> Result<Self, ScheduleError> {
        let log_t = shape.log_t() as usize;
        let cycles = 1usize.checked_shl(shape.log_t()).ok_or_else(shape_error)?;
        let columns = Arc::new(TraceLayout::new(layout));
        let routes =
            RouteTensors::lane(layout, families.has_straddle_load()).map_err(|_| shape_error())?;
        let shapes = router_shapes(&columns, layout, &routes).map_err(|_| shape_error())?;
        let x = vec![F128::zero(); SHORT_VARIABLES];
        let batch = RouterCyclesBatchSumchecks::with_families(
            layout,
            vec![F128::zero(); log_t],
            x.clone(),
            families,
        )
        .map_err(|_| shape_error())?;
        let presence = LinkPresence::of_families(families);
        let terminals = NativeTerminals::new(
            layout,
            batch.variant.sends_advice(),
            PortLinks::default().inc_owner(presence) == Some(IncOwner::Existing),
            families.straddle_records().map(|record| record.is_some()),
        );
        let (lift, round) = plans(&shapes, &columns, cycles, bytecode.rows().len(), &x)?;
        let program = ResidentProgram::declare_with_artifacts(
            shape,
            &lift,
            &round,
            &columns,
            bytecode.rows(),
            artifacts,
        )?;
        let count_weights = terminals
            .has_straddle()
            .then(|| variant_count_weights(&x))
            .transpose()
            .map_err(|_| shape_error())?;
        let image = RouterCyclesImage::compile_resident_with_counts(
            &lift,
            &round,
            terminals.additive(),
            &columns,
            &program,
            count_weights,
        )
        .map_err(|_| shape_error())?;
        let mut openings = terminals.openings();
        let live = ROUTER_CYCLES..=ROUTER_CYCLES;
        let mut schedule = schedule(&batch, openings.len())?;
        let mut hosted = Vec::new();
        let count = hosted_capacity.len();
        if count != 0 {
            let fields = hosted_capacity
                .iter()
                .try_fold(0u32, |fields, capacity| {
                    fields.checked_add(u32::try_from(capacity.total_wire_fields()).ok()?)
                })
                .ok_or_else(shape_error)?;
            let members = u32::try_from(count).map_err(|_| shape_error())?;
            schedule = hosted_schedule(&schedule, HostedWindow::Full { members, fields })?;
            openings.resize(
                openings.len() + fields as usize,
                RouterCyclesOpening::Hosted,
            );
            for &capacity in hosted_capacity {
                let layout = (!capacity.is_resident_only())
                    .then(|| {
                        HostedCyclesLayout::declare(
                            shape,
                            log_t,
                            live.clone(),
                            capacity,
                            program.rows().len(),
                        )
                    })
                    .transpose()?;
                hosted.push((capacity, layout));
            }
        }
        let job = RouterCyclesLayout::declare(
            shape,
            schedule,
            &openings,
            image.device_fields(),
            std::array::from_fn(|member| member),
            terminals.additive(),
            live,
        )?;
        Ok(Self {
            origin: program.origin().clone(),
            columns,
            shapes,
            terminals,
            job,
            program,
            straddle_codes: OnceLock::new(),
            binary: !families.binary().is_empty(),
            hosted,
        })
    }
}

/// The bit lift and the unit-coefficient round plan at `x`.
fn plans(
    shapes: &[RouterShape],
    columns: &Arc<TraceLayout>,
    cycles: usize,
    rows: usize,
    x: &[F128],
) -> Result<(LiftPlan, RouterRoundPlan), ScheduleError> {
    let trace =
        TraceShape::<u64>::new(Arc::clone(columns), cycles, rows).map_err(|_| shape_error())?;
    let dims = SourceDimensions::from_geometry(&trace);
    let lift = lift_plan_dimensions(&dims, shapes, x).map_err(|_| shape_error())?;
    let members = (0..shapes.len())
        .map(|slot| GroupMemberInput {
            slot,
            coefficient: F128::one(),
            input_claim: F128::zero(),
        })
        .collect::<Vec<_>>();
    let round = RouterRoundPlan::new(shapes, x, &members).map_err(|_| shape_error())?;
    Ok((lift, round))
}

fn cells(steps: &[Step], message: Message) -> Vec<Action> {
    let steps = steps.iter().filter(|(_, id)| id.message == message);
    steps
        .flat_map(|&(action, id)| std::iter::repeat_n(action, id.width))
        .collect()
}

/// The device route's translation of the `router.cycles` plan, fixed before
/// the link draws: each schedule slot's action, the plan's events, and each
/// hosted member's device fields with whether its last field is the
/// device-only Inc copy of a straddle load.
pub(super) struct Translation {
    slots: Vec<Action>,
    events: Vec<Step>,
    members: Vec<(usize, bool)>,
}

impl Translation {
    /// Translates `plan` onto `schedule`, whose hosted members compute
    /// `device` fields each. The schedule's inputs are exactly the plan's.
    /// The computed terminals are the plan's outputs without the native
    /// aliases, which the device does not compute. A straddle load may
    /// compute one more field, its Inc copy, which is skipped and which the
    /// caller checks against Memory's Inc.
    pub(super) fn new(
        schedule: &Schedule,
        (shape, plan): (&CyclesShape<'_>, &Plan),
        device: &[usize],
    ) -> Result<Self, ScheduleError> {
        let events: Vec<Step> = plan.events().collect();
        let mut slots = vec![Action::Absorb; schedule.slot_counts().0 as usize];
        let inputs = schedule.batch_claim().ok_or_else(shape_error)?.inputs;
        let actions = cells(&events, Message::Input);
        if actions.len() != inputs.len as usize {
            return Err(shape_error());
        }
        for (slot, action) in (inputs.start as usize..).zip(actions) {
            *slots.get_mut(slot).ok_or_else(shape_error)? = action;
        }
        let native = shape.native();
        let outputs = cells(&events, Message::Output).into_iter().enumerate();
        let outputs = outputs.filter(|&(at, _)| native.get(at) != Some(&Action::Skip));
        let mut outputs: Vec<_> = outputs.map(|(_, action)| action).collect();
        let mut hosted = outputs.split_off(shape.native_sent()).into_iter();
        let widths: Vec<usize> = shape.widths().collect();
        if device.len() != widths.len() || hosted.len() != widths.iter().sum::<usize>() {
            return Err(shape_error());
        }
        let mut members = Vec::with_capacity(device.len());
        for ((member, width), &fields) in shape.members().zip(widths).zip(device) {
            outputs.extend(hosted.by_ref().take(width));
            let inc = match (fields.checked_sub(width), member) {
                (Some(0), _) => false,
                (Some(1), CycleMember::Straddle(Family::StraddleLoad)) => true,
                _ => return Err(shape_error()),
            };
            if inc {
                outputs.push(Action::Skip);
            }
            members.push((fields, inc));
        }
        let mut terminals = outputs.into_iter();
        for slot in schedule.computed_slots() {
            let action = terminals.next().ok_or_else(shape_error)?;
            *slots.get_mut(slot as usize).ok_or_else(shape_error)? = action;
        }
        if terminals.next().is_some() {
            return Err(shape_error());
        }
        Ok(Self {
            slots,
            events,
            members,
        })
    }

    /// Each hosted member's device fields, and whether the last is its Inc copy.
    pub(super) fn members(&self) -> &[(usize, bool)] {
        &self.members
    }

    /// Whether the replay writes `slot`: exactly the sent cells.
    pub(super) fn writes(&self, slot: usize) -> bool {
        self.slots.get(slot) == Some(&Action::Send)
    }

    /// Marks each run of skipped slots derived.
    pub(super) fn derive(&self, values: &mut Values) -> Result<(), ScheduleError> {
        mark_skipped(&self.slots, values)
    }

    /// Passes the sent input claims through the sink under the plan's events.
    pub(super) fn send_inputs(&self, claims: &mut [F128]) -> Result<(), ScheduleError> {
        let actions = cells(&self.events, Message::Input);
        if actions.len() != claims.len() {
            return Err(shape_error());
        }
        let sent = claims.iter_mut().zip(actions);
        let sent = sent.filter_map(|(claim, action)| (action == Action::Send).then_some(claim));
        send(&self.events, Message::Input, sent)
    }

    /// Passes the device run's rounds and sent terminals through the sink
    /// under the plan's events before the replay writes them.
    pub(super) fn send_run(&self, schedule: &Schedule, run: &mut Run) -> Result<(), ScheduleError> {
        let rounds = self
            .events
            .iter()
            .filter(|(_, id)| id.message == Message::Round);
        if rounds.clone().count() != run.records.rounds.len() {
            return Err(shape_error());
        }
        for ((_, id), message) in rounds.zip(&mut run.records.rounds) {
            if id.width != message.compressed.len() {
                return Err(shape_error());
            }
            message.compressed = ClearSends.send(id, &message.compressed).into_owned();
        }
        let sent = schedule
            .computed_slots()
            .map(|slot| self.writes(slot as usize));
        let cells = run.records.computed.iter_mut().zip(sent);
        send(
            &self.events,
            Message::Output,
            cells.filter_map(|(cell, sent)| sent.then_some(cell)),
        )
    }
}

/// Passes the sent cells of one message through the sink under the plan's
/// sent events, which must cover them exactly.
fn send<'a>(
    events: &[Step],
    message: Message,
    cells: impl IntoIterator<Item = &'a mut F128>,
) -> Result<(), ScheduleError> {
    let mut cells: Vec<_> = cells.into_iter().collect();
    let mut rest = cells.as_mut_slice();
    let sent = events
        .iter()
        .filter(|(a, id)| id.message == message && *a == Action::Send);
    for (_, id) in sent {
        let (run, tail) = rest
            .split_at_mut_checked(id.width)
            .ok_or_else(shape_error)?;
        let fields: Vec<_> = run.iter().map(|cell| **cell).collect();
        for (cell, sent) in run.iter_mut().zip(ClearSends.send(id, &fields).iter()) {
            **cell = *sent;
        }
        rest = tail;
    }
    rest.is_empty().then_some(()).ok_or_else(shape_error)
}

/// The native schedule over `sent` zero native cells.
fn schedule(
    batch: &RouterCyclesBatchSumchecks<F128>,
    sent: usize,
) -> Result<Schedule, ScheduleError> {
    let claims = verify::input_values(&RouterFoldValues {
        variant: F128::zero(),
        shift: F128::zero(),
        memory: F128::zero(),
        compare: F128::zero(),
        branch: F128::zero(),
    });
    let challenges = batch
        .draw_challenges(&mut seed())
        .map_err(|_| shape_error())?;
    let degrees = batch.degree_schedule().map_err(|_| shape_error())?;
    let outputs = vec![F128::zero(); sent];
    extract(
        ClaimRecorder::default(),
        ClaimChannels {
            inputs: Channel::Private,
            outputs: Channel::Public,
        },
        &degrees,
        &outputs,
        |recorder, tape| {
            batch
                .begin_batch(&claims, &challenges, recorder, tape)
                .map(|(prelude, _)| prelude)
        },
    )
    .map_err(error)
}

type CycleProjections<'a> = (
    &'a [Option<CycleProjectionSpec<'a>>],
    &'a [(usize, &'a SparseCycleColumn)],
);

fn admit_hosted_program_with_projections<'a>(
    spec: NativeCyclesSpec<'a>,
    terms: Option<CycleTermsSpec<'a>>,
    projections: Option<CycleProjections<'a>>,
    log_t: usize,
    rows: &'a [BytecodeRow],
    target: Option<&(HostedCyclesCapacity, Option<HostedCyclesLayout>)>,
    projected: Option<&ProjectedCycleWeights>,
) -> Result<Option<HostedCyclesProgram<'a>>, ScheduleError> {
    let terms = terms.ok_or_else(shape_error)?;
    let program = match HostedCyclesProgram::compile_with_projected(
        spec,
        terms,
        log_t,
        rows,
        projected,
        projections,
    ) {
        Ok(program) => program,
        Err(ScheduleError::Unsupported { .. }) => return Ok(None),
        Err(error) => return Err(error),
    };
    Ok(target
        .is_some_and(|(capacity, arena)| {
            capacity.resident_wire_fields == 0
                && arena.as_ref().is_some_and(|a| a.accepts(&program))
                && program.wire_fields() == capacity.wire_fields
        })
        .then_some(program))
}

fn admit_attached_link<'a>(
    spec: AttachedLinkSpec,
    links: Option<&'a CycleLinkSpec<'a>>,
    log_t: usize,
    layout: &Layout,
    rows: &'a [BytecodeRow],
    target: Option<&(HostedCyclesCapacity, Option<HostedCyclesLayout>)>,
    codes: Option<&'a [F128]>,
) -> Result<Option<HostedCyclesProgram<'a>>, ScheduleError> {
    let links = links.ok_or_else(shape_error)?;
    let (_, group) = links
        .groups()
        .find(|&(key, _)| key == spec.group_key)
        .ok_or_else(shape_error)?;
    let program =
        HostedCyclesProgram::from_link_group(log_t, (layout, rows), links.r_bit(), group, codes)?;
    Ok(target
        .is_some_and(|(capacity, arena)| {
            capacity.resident_wire_fields == 0
                && arena.as_ref().is_some_and(|a| a.accepts(&program))
                && program.wire_fields() == capacity.wire_fields
        })
        .then_some(program))
}

impl CyclesLayout {
    /// The translation of `plan` onto the declared schedule and hosted
    /// widths, or `None` when the declared members are not the shape's.
    fn translate(
        &self,
        shape: &CyclesShape<'_>,
        plan: &Plan,
    ) -> Result<Option<Translation>, ScheduleError> {
        if self.hosted.len() != shape.members().count() {
            return Ok(None);
        }
        let device: Vec<_> = (self.hosted.iter())
            .map(|(capacity, _)| capacity.total_wire_fields())
            .collect();
        Translation::new(self.job.schedule(), (shape, plan), &device).map(Some)
    }

    fn image(&self, x: &[F128]) -> Result<RouterCyclesImage, ScheduleError> {
        let rows = self.program.rows().len();
        let cycles = 1 << self.job.plan().log_t();
        let (lift, round) = plans(&self.shapes, &self.columns, cycles, rows, x)?;
        let additive = self.terminals.additive();
        let count_weights = self
            .terminals
            .has_straddle()
            .then(|| variant_count_weights(x))
            .transpose()
            .map_err(|_| shape_error())?;
        RouterCyclesImage::compile_resident_with_counts(
            &lift,
            &round,
            additive,
            &self.columns,
            &self.program,
            count_weights,
        )
        .map_err(|_| shape_error())
    }

    fn prepare_hosted(
        session: &CudaSession<'_>,
        programs: &[AdmittedCycleMember<'_>],
        _projected: Option<&ProjectedCycleWeights>,
        resident: Option<Vec<ResidentCycleAttachment>>,
    ) -> Result<Vec<CycleProducer>, ScheduleError> {
        let stream = session.stream.as_deref();
        let needs_resident = programs.iter().any(|member| {
            matches!(
                member,
                AdmittedCycleMember::Resident(..) | AdmittedCycleMember::Joined(..)
            )
        });
        let mut staged = if needs_resident {
            resident
                .ok_or(ScheduleError::Unsupported {
                    op_index: 0,
                    op: "resident router.cycles producers not staged",
                })?
                .into_iter()
        } else {
            Vec::new().into_iter()
        };
        let mut out = Vec::with_capacity(programs.len());
        for member in programs {
            match member {
                AdmittedCycleMember::Native(program, arena) => {
                    let hosted = arena.prepare(session.context(), program, stream)?;
                    out.push(CycleProducer::Hosted(Box::new(hosted)));
                }
                AdmittedCycleMember::Resident(expected_kind, expected_fields) => {
                    let attachment = staged.next().ok_or(ScheduleError::Unsupported {
                        op_index: 0,
                        op: "missing staged resident router.cycles producer",
                    })?;
                    if attachment.kind != *expected_kind
                        || attachment.producer.wire_fields() != *expected_fields
                    {
                        return Err(shape_error());
                    }
                    out.push(CycleProducer::Resident(attachment.producer));
                }
                AdmittedCycleMember::Joined(
                    program,
                    arena,
                    expected_kind,
                    expected_fields,
                    hosted_before,
                ) => {
                    let hosted = arena.prepare(session.context(), program, stream)?;
                    let attachment = staged.next().ok_or(ScheduleError::Unsupported {
                        op_index: 0,
                        op: "missing staged resident router.cycles producer",
                    })?;
                    if attachment.kind != *expected_kind
                        || attachment.producer.wire_fields() != *expected_fields
                    {
                        return Err(shape_error());
                    }
                    out.push(CycleProducer::Joined {
                        hosted: Box::new(hosted),
                        producer: attachment.producer,
                        hosted_before: *hosted_before,
                    });
                }
            }
        }
        if staged.next().is_some() {
            return Err(shape_error());
        }
        Ok(out)
    }

    /// The programs of the batch's hosted `members`, or `None` when one of
    /// them must run on the CPU. Resident bigint cycle and port-link
    /// descriptors never select CPU fallback.
    #[expect(
        clippy::too_many_arguments,
        reason = "validates hosted cycle specs against family descriptors, port links, and projected weights"
    )]
    fn hosted_programs_with_projections<'a>(
        &'a self,
        members: &'a [Box<dyn HostedProver>],
        terms: Option<CycleTermsSpec<'a>>,
        projections: Option<CycleProjections<'a>>,
        links: Option<&'a CycleLinkSpec<'a>>,
        log_t: usize,
        projected: Option<&ProjectedCycleWeights>,
        families: &FamilyDescriptor,
        port_links: &PortLinks,
    ) -> Result<Option<Vec<AdmittedCycleMember<'a>>>, ScheduleError> {
        let has_resident = has_resident_cycle(members);
        if members.len() != self.hosted.len() {
            if has_resident {
                return Err(ScheduleError::Unsupported {
                    op_index: 0,
                    op: "resident router.cycles member count disagrees with declared layout",
                });
            }
            return Ok(None);
        }
        let mut admitted = Vec::with_capacity(members.len());
        for (index, member) in members.iter().enumerate() {
            let target = self.hosted.get(index);
            match (member.device_spec(), target) {
                (Some(HostedDeviceSpec::ResidentBigintCycle(spec)), Some((capacity, None))) => {
                    let placement = families.bigint_placement().ok_or_else(shape_error)?;
                    let expected_fields =
                        BigintCycleValues::field_count(families).map_err(|_| shape_error())?;
                    if member.exits()
                        || spec.log_t != log_t
                        || member.degrees().len() != log_t
                        || !member
                            .degrees()
                            .iter()
                            .all(|&degree| degree == CYCLE_DEGREE)
                        || spec.ported_classes != placement.ported().count()
                        || spec.sends_scalar_cells
                            != BigintCycleValues::sends_scalar_cells(families)
                        || !capacity.is_resident_only()
                        || capacity.resident_wire_fields != expected_fields
                    {
                        return Err(shape_error());
                    }
                    admitted.push(AdmittedCycleMember::Resident(
                        ResidentCycleKind::BigintCycle {
                            log_t: spec.log_t,
                            ported_classes: spec.ported_classes,
                            sends_scalar_cells: spec.sends_scalar_cells,
                        },
                        capacity.resident_wire_fields,
                    ));
                }
                (
                    Some(HostedDeviceSpec::JoinedResidentBigintCycle(native_spec, spec, position)),
                    Some((capacity, Some(arena))),
                ) => {
                    let placement = families.bigint_placement().ok_or_else(shape_error)?;
                    let resident_wire_fields =
                        BigintCycleValues::field_count(families).map_err(|_| shape_error())?;
                    if member.exits()
                        || spec.log_t != log_t
                        || member.degrees().len() != log_t
                        || !member
                            .degrees()
                            .iter()
                            .all(|&degree| degree == CYCLE_DEGREE)
                        || spec.ported_classes != placement.ported().count()
                        || spec.sends_scalar_cells
                            != BigintCycleValues::sends_scalar_cells(families)
                    {
                        return Err(shape_error());
                    }
                    let native_terms = terms.ok_or_else(shape_error)?;
                    let has_joined = !native_spec.joined.is_empty();
                    let program = HostedCyclesProgram::compile_with_projected(
                        native_spec,
                        native_terms,
                        log_t,
                        self.program.rows(),
                        projected,
                        projections,
                    )?;
                    let hosted_before = match position {
                        ResidentJoinPosition::BeforeResident => program.wire_fields(),
                        ResidentJoinPosition::AfterResident if !has_joined => 0,
                        ResidentJoinPosition::AroundResident
                            if has_joined
                                && program.before_last() > 0
                                && program.before_last() < program.wire_fields() =>
                        {
                            program.before_last()
                        }
                        _ => return Err(shape_error()),
                    };
                    if !arena.accepts(&program)
                        || program.wire_fields() != capacity.wire_fields
                        || resident_wire_fields != capacity.resident_wire_fields
                    {
                        return Err(shape_error());
                    }
                    admitted.push(AdmittedCycleMember::Joined(
                        program,
                        arena,
                        ResidentCycleKind::BigintCycle {
                            log_t: spec.log_t,
                            ported_classes: spec.ported_classes,
                            sends_scalar_cells: spec.sends_scalar_cells,
                        },
                        resident_wire_fields,
                        hosted_before,
                    ));
                }
                (Some(HostedDeviceSpec::ResidentPortLink(spec)), Some((capacity, None))) => {
                    let link = port_links
                        .classes
                        .iter()
                        .find(|link| link.family == spec.family_id)
                        .ok_or_else(shape_error)?;
                    if member.exits()
                        || spec.rounds != log_t
                        || member.degrees().len() != log_t
                        || !member
                            .degrees()
                            .iter()
                            .all(|&degree| degree == CYCLE_DEGREE)
                        || spec.output_slots == 0
                        || spec.output_slots != link.output_slots().len()
                        || spec.r_link.len() != link.record_bits
                        || spec.reg_alphas.len() != link.registers.len()
                        || !capacity.is_resident_only()
                        || capacity.resident_wire_fields != spec.output_slots
                    {
                        return Err(shape_error());
                    }
                    admitted.push(AdmittedCycleMember::Resident(
                        ResidentCycleKind::PortLink {
                            family_id: spec.family_id,
                            rounds: spec.rounds,
                            output_slots: spec.output_slots,
                        },
                        capacity.resident_wire_fields,
                    ));
                }
                (Some(HostedDeviceSpec::NativeCycles(spec)), Some((_, Some(arena))))
                    if !member.exits()
                        && member.degrees().len() == log_t
                        && member.degrees().iter().all(|degree| *degree <= DEGREE) =>
                {
                    match admit_hosted_program_with_projections(
                        spec,
                        terms,
                        projections,
                        log_t,
                        self.program.rows(),
                        target,
                        projected,
                    )? {
                        Some(program) => admitted.push(AdmittedCycleMember::Native(program, arena)),
                        None if has_resident => {
                            return Err(ScheduleError::Unsupported {
                                op_index: 0,
                                op: "resident router.cycles batch contains unsupported native member",
                            });
                        }
                        None => return Ok(None),
                    }
                }
                (Some(HostedDeviceSpec::AttachedLink(spec)), Some((_, Some(arena))))
                    if !member.exits()
                        && member.degrees().len() == log_t
                        && member.degrees().iter().all(|degree| *degree <= DEGREE) =>
                {
                    match admit_attached_link(
                        spec,
                        links,
                        log_t,
                        &self.origin.layout,
                        self.program.rows(),
                        target,
                        self.straddle_codes.get().map(Vec::as_slice),
                    )? {
                        Some(program) => admitted.push(AdmittedCycleMember::Native(program, arena)),
                        None if has_resident => {
                            return Err(ScheduleError::Unsupported {
                                op_index: 0,
                                op: "resident router.cycles batch contains unsupported attached link",
                            });
                        }
                        None => return Ok(None),
                    }
                }
                (
                    Some(
                        HostedDeviceSpec::ResidentBigintCycle(_)
                        | HostedDeviceSpec::JoinedResidentBigintCycle(..)
                        | HostedDeviceSpec::ResidentPortLink(_),
                    ),
                    _,
                ) => return Err(shape_error()),
                _ => {
                    if has_resident {
                        return Err(ScheduleError::Unsupported {
                            op_index: 0,
                            op: "resident router.cycles batch contains unsupported member",
                        });
                    }
                    return Ok(None);
                }
            }
        }
        Ok(Some(admitted))
    }
}
