use crate::device::telemetry::Phase;
use binary_jolt_transcript::schedule::Output as WireOutput;
use std::sync::Arc;

use binary_jolt_arith::{Bytecode, Layout};
use binary_jolt_kernels::source::layout::TraceLayout;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::optimized::routers::router_shapes;
use binary_jolt_prover::plane::{BinaryWitnessView, DigitWord};
use binary_jolt_prover::prover::{ClearSends, CpuKernels};
use binary_jolt_prover::recorder::ClaimRecorder;
use binary_jolt_prover::stages::hosted::device::{
    BridgeGatherSpec, DeviceCompletion, DeviceMemberTerminal, DevicePrefixExit, HostedDeviceSpec,
};
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_prover::stages::router::slots::check_queued;
use binary_jolt_prover::state::{Host, ProofScope, PublishHosted, RestoreHosted, TakeHosted};
use binary_jolt_transcript::event::{Action, Message};
use binary_jolt_transcript::schedule::{
    extract, Channel, ClaimChannels, EndState, FieldSource, Op, Schedule, Values,
};
use binary_jolt_verifier::bitz::bridge::slots::{self, SlotsShape, GATHER_DEGREES};
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::proof::RouterFoldValues;
use binary_jolt_verifier::public::routes::{lane::ROW_VARIABLES, RouteTensors, ROUTERS};
use binary_jolt_verifier::stages::router::slots::{
    verify::{self, Inputs},
    Output, RouterShortLaneInputClaims, RouterSlotsBatchInputClaims, RouterSlotsBatchSumchecks,
};
use binary_jolt_verifier::stages::spartan::lane::Output as Outer;
use binary_jolt_verifier::stages::wire::Plan;
use binary_jolt_verifier::statement::{CheckedInputs, FamilyDescriptor};
use binary_jolt_verifier::transcript::PreparedTranscript;
use jolt_field::{One, Zero, F128};

use super::schedule::{error, hosted_schedule, HostedWindow};
use super::{
    device, finish_and_replay, mark_skipped, prover, seed, shape_error,
    straddle_dimensions_from_ports, values, SLOTS,
};
use crate::device::schedule::{
    bigint::MixedSlotMember,
    preparation_pool,
    router_slots::{
        validate_gather, FoldProgram, PrefixInput, ResidentGatherPlan, ResidentPrefixTables,
        RouterSlotsInputs, RouterSlotsProgram, SlotsStep, TraceOrigin,
    },
    ScheduleError, TailMode,
};
use crate::device::{DeviceTable, StreamArtifacts};
use crate::{CudaSession, Shape};

const BATCH: &str = "router.slots";

fn admit_gather<'a>(
    gather: BridgeGatherSpec<'a>,
    degrees: &[usize],
    exits: bool,
) -> Result<Option<BridgeGatherSpec<'a>>, ScheduleError> {
    validate_gather(&gather, degrees.len())?;
    Ok((exits && degrees == GATHER_DEGREES && gather.outputs.is_empty()).then_some(gather))
}

/// The plan's native input cells and each value slot's action on `job`,
/// once `job` gives the native cells their slots, the `gathers` one α and one
/// aggregate slot, and the plan's exit and outputs its computed fields at the
/// same rounds.
fn translate(
    plan: &Plan,
    job: &RouterSlotsProgram,
    gathers: usize,
) -> Result<(usize, Vec<Action>), ScheduleError> {
    if job.plan().prefix_members() != gathers {
        return Err(shape_error());
    }
    slot_actions(plan, job.schedule(), job.plan().steps(), gathers)
}

fn slot_actions(
    plan: &Plan,
    schedule: &Schedule,
    steps: &[(usize, SlotsStep)],
    gathers: usize,
) -> Result<(usize, Vec<Action>), ScheduleError> {
    let (cells, inputs) = match plan.inputs().events[..] {
        [(action, cells)] if gathers == 0 => (cells, vec![action; cells]),
        [(action, cells), (gather, count)] if count == gathers => {
            (cells, [vec![action; cells], vec![gather]].concat())
        }
        _ => return Err(shape_error()),
    };
    let range = schedule.batch_claim().ok_or_else(shape_error)?.inputs;
    let mut slots = vec![Action::Absorb; schedule.slot_counts().0 as usize];
    let start = range.start as usize;
    (slots.get_mut(start..start + inputs.len()))
        .filter(|_| range.len as usize == inputs.len())
        .ok_or_else(shape_error)?
        .copy_from_slice(&inputs);
    let mut planned =
        (plan.events().filter(|(_, id)| id.message != Message::Input)).flat_map(|(action, id)| {
            let fields = if id.message == Message::Round {
                1
            } else {
                id.width
            };
            std::iter::repeat_n((action, id.message), fields)
        });
    let mut next = |message| match planned.next() {
        Some((action, planned)) if planned == message => Ok(action),
        _ => Err(shape_error()),
    };
    for &(index, step) in steps {
        let (message, values) = match (step, schedule.ops().get(index)) {
            (SlotsStep::Round { .. }, _) if next(Message::Round)? == Action::Send => continue,
            (SlotsStep::Exit { .. }, Some(&Op::Absorb { values, .. })) => (Message::Exit, values),
            (SlotsStep::Terminal { .. }, Some(&Op::Absorb { values, .. })) => {
                (Message::Output, values)
            }
            _ => return Err(shape_error()),
        };
        for slot in values.start..values.start + values.len {
            *slots.get_mut(slot as usize).ok_or_else(shape_error)? = next(message)?;
        }
    }
    planned
        .next()
        .is_none()
        .then_some((cells, slots))
        .ok_or_else(shape_error)
}

/// The values a slot job starts from, with each skipped run derived, and
/// whether its replay sends a slot.
fn planned_values<'a>(
    schedule: &Schedule,
    claims: &[F128],
    actions: &'a [Action],
) -> Result<(Values, impl Fn(FieldSource, u32) -> bool + 'a), ScheduleError> {
    let mut values = values(schedule, claims)?;
    mark_skipped(actions, &mut values)?;
    Ok((values, |_, slot| {
        actions.get(slot as usize) == Some(&Action::Send)
    }))
}

fn has_resident_prefix(members: &[Box<dyn HostedProver>]) -> bool {
    members.iter().any(|member| {
        matches!(
            member.device_spec(),
            Some(HostedDeviceSpec::ResidentBigintPrefix(_))
        )
    })
}

enum SlotsAdmission<'a> {
    Native,
    HostGathers(Vec<BridgeGatherSpec<'a>>),
    ResidentBigintPrefix {
        members: Vec<MixedSlotMember<'a>>,
        exit_shares: usize,
    },
    Unsupported,
}

fn admit_slots_members<'a>(
    members: &'a [Box<dyn HostedProver>],
    families: &FamilyDescriptor,
) -> Result<SlotsAdmission<'a>, ScheduleError> {
    if members.is_empty() {
        return Ok(SlotsAdmission::Native);
    }
    if has_resident_prefix(members) {
        let placement = families.bigint_placement().ok_or_else(shape_error)?;
        let ported = placement.ported().count();
        let max_allowed = if ported == 0 { 0 } else { 1 + ported };
        let mut exit_shares = 0usize;
        let mut admitted = Vec::with_capacity(members.len());
        for member in members {
            match member.device_spec() {
                Some(HostedDeviceSpec::ResidentBigintPrefix(spec)) => {
                    if !member.exits()
                        || member.degrees() != GATHER_DEGREES
                        || spec.exit_fields > max_allowed
                    {
                        return Err(shape_error());
                    }
                    exit_shares = exit_shares.max(spec.exit_fields);
                    admitted.push(MixedSlotMember::ResidentBigint {
                        gather_index: spec.gather_index,
                    });
                }
                Some(HostedDeviceSpec::BridgeGather(gather)) => {
                    validate_gather(&gather, GATHER_DEGREES.len())?;
                    if !member.exits()
                        || member.degrees() != GATHER_DEGREES
                        || !gather.outputs.is_empty()
                    {
                        return Err(shape_error());
                    }
                    exit_shares = exit_shares.max(gather.exit_shares.len());
                    admitted.push(MixedSlotMember::HostGather(gather));
                }
                _ => {
                    return Err(ScheduleError::Unsupported {
                        op_index: 0,
                        op: "mixed resident bigint prefix and non-gather slot members",
                    });
                }
            }
        }
        let _ = MixedSlotMember::validate_batch(&admitted)?;
        return Ok(SlotsAdmission::ResidentBigintPrefix {
            members: admitted,
            exit_shares,
        });
    }
    let mut gathers = Vec::with_capacity(members.len());
    for member in members {
        if let Some(HostedDeviceSpec::BridgeGather(gather)) = member.device_spec() {
            gathers.extend(admit_gather(gather, member.degrees(), member.exits())?);
        }
    }
    if gathers.len() == members.len() {
        Ok(SlotsAdmission::HostGathers(gathers))
    } else {
        Ok(SlotsAdmission::Unsupported)
    }
}

enum SelectedSlots<'a> {
    Host(&'a RouterSlotsProgram, Vec<BridgeGatherSpec<'a>>),
    Bound(
        &'a RouterSlotsProgram,
        DeviceTable<F128>,
        ResidentGatherPlan,
    ),
    ResidentPending(&'a RouterSlotsProgram, Vec<MixedSlotMember<'a>>, usize),
}

enum PreparedSlots<'a> {
    Host(&'a RouterSlotsProgram, Vec<BridgeGatherSpec<'a>>),
    Bound(
        &'a RouterSlotsProgram,
        DeviceTable<F128>,
        ResidentGatherPlan,
    ),
    Resident(&'a RouterSlotsProgram, ResidentPrefixTables),
}

#[derive(Debug)]
pub(crate) struct SlotsLayout {
    pub(super) origin: TraceOrigin,
    straddle_load: bool,
    fold: Arc<FoldProgram>,
    native: RouterSlotsProgram,
    prefix: Option<RouterSlotsProgram>,
}

impl SlotsLayout {
    #[expect(clippy::too_many_arguments, reason = "explicit slot layout capacities")]
    pub(crate) fn declare_with_shares(
        shape: &mut Shape,
        layout: &Layout,
        bytecode: &Bytecode,
        prefix_members: usize,
        prefix_pairs: usize,
        prefix_shares: usize,
        straddle_load: bool,
        artifacts: Option<&mut StreamArtifacts>,
    ) -> Result<Self, ScheduleError> {
        let routes =
            Arc::new(RouteTensors::lane(layout, straddle_load).map_err(|_| shape_error())?);
        let columns = TraceLayout::new(layout);
        let shapes = router_shapes(&columns, layout, &routes).map_err(|_| shape_error())?;
        let fold = match artifacts {
            Some(cache) => cache
                .router_fold(layout, straddle_load, &shapes, &columns, bytecode.rows())
                .map_err(|_| shape_error())?,
            None => Arc::new(
                FoldProgram::from_bytecode(&shapes, &columns, bytecode.rows())
                    .map_err(|_| shape_error())?,
            ),
        };
        let relation = RouterSlotsBatchSumchecks::new(
            vec![F128::zero(); ROW_VARIABLES],
            vec![F128::zero(); shape.log_t() as usize],
            routes,
            layout,
        )
        .map_err(|_| shape_error())?;
        let native_schedule = schedule(&relation)?;
        let native = RouterSlotsProgram::declare(
            shape,
            native_schedule.clone(),
            &shapes,
            fold.fields_len(),
        )?;
        let prefix = if prefix_members == 0 {
            if prefix_shares != 0 {
                return Err(shape_error());
            }
            None
        } else {
            let fields = u32::try_from(1usize.checked_add(prefix_shares).ok_or_else(shape_error)?)
                .map_err(|_| shape_error())?;
            let window = HostedWindow::Prefix {
                rounds: GATHER_DEGREES.len(),
                fields,
            };
            let schedule = hosted_schedule(&native_schedule, window)?;
            let job = RouterSlotsProgram::declare_prefix(
                shape,
                schedule,
                &shapes,
                fold.fields_len(),
                prefix_members,
                prefix_pairs,
            )?;
            Some(job)
        };
        Ok(Self {
            origin: fold.origin().clone(),
            straddle_load,
            fold,
            native,
            prefix,
        })
    }

    fn select(
        &self,
        gathers: &[BridgeGatherSpec<'_>],
    ) -> Result<Option<&RouterSlotsProgram>, ScheduleError> {
        if gathers.is_empty() {
            return Ok(Some(&self.native));
        }
        match &self.prefix {
            Some(job) if job.accepts_prefix(gathers)? => Ok(Some(job)),
            _ => Ok(None),
        }
    }

    pub(in crate::backend) fn select_resident(
        &self,
        members: usize,
        exit_shares: usize,
    ) -> Result<&RouterSlotsProgram, ScheduleError> {
        match &self.prefix {
            Some(job) if job.accepts_resident_prefix(members, exit_shares) => Ok(job),
            _ => Err(ScheduleError::Unsupported {
                op_index: 0,
                op: "resident bigint prefix layout not declared for router.slots",
            }),
        }
    }
}

fn schedule(batch: &RouterSlotsBatchSumchecks<F128>) -> Result<Schedule, ScheduleError> {
    let claims = RouterSlotsBatchInputClaims {
        router_short: RouterShortLaneInputClaims::default(),
    };
    let challenges = batch
        .draw_challenges(&mut seed())
        .map_err(|_| shape_error())?;
    let degrees = batch.degree_schedule().map_err(|_| shape_error())?;
    extract(
        ClaimRecorder::default(),
        ClaimChannels {
            inputs: Channel::Private,
            outputs: Channel::Public,
        },
        &degrees,
        &[F128::one(); ROUTERS.len()],
        |recorder, tape| {
            batch
                .begin_batch(&claims, &challenges, recorder, tape)
                .map(|(prelude, _)| prelude)
        },
    )
    .map_err(error)
}

impl CudaSession<'_> {
    pub(crate) fn resident_slot_tables(
        &self,
        proof: ProofScope,
        families: &FamilyDescriptor,
        members: &[MixedSlotMember<'_>],
        exit_shares: usize,
    ) -> Result<ResidentPrefixTables, BinaryJoltProverError> {
        if let Some(tables) = self.take_resident_slots_prefix(proof) {
            return Ok(tables);
        }
        if let (Some(bigint), Some(layout)) = (
            self.resident_bigint_session(proof),
            self.shape.bigint_ports_for(families),
        ) {
            bigint
                .stage_slots_mixed(self, layout, members, exit_shares)
                .map_err(crate::backend::device)?;
        }
        self.take_resident_slots_prefix(proof).ok_or_else(|| {
            device(ScheduleError::Unsupported {
                op_index: 0,
                op: "resident bigint prefix tables not staged for router.slots",
            })
        })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "the CPU fallback takes the session's sink"
    )]
    pub(crate) fn prove_router_slots<
        S: BitsCommitmentScheme,
        T: PreparedTranscript,
        D: DigitWord,
    >(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        witness: BinaryWitnessView<'_>,
        transcript: &mut T,
        outer: &Outer,
        out: &mut WireOutput,
        _sends: &mut ClearSends,
    ) -> Result<Output, BinaryJoltProverError> {
        let _span = tracing::info_span!("rv64i.router.slots").entered();
        let routers = self.shape.router_layouts_for(checked.families());
        let duplex = transcript
            .device_duplex()
            .map_err(|error| BinaryJoltProverError::Device(Box::new(error)))?;
        let proof = kernels.session().proof_scope();
        let refuse_if_resident =
            |kernels: &mut CpuKernels<'_, D>,
             members: Option<Vec<Box<dyn HostedProver>>>|
             -> Result<Option<BinaryJoltProverError>, BinaryJoltProverError> {
                let members = match members {
                    Some(members) => members,
                    None => kernels
                        .apply_state(TakeHosted(Host::Slots))
                        .map_err(prover)?,
                };
                let resident = has_resident_prefix(&members);
                kernels
                    .apply_state(&mut RestoreHosted {
                        batch: Host::Slots,
                        members,
                    })
                    .map_err(prover)?;
                if resident {
                    return Ok(Some(device(ScheduleError::Unsupported {
                        op_index: 0,
                        op: "resident bigint prefix requires device router.slots",
                    })));
                }
                Ok(None)
            };
        let (Some(layout), Some(_)) = (routers.slots.as_ref(), duplex) else {
            if let Some(error) = refuse_if_resident(kernels, None)? {
                return Err(error);
            }
            return Err(self.fail_device_stage(BATCH));
        };
        if layout.straddle_load != checked.families().has_straddle_load()
            || !self.admits_router_trace(proof, &layout.origin)?
        {
            if let Some(error) = refuse_if_resident(kernels, None)? {
                return Err(error);
            }
            return Err(self.fail_device_stage(BATCH));
        }
        check_queued(kernels, &SlotsShape::new(checked)?)?;
        let members = kernels
            .apply_state(TakeHosted(Host::Slots))
            .map_err(prover)?;
        let bound_prefix = if members.is_empty() {
            None
        } else {
            self.take_resident_prefix(proof)
        };
        let selected = if let Some((fields, plan)) = bound_prefix {
            let all_exits = members
                .iter()
                .all(|member| member.exits() && member.degrees() == GATHER_DEGREES);
            match &layout.prefix {
                Some(job)
                    if all_exits
                        && plan.member_count() == members.len()
                        && plan.shares() == job.plan().prefix_shares() =>
                {
                    Ok(Some(SelectedSlots::Bound(job, fields, plan)))
                }
                _ => Ok(None),
            }
        } else {
            admit_slots_members(&members, checked.families())
                .map_err(device)
                .and_then(|admission| match admission {
                    SlotsAdmission::Native => {
                        Ok(Some(SelectedSlots::Host(&layout.native, Vec::new())))
                    }
                    SlotsAdmission::HostGathers(gathers) => layout
                        .select(&gathers)
                        .map_err(device)
                        .map(|job| job.map(|job| SelectedSlots::Host(job, gathers))),
                    SlotsAdmission::ResidentBigintPrefix {
                        members: mixed_members,
                        exit_shares,
                    } => {
                        let job = layout
                            .select_resident(mixed_members.len(), exit_shares)
                            .map_err(device)?;
                        Ok(Some(SelectedSlots::ResidentPending(
                            job,
                            mixed_members,
                            exit_shares,
                        )))
                    }
                    SlotsAdmission::Unsupported => Ok(None),
                })
        };
        let selected = match selected {
            Ok(Some(selected)) => selected,
            fallback => {
                let err = fallback.err();
                let resident = has_resident_prefix(&members);
                kernels
                    .apply_state(&mut RestoreHosted {
                        batch: Host::Slots,
                        members,
                    })
                    .map_err(prover)?;
                if let Some(error) = err {
                    return Err(error);
                }
                if resident {
                    return Err(device(ScheduleError::Unsupported {
                        op_index: 0,
                        op: "resident bigint prefix requires device router.slots",
                    }));
                }
                return Err(self.fail_device_stage(BATCH));
            }
        };
        let straddle_records = checked.families().straddle_records();
        let has_crossings = straddle_records.iter().any(Option::is_some);
        let crossings = if has_crossings {
            let ports = witness.ram_port_events();
            let ensured = self.with_router_trace(proof, |trace| {
                self.ensure_crossing_maps(proof, checked, trace, ports)
            })?;
            if let Some((maps, invocation)) = ensured.filter(|(maps, _)| {
                if maps.counted_from(ports) {
                    maps.records().map(|entry| entry.map(|(log, _)| log)) == straddle_records
                } else {
                    maps.matches_records(straddle_dimensions_from_ports(straddle_records, ports))
                }
            }) {
                Some((maps, invocation))
            } else {
                drop(selected);
                if let Some(error) = refuse_if_resident(kernels, Some(members))? {
                    return Err(error);
                }
                return Err(self.fail_device_stage(BATCH));
            }
        } else {
            None
        };
        let selected = match selected {
            SelectedSlots::Host(job, gathers) => {
                if !members.is_empty() {
                    let (fields, plan) = job
                        .stage_prefix_table(self.context(), &gathers)
                        .map_err(device)?;
                    self.publish_resident_prefix(proof, fields, plan)
                        .map_err(device)?;
                    if let Some((fields, plan)) = self.take_resident_prefix(proof) {
                        PreparedSlots::Bound(job, fields, plan)
                    } else {
                        PreparedSlots::Host(job, gathers)
                    }
                } else {
                    PreparedSlots::Host(job, gathers)
                }
            }
            SelectedSlots::Bound(job, fields, plan) => PreparedSlots::Bound(job, fields, plan),
            SelectedSlots::ResidentPending(job, mixed_members, exit_shares) => {
                match self.resident_slot_tables(
                    proof,
                    checked.families(),
                    &mixed_members,
                    exit_shares,
                ) {
                    Ok(tables) => PreparedSlots::Resident(job, tables),
                    Err(error) => {
                        drop(mixed_members);
                        kernels
                            .apply_state(&mut RestoreHosted {
                                batch: Host::Slots,
                                members,
                            })
                            .map_err(prover)?;
                        return Err(error);
                    }
                }
            }
        };
        let job = match &selected {
            PreparedSlots::Host(job, _)
            | PreparedSlots::Bound(job, _, _)
            | PreparedSlots::Resident(job, _) => *job,
        };
        let (result, hosted) = self.measure(SLOTS, || {
            let Inputs {
                batch,
                claims,
                points,
            } = verify::from_upstream(checked, outer)?;
            let (plan, _) = slots::plan(&batch, &SlotsShape::new(checked)?)?;
            let (cells, actions) = translate(&plan, job, members.len()).map_err(device)?;
            let challenges = batch
                .draw_challenges(transcript)
                .map_err(BinaryJoltVerifierError::from)?;
            crate::device::telemetry::phase(Phase::Drawn);
            let challenge = &challenges.router_short;
            let weights = batch
                .router_short
                .weights(challenge.lane_a, challenge.lane_b)?;
            let (head, _) = batch
                .begin_batch(
                    &claims,
                    &challenges,
                    &mut ClaimRecorder::default(),
                    &mut seed(),
                )
                .map_err(BinaryJoltVerifierError::from)?;
            if head.members.len() != cells {
                return Err(device(shape_error()));
            }
            let gathers = members.iter().map(|member| member.input_claim());
            let claims = (head.members.iter().map(|member| member.input_claim))
                .chain((!members.is_empty()).then(|| gathers.sum()))
                .collect::<Vec<_>>();
            let columns = weights.columns()?;
            let transcript = transcript.integer_prover_transcript();
            let start = EndState::capture(transcript)
                .map_err(|kind| device(ScheduleError::Op { op_index: 0, kind }))?;
            let (mut values, send) =
                planned_values(job.schedule(), &claims, &actions).map_err(device)?;
            let call = RouterSlotsInputs {
                r_1: batch.router_short.r_1(),
                output_weights: &columns,
                start: &start,
                values: &values,
                mode: TailMode::Graph,
            };
            let crossings_ref = crossings.as_ref().map(|(maps, inv)| (maps, *inv));
            let pool = preparation_pool().map_err(device)?;
            let (run, terminals) = self.with_router_trace(proof, |trace| {
                let submit = |prefix: PrefixInput<'_>| {
                    job.run_resident_input(
                        self.context(),
                        trace,
                        &layout.fold,
                        call,
                        (prefix, crossings_ref),
                        || {
                            if let Some(cycles) = routers.cycles.as_ref() {
                                pool.install(|| cycles.prepare_codes());
                            }
                        },
                    )
                };
                match selected {
                    PreparedSlots::Host(_, gathers) => submit(PrefixInput::Host(&gathers)),
                    PreparedSlots::Bound(_, fields, plan) => {
                        submit(PrefixInput::Bound(fields, &plan))
                    }
                    PreparedSlots::Resident(_, prefix) => submit(PrefixInput::Resident(&prefix)),
                }
            })?;
            let reduced =
                finish_and_replay(job.schedule(), transcript, &mut values, &run, out, send)
                    .map_err(device)?;
            let terminal = run
                .records
                .computed
                .get(run.records.computed.len().saturating_sub(ROUTERS.len())..)
                .ok_or_else(|| device(shape_error()))?;
            let &[variant, shift, memory, compare, branch] = terminal else {
                return Err(device(shape_error()));
            };
            let wire = RouterFoldValues {
                variant,
                shift,
                memory,
                compare,
                branch,
            };
            let claims = verify::expand(&wire);
            let points = batch
                .derive_opening_points(&reduced.point, &points)
                .map_err(BinaryJoltVerifierError::from)?;
            let output = Output::new(claims, points)?;
            let native =
                ROUTERS
                    .iter()
                    .zip(terminal)
                    .try_fold(F128::zero(), |sum, (&router, &value)| {
                        batch
                            .router_short
                            .route_weight(challenge.lane_a, challenge.lane_b, router, &output.x)
                            .map(|weight| sum + weight * value)
                    })?;
            let coeff_range = job
                .schedule()
                .batch_claim()
                .ok_or_else(|| device(shape_error()))?
                .coefficients;
            let native_count = layout
                .native
                .schedule()
                .batch_claim()
                .ok_or_else(|| device(shape_error()))?
                .coefficients
                .len;
            let coeffs = values
                .read(coeff_range)
                .map_err(|kind| device(ScheduleError::Op { op_index: 0, kind }))?;
            let ([coeff], coeffs) = coeffs
                .split_at_checked(native_count as usize)
                .ok_or_else(|| device(shape_error()))?
            else {
                return Err(device(shape_error()));
            };
            if reduced.value != *coeff * native {
                return Err(device(shape_error()));
            }
            let hosted = if members.is_empty() {
                if !coeffs.is_empty() {
                    return Err(device(shape_error()));
                }
                None
            } else {
                let &[alpha] = coeffs else {
                    return Err(device(shape_error()));
                };
                let [exit] = reduced.exits.as_slice() else {
                    return Err(device(shape_error()));
                };
                let shares = job.plan().prefix_shares();
                let prefix_computed = run
                    .records
                    .computed
                    .get(..1 + shares)
                    .ok_or_else(|| device(shape_error()))?;
                let prefix_sum: F128 = terminals.iter().copied().sum();
                if prefix_computed[0] != exit.native_claim
                    || run.records.computed.len() != 1 + shares + ROUTERS.len()
                    || terminals.len() != members.len()
                    || exit.prefix_claim != exit.native_claim + alpha * prefix_sum
                {
                    return Err(device(shape_error()));
                }
                let terminals = terminals
                    .into_iter()
                    .map(|final_claim| DeviceMemberTerminal {
                        coefficient: alpha,
                        final_claim,
                        output_claims: Vec::new(),
                        completion: DeviceCompletion::Wire,
                    })
                    .collect();
                Some((
                    reduced.point,
                    terminals,
                    exit.native_claim,
                    prefix_computed[1..].to_vec(),
                ))
            };
            Ok((output, hosted))
        })?;
        crate::device::telemetry::phase(Phase::Publication);
        if let Some((point, terminals, native_claim, exit_fields)) = hosted {
            let exit = DevicePrefixExit {
                native_claim,
                fields: &exit_fields,
            };
            let published =
                PublishHosted::from_device(Host::Slots, members, &point, terminals, Some(&exit))
                    .map_err(prover)?;
            kernels.apply_state(published).map_err(prover)?;
        }
        self.record(SLOTS);
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use binary_jolt_transcript::schedule::Failure;
    #[cfg(feature = "test-utils")]
    use std::error::Error;

    use super::*;

    // keep: (b) an invalid factor width or coefficient count cannot select CPU fallback.
    #[test]
    fn malformed_bridge_gather_does_not_fall_back() {
        let width = 1 << GATHER_DEGREES.len();
        let pair = [vec![F128::zero(); width], vec![F128::zero(); width]];
        let short = [vec![F128::zero(); width - 1], vec![F128::zero(); width]];
        for (pairs, coefficients) in [(&[pair][..], &[][..]), (&[short][..], &[F128::one()][..])] {
            let gather = BridgeGatherSpec {
                pairs,
                coefficients,
                outputs: &[],
                exit_shares: &[],
            };
            assert!(matches!(
                admit_gather(gather, &GATHER_DEGREES, true),
                Err(ScheduleError::Op {
                    kind: Failure::TableShape,
                    ..
                })
            ));
        }
    }

    // keep: (b) a well-formed gather with an output fits the CPU path.
    #[test]
    fn bridge_gather_with_output_falls_back() -> Result<(), ScheduleError> {
        let width = 1 << GATHER_DEGREES.len();
        let gather = BridgeGatherSpec {
            pairs: &[[vec![F128::zero(); width], vec![F128::zero(); width]]],
            coefficients: &[F128::one()],
            outputs: &[1],
            exit_shares: &[],
        };
        assert!(admit_gather(gather, &GATHER_DEGREES, true)?.is_none());
        Ok(())
    }

    // keep: (c) the slot route derives the native cell and the gathers'
    // aggregate slot, writes the exit and the five folds, and refuses a job
    // whose gathers, exit width or exit round differ from the plan
    #[cfg(feature = "test-utils")]
    #[test]
    fn device_slots_follow_the_plan() -> Result<(), Box<dyn Error>> {
        use binary_jolt_arith::Configuration;
        use binary_jolt_prover::test_programs::{program_fixture_under, Program};
        use binary_jolt_verifier::bitz::bridge::ports::prefix::ExitShape;
        use binary_jolt_verifier::program::ProgramMode;

        let rv64i = Configuration::RV64I;
        let (_, pp, witness) =
            program_fixture_under(Program::CountingLoop, 6, ProgramMode::Committed, rv64i);
        let (layout, log_t) = (witness.layout(), witness.trace_exponent()?.get());
        let routes = Arc::new(RouteTensors::lane(layout, false)?);
        let zeros = |n| vec![F128::zero(); n];
        let batch = RouterSlotsBatchSumchecks::new(
            zeros(ROW_VARIABLES),
            zeros(log_t.into()),
            routes,
            layout,
        )?;
        let shape = SlotsShape {
            hash: 2,
            exit: ExitShape::from(1),
            ..SlotsShape::default()
        };
        let (plan, _) = slots::plan(&batch, &shape)?;
        let mut device = Shape::new(log_t.into(), 1, Vec::new());
        let declared = SlotsLayout::declare_with_shares(
            &mut device,
            layout,
            pp.bytecode(),
            2,
            2,
            2,
            false,
            None,
        )?;
        let job = declared.prefix.as_ref().ok_or("no prefix job")?;
        let (cells, actions) = translate(&plan, job, 2)?;
        let inputs = job.schedule().batch_claim().ok_or("no claim")?.inputs;
        let computed = (job.schedule().ops().iter()).flat_map(|op| match *op {
            Op::Absorb {
                values,
                source: FieldSource::Computed,
                ..
            } => values.start..values.start + values.len,
            _ => 0..0,
        });
        let (values, send) = planned_values(job.schedule(), &[F128::zero(); 2], &actions)?;
        let sent = (0..).zip(&actions).map(|(slot, _)| slot);
        let sent = sent.filter(|&slot| send(FieldSource::Computed, slot));
        assert_eq!(cells, 1);
        assert_eq!(values.derived_ranges(), [inputs]);
        assert_eq!(inputs.len, 2);
        let mut computed = computed.collect::<Vec<_>>();
        computed.sort_unstable();
        assert_eq!(sent.collect::<Vec<u32>>(), computed);
        let exit = plan.exit().ok_or("no exit")?.1;
        assert_eq!(computed.len(), exit + ROUTERS.len());
        let mut late = job.plan().steps().to_vec();
        let exit = late
            .iter()
            .position(|(_, step)| matches!(step, SlotsStep::Exit { .. }));
        let exit = exit.ok_or("no exit")?;
        let round =
            (late.iter().skip(exit)).position(|(_, step)| matches!(step, SlotsStep::Round { .. }));
        late[exit..=exit + round.ok_or("no round")?].rotate_right(1);
        let shape_error = |result| {
            matches!(
                result,
                Err(ScheduleError::Op {
                    kind: Failure::TableShape,
                    ..
                })
            )
        };
        assert!(shape_error(slot_actions(&plan, job.schedule(), &late, 2)));
        assert!(shape_error(translate(&plan, job, 1)));
        assert!(shape_error(translate(&plan, &declared.native, 2)));
        let shape = SlotsShape {
            exit: ExitShape::from(0),
            ..shape
        };
        assert!(shape_error(translate(
            &slots::plan(&batch, &shape)?.0,
            job,
            2
        )));
        Ok(())
    }

    // keep: (a) resident bigint prefix descriptors admit on device with exit shares and refuse malformed specs without CPU fallback.
    #[cfg(feature = "test-utils")]
    #[test]
    fn resident_bigint_prefix_admits_and_rejects_malformed() -> Result<(), Box<dyn Error>> {
        use binary_jolt_arith::{Addon, Configuration};
        use binary_jolt_prover::stages::hosted::device::ResidentBigintPrefixSpec;
        use binary_jolt_prover::test_programs::{program_fixture_under, Program};
        use binary_jolt_verifier::bitz::bigint::BigintHeader;
        use binary_jolt_verifier::bitz::piop::BIGINT_CLASSES;
        use binary_jolt_verifier::program::ProgramMode;
        use jolt_poly::UnivariatePoly;
        use jolt_sumcheck::{ProveRounds, SumcheckError};

        struct TestPrefixMember {
            spec: ResidentBigintPrefixSpec,
            degrees: Vec<usize>,
            exits: bool,
        }

        impl ProveRounds<F128> for TestPrefixMember {
            fn num_rounds(&self) -> usize {
                self.degrees.len()
            }
            fn prove_round(
                &mut self,
                _: Option<F128>,
                _: usize,
                _: F128,
            ) -> Result<UnivariatePoly<F128>, SumcheckError<F128>> {
                Err(SumcheckError::backend(shape_error()))
            }
            fn finish_rounds(&mut self, _: F128) -> Result<(), SumcheckError<F128>> {
                Err(SumcheckError::backend(shape_error()))
            }
        }

        impl HostedProver for TestPrefixMember {
            fn device_spec(&self) -> Option<HostedDeviceSpec<'_>> {
                Some(HostedDeviceSpec::ResidentBigintPrefix(self.spec))
            }
            fn degrees(&self) -> &[usize] {
                &self.degrees
            }
            fn input_claim(&self) -> F128 {
                F128::zero()
            }
            fn output_claims(&self) -> Result<Vec<F128>, SumcheckError<F128>> {
                Err(SumcheckError::backend(shape_error()))
            }
            fn exits(&self) -> bool {
                self.exits
            }
        }

        let config = Configuration::RV64I.with(Addon::Xbigint);
        let (statement, pp, witness) =
            program_fixture_under(Program::CountingLoop, 6, ProgramMode::Committed, config);
        let mut counts = [0u64; BIGINT_CLASSES];
        counts[0] = 2;
        let header = BigintHeader {
            counts,
            integer_counts: Default::default(),
        };
        let checked = CheckedInputs::of_statement(
            pp.verifier(),
            &statement,
            witness.trace_exponent()?,
            witness.layout().log_K_ram() as u8,
            witness.final_pc(),
        )?
        .with_key_bigint_counts(header)?;
        let families = checked.families();
        let members: Vec<Box<dyn HostedProver>> = vec![
            Box::new(TestPrefixMember {
                spec: ResidentBigintPrefixSpec {
                    gather_index: 0,
                    exit_fields: 1,
                },
                degrees: GATHER_DEGREES.to_vec(),
                exits: true,
            }),
            Box::new(TestPrefixMember {
                spec: ResidentBigintPrefixSpec {
                    gather_index: 1,
                    exit_fields: 2,
                },
                degrees: GATHER_DEGREES.to_vec(),
                exits: true,
            }),
        ];
        assert!(matches!(
            admit_slots_members(&members, families)?,
            SlotsAdmission::ResidentBigintPrefix {
                ref members,
                exit_shares: 2
            } if members.len() == 2
        ));
        let bad_index: Vec<Box<dyn HostedProver>> = vec![Box::new(TestPrefixMember {
            spec: ResidentBigintPrefixSpec {
                gather_index: 1,
                exit_fields: 1,
            },
            degrees: GATHER_DEGREES.to_vec(),
            exits: true,
        })];
        assert!(admit_slots_members(&bad_index, families).is_err());
        let bad_shares: Vec<Box<dyn HostedProver>> = vec![Box::new(TestPrefixMember {
            spec: ResidentBigintPrefixSpec {
                gather_index: 0,
                exit_fields: 3,
            },
            degrees: GATHER_DEGREES.to_vec(),
            exits: true,
        })];
        assert!(admit_slots_members(&bad_shares, families).is_err());
        Ok(())
    }
}
