use std::ffi::c_void;
use std::ops::RangeInclusive;
use std::ptr;

use binary_jolt_transcript::schedule::{
    EndState, Failure, FieldSource, Op, RoundEncoding, RoundForm, Run, Schedule, Values,
};
use jolt_field::F128;

use super::super::hosted_records::launchers;
use super::super::outer::Slots;
use super::super::{Producer, ProducerStep, ScheduleError, SchedulePlan, TailMode};
use crate::device::ffi::{Handle, Status, SUCCESS};
use crate::device::{DeviceTable, ProofContext, Shape, TableId};

const BATCH_MAX_JOBS: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Member {
    pub(crate) offset: usize,
    pub(crate) degrees: Vec<u8>,
    pub(crate) outputs: usize,
}

impl Member {
    fn end(&self) -> usize {
        self.offset + self.degrees.len()
    }
}

#[derive(Debug)]
pub(crate) struct Batch {
    pub(super) members: Vec<Member>,
    schedule: Schedule,
    executor: SchedulePlan,
    work: TableId<F128>,
    stride: usize,
    pub(super) coefficients: Vec<usize>,
    pub(super) challenges: Vec<usize>,
    pub(super) steps: Vec<Option<Step>>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Step {
    Round { round: usize, degree: u8 },
    Outputs { first: usize, len: usize },
}

impl Batch {
    pub(crate) fn declare(
        shape: &mut Shape,
        schedule: Schedule,
        members: Vec<Member>,
        live: RangeInclusive<u32>,
    ) -> Result<Self, ScheduleError> {
        let refuse = |op| ScheduleError::at(op, Failure::ClaimShape);
        let claim = schedule.batch_claim().ok_or_else(|| refuse(0))?;
        if members.is_empty()
            || members.len() != claim.inputs.len as usize
            || claim.inputs.len != claim.coefficients.len
            || members.iter().any(|member| member.degrees.contains(&0))
        {
            return Err(refuse(0));
        }
        let mut coefficients = vec![None; members.len()];
        let mut challenges = Vec::new();
        let mut steps = vec![None; schedule.ops().len()];
        let (mut drawn, mut rounds, mut outputs, mut widest) = (0, 0, 0, 1);
        let end = members
            .iter()
            .map(Member::end)
            .max()
            .ok_or_else(|| refuse(0))?;
        // A scalar contributes its idle polynomial in every round and emits only outputs.
        if members
            .iter()
            .any(|member| member.degrees.is_empty() && member.offset != end)
        {
            return Err(refuse(0));
        }
        for (index, &op) in schedule.ops().iter().enumerate() {
            match op {
                Op::Squeeze { into } => {
                    for slot in into.start..into.start + into.len {
                        if let Some(coefficient) = slot
                            .checked_sub(claim.coefficients.start)
                            .and_then(|local| coefficients.get_mut(local as usize))
                        {
                            if rounds != 0 || coefficient.replace(drawn).is_some() {
                                return Err(refuse(index));
                            }
                        }
                        if challenges.len() < rounds {
                            challenges.push(drawn);
                        }
                        drawn += 1;
                    }
                }
                Op::AbsorbRound {
                    round,
                    form: RoundForm::Plain { degree },
                    encoding: RoundEncoding::Private,
                } => {
                    let expected = members
                        .iter()
                        .map(|member| {
                            rounds
                                .checked_sub(member.offset)
                                .and_then(|local| member.degrees.get(local).copied())
                                .unwrap_or(1)
                        })
                        .max()
                        .unwrap_or(1);
                    let degree = u8::try_from(degree).map_err(|_| refuse(index))?;
                    if round as usize != rounds
                        || challenges.len() != rounds
                        || expected > degree
                        || coefficients.iter().any(Option::is_none)
                    {
                        return Err(refuse(index));
                    }
                    widest = widest.max(degree);
                    steps[index] = Some(Step::Round {
                        round: rounds,
                        degree,
                    });
                    rounds += 1;
                }
                Op::Absorb {
                    values,
                    source: FieldSource::Computed,
                    ..
                } if values.len != 0 => {
                    if challenges.len() != rounds || end != rounds {
                        return Err(refuse(index));
                    }
                    let len = values.len as usize;
                    steps[index] = Some(Step::Outputs {
                        first: outputs,
                        len,
                    });
                    outputs += len;
                }
                Op::Absorb { .. } | Op::Label(_) | Op::Grind { .. } => {}
                _ => return Err(refuse(index)),
            }
        }
        if challenges.len() != rounds
            || end != rounds
            || outputs != members.iter().map(|member| member.outputs).sum::<usize>()
        {
            return Err(refuse(schedule.ops().len()));
        }
        let coefficients = coefficients
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| refuse(0))?;
        // The last emitted polynomial feeds trailing padding. The final field is
        // the coefficient after leading padding.
        let stride = usize::from(widest) + 2;
        let work = shape.table(stride * members.len(), live)?;
        let executor = SchedulePlan::with_fused_grinds(shape, schedule.clone())?;
        Ok(Self {
            members,
            schedule,
            executor,
            work,
            stride,
            coefficients,
            challenges,
            steps,
        })
    }

    pub(crate) fn fits(&self, schedule: &Schedule, members: &[Member]) -> bool {
        self.schedule == *schedule && self.members == members
    }

    pub(crate) fn schedule(&self) -> &Schedule {
        &self.schedule
    }

    pub(crate) fn run<'a>(
        &'a self,
        ctx: &ProofContext,
        start: &EndState,
        values: &Values,
        members: &[BoundMember<'a>],
    ) -> Result<Run, ScheduleError> {
        let claim = self
            .schedule
            .batch_claim()
            .ok_or(ScheduleError::at(0, Failure::ClaimShape))?;
        let claims = values
            .read(claim.inputs)
            .map_err(|kind| ScheduleError::at(0, kind))?;
        if members.len() != self.members.len() {
            return Err(ScheduleError::at(0, Failure::ClaimShape));
        }
        let work = ctx.reserve(self.work, self.stride * members.len())?;
        let mut inputs = Vec::from([&work]);
        for member in members {
            inputs.extend_from_slice(&member.inputs);
        }
        let producer = Composite {
            batch: self,
            claims,
            members,
            work: &work,
            inputs,
        };
        self.executor
            .prepare(ctx)?
            .run(start, values, &producer, TailMode::Auto)
    }
}

pub(crate) enum LocalStep {
    Round(usize),
    Outputs { first: usize, len: usize },
}

type Emit<'a> = dyn Fn(&Projection<'_, '_>, LocalStep) -> Result<(Status, u8), Failure> + 'a;

pub(crate) struct BoundMember<'a> {
    pub(crate) inputs: Vec<&'a DeviceTable<F128>>,
    pub(crate) emit: Box<Emit<'a>>,
}

pub(crate) struct Projection<'s, 'p> {
    step: &'s ProducerStep<'p>,
    coefficient: *const c_void,
    challenges: &'s [usize],
    previous: Option<*const c_void>,
    out: *mut c_void,
}

impl Projection<'_, '_> {
    pub(super) fn status(&self) -> *mut c_void {
        self.step.status()
    }

    pub(crate) fn previous_challenge(&self) -> Option<*const c_void> {
        self.previous
    }

    pub(crate) fn scratch(&self) -> Handle {
        self.step.scratch()
    }
}

impl Slots<&DeviceTable<F128>> for Projection<'_, '_> {
    fn index(&self) -> usize {
        self.step.index()
    }
    fn op(&self) -> Op {
        self.step.op()
    }
    fn draw(&self, draw: usize) -> Result<*const c_void, Failure> {
        if draw == 0 {
            return Ok(self.coefficient);
        }
        let challenge = *self.challenges.get(draw - 1).ok_or(Failure::UnsetValue)?;
        Slots::<&DeviceTable<F128>>::draw(self.step, challenge)
    }
    fn input(&self, table: &DeviceTable<F128>) -> Result<*const c_void, Failure> {
        self.step.input(table)
    }
    fn destination(&self) -> (*mut c_void, Handle) {
        (self.out, self.step.destination().1)
    }
}

struct Composite<'a, 'b> {
    batch: &'a Batch,
    claims: &'b [F128],
    members: &'b [BoundMember<'a>],
    work: &'b DeviceTable<F128>,
    inputs: Vec<&'b DeviceTable<F128>>,
}

impl Producer for Composite<'_, '_> {
    fn inputs(&self) -> &[&DeviceTable<F128>] {
        &self.inputs
    }

    fn check_schedule(&self, schedule: &Schedule) -> Result<(), ScheduleError> {
        if self.batch.schedule != *schedule {
            return Err(ScheduleError::ForeignSchedule);
        }
        Ok(())
    }

    fn auto_stream_rounds(&self, rounds: usize) -> Option<usize> {
        Some(rounds)
    }

    fn enqueue(&self, step: ProducerStep<'_>) -> Result<(Status, u8), Failure> {
        let batch = self.batch;
        let planned = batch
            .steps
            .get(step.index())
            .copied()
            .flatten()
            .ok_or(Failure::Sink)?;
        let (out, stream) = step.destination();
        let work = step.input(self.work)?.cast_mut();
        let bytes = size_of::<F128>();
        match planned {
            Step::Round { round, degree } => {
                // Limit the direct writer to the first `BATCH_MAX_JOBS` members so it always
                // initializes `out` before the first `add_round` flush; otherwise the first
                // flush initializes `out` (`overwrite = 1`) and later flushes accumulate.
                let direct_idx = batch
                    .members
                    .iter()
                    .take(BATCH_MAX_JOBS)
                    .position(|member| {
                        round >= member.offset
                            && round < member.end()
                            && member.degrees[round - member.offset] == degree
                            && (round + 1 < member.end() || member.end() == batch.challenges.len())
                    });
                let previous_opt = round
                    .checked_sub(1)
                    .map(|idx| Slots::<&DeviceTable<F128>>::draw(&step, batch.challenges[idx]))
                    .transpose()?;
                let previous = previous_opt.unwrap_or(ptr::null());

                // Batch every member's leading-idle scale, activation scale, and trailing-idle
                // bind before running active members so delayed members observe updated weights.
                let mut prep = BatchPrepArgs::new(previous);
                for (index, (geometry, claim)) in batch.members.iter().zip(self.claims).enumerate()
                {
                    let base = work.wrapping_byte_add(index * batch.stride * bytes);
                    let weight = base.wrapping_byte_add((batch.stride - 1) * bytes);
                    let job = if geometry.offset != 0 && round <= geometry.offset {
                        let coefficient = if round == 0 {
                            Slots::<&DeviceTable<F128>>::draw(&step, batch.coefficients[index])?
                        } else {
                            weight.cast_const()
                        };
                        let raw = claim.to_raw();
                        Some(BatchPrepJob {
                            coefficient,
                            base,
                            weight,
                            claim: [raw as u64, (raw >> 64) as u64],
                            kind: u32::from(round == geometry.offset),
                            prev_degree: 0,
                        })
                    } else if round >= geometry.end() {
                        let prev_degree = if round == geometry.end() {
                            *geometry.degrees.last().ok_or(Failure::TableShape)?
                        } else {
                            1
                        };
                        Some(BatchPrepJob {
                            coefficient: ptr::null(),
                            base,
                            weight: ptr::null_mut(),
                            claim: [0, 0],
                            kind: 2,
                            prev_degree: u32::from(prev_degree),
                        })
                    } else {
                        None
                    };
                    if let Some(job) = job {
                        prep.push(job);
                        if prep.count as usize == BATCH_MAX_JOBS {
                            let status = prep_round(&prep, stream);
                            if status != SUCCESS {
                                return Ok((status, degree));
                            }
                            prep.count = 0;
                        }
                    }
                }
                if prep.count != 0 {
                    let status = prep_round(&prep, stream);
                    if status != SUCCESS {
                        return Ok((status, degree));
                    }
                }

                // Emit active members and collect every non-direct member's round slot to sum.
                let mut add = BatchAddArgs::new(out, degree, direct_idx.is_none());
                for (index, (geometry, member)) in
                    batch.members.iter().zip(self.members).enumerate()
                {
                    let base = work.wrapping_byte_add(index * batch.stride * bytes);
                    let width = if round < geometry.offset || round >= geometry.end() {
                        1
                    } else {
                        let weight = base.wrapping_byte_add((batch.stride - 1) * bytes);
                        let coefficient =
                            Slots::<&DeviceTable<F128>>::draw(&step, batch.coefficients[index])?;
                        let projection = Projection {
                            step: &step,
                            coefficient: if geometry.offset == 0 {
                                coefficient
                            } else {
                                weight.cast_const()
                            },
                            challenges: &batch.challenges[geometry.offset..geometry.end()],
                            previous: previous_opt,
                            out: if direct_idx == Some(index) { out } else { base },
                        };
                        let local = round - geometry.offset;
                        let (status, width) = (member.emit)(&projection, LocalStep::Round(local))?;
                        if status != SUCCESS {
                            return Ok((status, degree));
                        }
                        if width != geometry.degrees[local] {
                            return Err(Failure::RoundWidth);
                        }
                        width
                    };
                    if direct_idx != Some(index) {
                        add.push(base.cast_const(), width);
                        if add.count as usize == BATCH_MAX_JOBS {
                            let status = add_round(&add, stream);
                            if status != SUCCESS {
                                return Ok((status, degree));
                            }
                            add.count = 0;
                            add.overwrite = 0;
                        }
                    }
                }
                if add.count != 0 {
                    let status = add_round(&add, stream);
                    if status != SUCCESS {
                        return Ok((status, degree));
                    }
                }
                Ok((SUCCESS, degree))
            }
            Step::Outputs { first, len } => {
                let final_challenge = batch
                    .challenges
                    .last()
                    .map(|&draw| Slots::<&DeviceTable<F128>>::draw(&step, draw))
                    .transpose()?;
                let mut output_start = 0;
                for (index, (geometry, member)) in
                    batch.members.iter().zip(self.members).enumerate()
                {
                    let start = first.max(output_start);
                    let end = (first + len).min(output_start + geometry.outputs);
                    if start < end {
                        let base = work.wrapping_byte_add(index * batch.stride * bytes);
                        let weight = base.wrapping_byte_add((batch.stride - 1) * bytes);
                        let coefficient =
                            Slots::<&DeviceTable<F128>>::draw(&step, batch.coefficients[index])?;
                        let destination = out.wrapping_byte_add((start - first) * bytes);
                        let projection = Projection {
                            step: &step,
                            coefficient: if geometry.offset == 0 {
                                coefficient
                            } else {
                                weight.cast_const()
                            },
                            challenges: &batch.challenges[geometry.offset..geometry.end()],
                            previous: final_challenge,
                            out: destination,
                        };
                        let local = LocalStep::Outputs {
                            first: start - output_start,
                            len: end - start,
                        };
                        let (status, _) = (member.emit)(&projection, local)?;
                        if status != SUCCESS {
                            return Ok((status, 0));
                        }
                    }
                    output_start += geometry.outputs;
                }
                Ok((SUCCESS, 0))
            }
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct BatchPrepJob {
    coefficient: *const c_void,
    base: *mut c_void,
    weight: *mut c_void,
    claim: [u64; 2],
    kind: u32,
    prev_degree: u32,
}

#[repr(C)]
struct BatchPrepArgs {
    previous: *const c_void,
    count: u32,
    reserved: u32,
    jobs: [BatchPrepJob; BATCH_MAX_JOBS],
}

impl BatchPrepArgs {
    fn new(previous: *const c_void) -> Self {
        Self {
            previous,
            count: 0,
            reserved: 0,
            jobs: [BatchPrepJob {
                coefficient: ptr::null(),
                base: ptr::null_mut(),
                weight: ptr::null_mut(),
                claim: [0, 0],
                kind: 0,
                prev_degree: 0,
            }; BATCH_MAX_JOBS],
        }
    }

    fn push(&mut self, job: BatchPrepJob) {
        self.jobs[self.count as usize] = job;
        self.count += 1;
    }
}

#[repr(C)]
struct BatchAddArgs {
    out: *mut c_void,
    sources: [*const c_void; BATCH_MAX_JOBS],
    source_degrees: [u8; BATCH_MAX_JOBS],
    degree: u32,
    count: u32,
    overwrite: u32,
    reserved: u32,
}

impl BatchAddArgs {
    fn new(out: *mut c_void, degree: u8, overwrite: bool) -> Self {
        Self {
            out,
            sources: [ptr::null(); BATCH_MAX_JOBS],
            source_degrees: [0; BATCH_MAX_JOBS],
            degree: u32::from(degree),
            count: 0,
            overwrite: u32::from(overwrite),
            reserved: 0,
        }
    }

    fn push(&mut self, source: *const c_void, source_degree: u8) {
        let idx = self.count as usize;
        self.sources[idx] = source;
        self.source_degrees[idx] = source_degree;
        self.count += 1;
    }
}

const _: () = assert!(size_of::<BatchPrepJob>() == 48);
const _: () = assert!(size_of::<BatchPrepArgs>() == 16 + BATCH_MAX_JOBS * 48);
const _: () = assert!(size_of::<BatchAddArgs>() == 8 + BATCH_MAX_JOBS * 8 + BATCH_MAX_JOBS + 16);

launchers! {
    "bjg_batch_prep_round" => fn prep_round_raw(BatchPrepArgs);
    "bjg_batch_add_round" => fn add_round_raw(BatchAddArgs);
}

fn prep_round(args: &BatchPrepArgs, stream: Handle) -> Status {
    // SAFETY: every member work slot and draw address is leased on this stream.
    unsafe { prep_round_raw(args, stream) }
}

fn add_round(args: &BatchAddArgs, stream: Handle) -> Status {
    // SAFETY: every source slot and destination staging buffer is leased on this stream.
    unsafe { add_round_raw(args, stream) }
}
