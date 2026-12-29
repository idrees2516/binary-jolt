use binary_jolt_arith::straddle::{kind_code, Pair};
use binary_jolt_arith::{Bytecode, Configuration, Layout};
use binary_jolt_isa::PortCall;
use binary_jolt_kernels::memory::ports::{RamPortError, RamPortEvents, RamPortId, RamPortWord};
use binary_jolt_prover::plane::CycleReader;
use binary_jolt_verifier::stages::memory::read::ports::RamPortFamily;
use binary_jolt_verifier::stages::memory::read::RamPortPlan;
use std::ops::Range;
use std::sync::{Arc, PoisonError};
use std::thread::{self, Builder};
use tracing::Dispatch;

use super::{
    device_error, BinaryJoltProverError, BinaryWitnessView, BitsCommitmentScheme, CheckedInputs,
    CpuKernels, CudaSession, DigitWord, ProofScope, RamPortCounts,
};
use crate::device::schedule::ram::ports::{CallCounts, PortLease};
use crate::device::{RamDigest, ReadPortScratch, StreamInputs};

#[derive(Debug, Default)]
pub(in crate::backend) struct ReadPorts {
    prepared: Option<Box<PreparedEvents>>,
    pub(super) digest: Option<RamDigest>,
    pub(in crate::backend::memory) lease: Option<PortLease>,
}

#[derive(Debug)]
struct PreparedEvents {
    scope: ProofScope,
    events: RamPortEvents,
    bytecode: Arc<Bytecode>,
    layout: Layout,
    cycles: usize,
    plan: RamPortPlan,
    encoded: Encoded,
}

impl CudaSession<'_> {
    pub(in crate::backend) fn with_read_preparation<S: BitsCommitmentScheme, D: DigitWord, R>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &CpuKernels<'_, D>,
        witness: BinaryWitnessView<'_>,
        run: impl FnOnce() -> Result<R, BinaryJoltProverError>,
    ) -> Result<R, BinaryJoltProverError> {
        let layouts = self.shape.memory_layouts_for(checked.families());
        let Some((binding, read)) = self.binding.as_ref().zip(layouts.read.as_ref()) else {
            return run();
        };
        if read.ingress.is_none() || witness.ram_port_events().is_empty() || !read.holds(checked) {
            return run();
        }
        let Ok(reader) = kernels.session().cycle_reader(witness) else {
            return run();
        };
        let plan = checked.port_plan();
        let hash = checked.continuation().is_none()
            && self.stream.is_some()
            && StreamInputs::can_cache_initial(self.context(), read.initial);
        let scratch = self.host_scratch.take_read_ports();
        // Keep CUDA and transcript access on the caller, including on a single-worker pool.
        let _overlap = tracing::info_span!("cuda.router_cycles.with_read_preparation").entered();
        let (result, outcome) = if checked.role().has_input() {
            let mut prepared = None;
            let result = rayon::in_place_scope(|scope| {
                scope.spawn(|_| {
                    let _span = tracing::info_span!("cuda.memory.read.precompute").entered();
                    // A miss repeats the checked encoding at memory.read, preserving error order.
                    let Ok(encoded) = encode_reader_reusing(&reader, plan, scratch) else {
                        return;
                    };
                    let digest = if hash {
                        RamDigest::prepare(reader.common().initial_ram())
                    } else {
                        None
                    };
                    prepared = Some((encoded, digest));
                });
                run()
            });
            (result, prepared.map(Ok))
        } else {
            let dispatch = tracing::dispatcher::get_default(Clone::clone);
            let mut digest = None;
            let (result, encoded) = rayon::in_place_scope(|pool_scope| {
                if hash {
                    let slot = &mut digest;
                    let initial_ram = reader.common().initial_ram();
                    let pool_dispatch = dispatch.clone();
                    pool_scope.spawn(move |_| {
                        tracing::dispatcher::with_default(&pool_dispatch, || {
                            let _span =
                                tracing::info_span!("cuda.memory.read.precompute.digest").entered();
                            *slot = RamDigest::prepare(initial_ram);
                        });
                    });
                }
                // Run first-chunk encoding on two dedicated off-pool threads joined before
                // exiting the pool scope, so a one-worker global pool cannot deadlock.
                thread::scope(|os_scope| {
                    let worker = Builder::new()
                        .name("read-precompute-0".into())
                        .spawn_scoped(os_scope, || {
                            tracing::dispatcher::with_default(&dispatch, || {
                                let _span =
                                    tracing::info_span!("cuda.memory.read.precompute").entered();
                                encode_two_core(&reader, plan, scratch, &dispatch)
                            })
                        });
                    let result = run();
                    let encoded = worker.ok().and_then(|handle| handle.join().ok());
                    (result, encoded)
                })
            });
            let outcome = encoded.map(|res| res.map(|enc| (enc, digest)));
            (result, outcome)
        };
        let value = match result {
            Ok(value) => value,
            Err(error) => {
                if let Some(outcome) = outcome {
                    let recycled = match outcome {
                        Ok((encoded, _)) => ReadPortScratch {
                            records: encoded.records,
                            deltas: encoded.deltas,
                        },
                        Err(scratch) => scratch,
                    };
                    self.host_scratch.return_read_ports(recycled);
                }
                return Err(error);
            }
        };
        if let Some(outcome) = outcome {
            match outcome {
                Ok((encoded, digest)) => {
                    let mut ports = binding
                        .ram_ports
                        .lock()
                        .unwrap_or_else(PoisonError::into_inner);
                    ports.prepared = Some(Box::new(PreparedEvents {
                        scope: kernels.session().proof_scope(),
                        events: witness.ram_port_events().clone(),
                        bytecode: Arc::clone(witness.bytecode()),
                        layout: witness.layout().clone(),
                        cycles: witness.cycle_count(),
                        plan: plan.clone(),
                        encoded,
                    }));
                    ports.digest = digest;
                }
                Err(scratch) => self.host_scratch.return_read_ports(scratch),
            }
        }
        Ok(value)
    }

    pub(super) fn take_read_events(
        &self,
        scope: ProofScope,
        witness: BinaryWitnessView<'_>,
        plan: &RamPortPlan,
    ) -> Option<Encoded> {
        let prepared = self
            .binding
            .as_ref()?
            .ram_ports
            .lock()
            .ok()?
            .prepared
            .take()?;
        if prepared.scope == scope
            && &prepared.plan == plan
            && prepared.events.shares_source(witness.ram_port_events())
            && Arc::ptr_eq(&prepared.bytecode, witness.bytecode())
            && prepared.layout == *witness.layout()
            && prepared.cycles == witness.cycle_count()
        {
            Some(prepared.encoded)
        } else {
            self.return_read_port_buffers(prepared.encoded.records, prepared.encoded.deltas);
            None
        }
    }

    pub(super) fn take_read_port_scratch(&self) -> ReadPortScratch {
        self.host_scratch.take_read_ports()
    }

    pub(super) fn return_read_port_buffers(&self, records: Vec<[u64; 6]>, deltas: Vec<u64>) {
        self.host_scratch
            .return_read_ports(ReadPortScratch { records, deltas });
    }
}

#[derive(Debug)]
pub(super) struct Encoded {
    pub(super) records: Vec<[u64; 6]>,
    pub(super) deltas: Vec<u64>,
    pub(super) calls: CallCounts,
    pub(super) counts: RamPortCounts,
}

struct EncodeState {
    configuration: Configuration,
    records: Vec<[u64; 6]>,
    deltas: Vec<u64>,
    calls: Vec<(PortCall, u32)>,
    counts: RamPortCounts,
}

impl EncodeState {
    fn new(
        configuration: Configuration,
        plan: &RamPortPlan,
        records: Vec<[u64; 6]>,
        deltas: Vec<u64>,
    ) -> Self {
        let calls = plan
            .families()
            .iter()
            .flat_map(|family| family.lowering.flavours())
            .filter(|flavour| flavour.active)
            .map(|flavour| (flavour.call, 0_u32))
            .collect();
        let writer_families = plan.writers().count();
        let counts = RamPortCounts {
            families: plan.families().len(),
            writer_families,
            protected: writer_families != 0,
            ..RamPortCounts::default()
        };
        Self {
            configuration,
            records,
            deltas,
            calls,
            counts,
        }
    }

    fn into_scratch(self) -> ReadPortScratch {
        ReadPortScratch {
            records: self.records,
            deltas: self.deltas,
        }
    }

    fn encode_record<D: DigitWord>(
        &mut self,
        reader: &CycleReader<'_, D>,
        family: &RamPortFamily,
        cycle: usize,
        words: &[RamPortWord],
        id: RamPortId,
    ) -> Result<(), BinaryJoltProverError> {
        let fetch = reader.port_fetch(cycle)?;
        let tag = u64::from(u32::try_from(cycle).map_err(|_| RamPortError::Capacity)?);
        let record = if let Some(crossing) = family.lowering.straddle_family() {
            let invalid = || RamPortError::Straddle { cycle };
            let [low, high] = words else {
                return Err(invalid().into());
            };
            let kind = fetch
                .variant
                .line_for(self.configuration)
                .access
                .and_then(|access| access.kind)
                .ok_or_else(invalid)?;
            let offset = fetch.pos & 7;
            if !crossing.pairs().contains(&Pair { kind, offset })
                || fetch.ram_index != low.address as u64
                || high.id != (RamPortId { lane: 1, ..id })
                || high.address != low.address + 1
                || words
                    .iter()
                    .any(|word| word.access.delta().is_some() != family.writes)
            {
                return Err(invalid().into());
            }
            self.counts.writers += usize::from(family.writes) * words.len();
            let code = kind_code(kind).ok_or_else(invalid)?;
            [
                tag | (u64::from(code) << 32) | (u64::from(offset) << 40),
                low.address as u64,
                low.access.old().ok_or_else(invalid)?,
                high.access.old().ok_or_else(invalid)?,
                low.access.delta().unwrap_or(0),
                high.access.delta().unwrap_or(0),
            ]
        } else {
            let (call, live) = self
                .calls
                .iter_mut()
                .find(|(call, _)| u64::from(call.advice_code()) == fetch.fetched.imm)
                .ok_or(RamPortError::Shape)?;
            if RamPortPlan::family(*call) != id.family {
                return Err(RamPortError::Shape.into());
            }
            *live += 1;
            let start = self.deltas.len();
            let [a, b, c] = call_bases(*call, id, words, &mut self.deltas)?;
            self.counts.writers += self.deltas.len() - start;
            [
                tag | (fetch.fetched.imm << 32) | (1 << 63),
                a,
                b,
                c,
                start as u64,
                id.record as u64,
            ]
        };
        self.counts.occurrences += words.len();
        self.counts.writer_groups += usize::from(family.writes);
        self.records.push(record);
        Ok(())
    }
}

struct HeadHalf {
    state: EncodeState,
    ranks: Vec<usize>,
}

struct TailHalf {
    state: EncodeState,
    first_ranks: Vec<Option<usize>>,
}

// Crossing deltas are inline. Calls index a separate stream in writing-port order,
// including zero deltas, as consumed by port_emit in ram/ports.cuh.
#[cfg(all(test, feature = "cuda", feature = "test-utils"))]
pub(super) fn encode<D: DigitWord>(
    kernels: &CpuKernels<'_, D>,
    witness: BinaryWitnessView<'_>,
    plan: &RamPortPlan,
) -> Result<Encoded, BinaryJoltProverError> {
    encode_reusing(kernels, witness, plan, ReadPortScratch::default())
}

pub(super) fn encode_reusing<D: DigitWord>(
    kernels: &CpuKernels<'_, D>,
    witness: BinaryWitnessView<'_>,
    plan: &RamPortPlan,
    scratch: ReadPortScratch,
) -> Result<Encoded, BinaryJoltProverError> {
    let reader = kernels
        .session()
        .cycle_reader(witness)
        .map_err(device_error)?;
    encode_reader_reusing(&reader, plan, scratch)
}

fn encode_reader_reusing<D: DigitWord>(
    reader: &CycleReader<'_, D>,
    plan: &RamPortPlan,
    scratch: ReadPortScratch,
) -> Result<Encoded, BinaryJoltProverError> {
    let witness = reader.common();
    let expected_records = witness.ram_port_events().record_count();
    let expected_deltas = witness.ram_port_events().word_count();
    let ReadPortScratch {
        mut records,
        mut deltas,
    } = scratch;
    records.clear();
    if records.capacity() < expected_records {
        records.reserve_exact(expected_records);
    }
    deltas.clear();
    if deltas.capacity() < expected_deltas {
        deltas.reserve(expected_deltas);
    }
    let mut state = EncodeState::new(witness.layout().configuration(), plan, records, deltas);
    let mut ranks = vec![0; plan.families().len()];
    for (cycle, words) in witness.ram_port_events().records() {
        let id = words.first().ok_or(RamPortError::Shape)?.id;
        let (family, rank) = plan
            .families()
            .iter()
            .zip(&mut ranks)
            .find(|(family, _)| family.id == id.family)
            .ok_or(RamPortError::Shape)?;
        if id.record != *rank || id.port != 0 || id.lane != 0 {
            return Err(RamPortError::Shape.into());
        }
        *rank += 1;
        state.encode_record(reader, family, cycle, words, id)?;
    }
    finish_head(HeadHalf { state, ranks }).map_err(|(err, _)| err)
}

fn finish_head(mut head: HeadHalf) -> Result<Encoded, (BinaryJoltProverError, ReadPortScratch)> {
    head.state.counts.groups = head.state.records.len();
    head.state.counts.cycles = head.state.records.len();
    let calls = match CallCounts::new(&head.state.calls) {
        Ok(calls) => calls,
        Err(err) => return Err((device_error(err), head.state.into_scratch())),
    };
    Ok(Encoded {
        records: head.state.records,
        deltas: head.state.deltas,
        calls,
        counts: head.state.counts,
    })
}

fn encode_range_head<D: DigitWord>(
    reader: &CycleReader<'_, D>,
    plan: &RamPortPlan,
    range: Range<usize>,
    reserve_records: usize,
    scratch: ReadPortScratch,
) -> Result<HeadHalf, (BinaryJoltProverError, ReadPortScratch)> {
    let witness = reader.common();
    let events = witness.ram_port_events();
    let ReadPortScratch {
        mut records,
        mut deltas,
    } = scratch;
    records.clear();
    if records.capacity() < reserve_records {
        records.reserve_exact(reserve_records);
    }
    let expected_deltas = events.word_count();
    deltas.clear();
    if deltas.capacity() < expected_deltas {
        deltas.reserve(expected_deltas);
    }
    let mut state = EncodeState::new(witness.layout().configuration(), plan, records, deltas);
    let mut ranks = vec![0; plan.families().len()];
    for index in range {
        let Some((cycle, words)) = events.record_at(index) else {
            return Err((RamPortError::Shape.into(), state.into_scratch()));
        };
        let Some(first) = words.first() else {
            return Err((RamPortError::Shape.into(), state.into_scratch()));
        };
        let id = first.id;
        let Some((family, rank)) = plan
            .families()
            .iter()
            .zip(&mut ranks)
            .find(|(family, _)| family.id == id.family)
        else {
            return Err((RamPortError::Shape.into(), state.into_scratch()));
        };
        if id.record != *rank || id.port != 0 || id.lane != 0 {
            return Err((RamPortError::Shape.into(), state.into_scratch()));
        }
        *rank += 1;
        if let Err(err) = state.encode_record(reader, family, cycle, words, id) {
            return Err((err, state.into_scratch()));
        }
    }
    Ok(HeadHalf { state, ranks })
}

fn encode_range_tail<D: DigitWord>(
    reader: &CycleReader<'_, D>,
    plan: &RamPortPlan,
    range: Range<usize>,
) -> Result<TailHalf, BinaryJoltProverError> {
    let witness = reader.common();
    let events = witness.ram_port_events();
    let records = Vec::with_capacity(range.len());
    let mut state = EncodeState::new(witness.layout().configuration(), plan, records, Vec::new());
    let mut first_ranks = vec![None; plan.families().len()];
    let mut next_ranks = vec![0_usize; plan.families().len()];
    for index in range {
        let (cycle, words) = events.record_at(index).ok_or(RamPortError::Shape)?;
        let id = words.first().ok_or(RamPortError::Shape)?.id;
        let (family, (first_rank, next_rank)) = plan
            .families()
            .iter()
            .zip(first_ranks.iter_mut().zip(&mut next_ranks))
            .find(|(family, _)| family.id == id.family)
            .ok_or(RamPortError::Shape)?;
        if id.port != 0 || id.lane != 0 {
            return Err(RamPortError::Shape.into());
        }
        if first_rank.is_none() {
            *first_rank = Some(id.record);
            *next_rank = id.record.checked_add(1).ok_or(RamPortError::Shape)?;
        } else {
            if id.record != *next_rank {
                return Err(RamPortError::Shape.into());
            }
            *next_rank = next_rank.checked_add(1).ok_or(RamPortError::Shape)?;
        }
        state.encode_record(reader, family, cycle, words, id)?;
    }
    Ok(TailHalf { state, first_ranks })
}

fn merge_encoded_halves(
    mut head: HeadHalf,
    mut tail: TailHalf,
) -> Result<Encoded, ReadPortScratch> {
    for (&head_count, &tail_first) in head.ranks.iter().zip(&tail.first_ranks) {
        if tail_first.is_some_and(|first| first != head_count) {
            return Err(head.state.into_scratch());
        }
    }
    let delta_offset = head.state.deltas.len() as u64;
    if delta_offset != 0 {
        for [tag, _, _, _, start, _] in &mut tail.state.records {
            if *tag & (1 << 63) != 0 {
                let Some(shifted) = start.checked_add(delta_offset) else {
                    return Err(head.state.into_scratch());
                };
                *start = shifted;
            }
        }
    }
    for ((_, left), (_, right)) in head.state.calls.iter_mut().zip(&tail.state.calls) {
        let Some(sum) = left.checked_add(*right) else {
            return Err(head.state.into_scratch());
        };
        *left = sum;
    }
    head.state.records.extend_from_slice(&tail.state.records);
    head.state.deltas.extend_from_slice(&tail.state.deltas);
    head.state.counts.occurrences += tail.state.counts.occurrences;
    head.state.counts.writers += tail.state.counts.writers;
    head.state.counts.writer_groups += tail.state.counts.writer_groups;
    finish_head(head).map_err(|(_, scratch)| scratch)
}

fn encode_two_core<D: DigitWord>(
    reader: &CycleReader<'_, D>,
    plan: &RamPortPlan,
    scratch: ReadPortScratch,
    dispatch: &Dispatch,
) -> Result<Encoded, ReadPortScratch> {
    let total = reader.common().ram_port_events().record_count();
    if total < 2 {
        // A miss repeats the checked encoding at memory.read, preserving error order.
        let head = encode_range_head(reader, plan, 0..total, total, scratch)
            .map_err(|(_, scratch)| scratch)?;
        return finish_head(head).map_err(|(_, scratch)| scratch);
    }
    let mid = total / 2;
    let (left, right) = thread::scope(|scope| {
        let right_worker = Builder::new()
            .name("read-precompute-1".into())
            .spawn_scoped(scope, || {
                tracing::dispatcher::with_default(dispatch, || {
                    encode_right_half(reader, plan, mid..total)
                })
            });
        let left = {
            let _span = tracing::info_span!("cuda.memory.read.precompute.half0").entered();
            encode_range_head(reader, plan, 0..mid, total, scratch)
        };
        let right = match right_worker {
            Ok(handle) => handle.join().ok(),
            Err(_) => Some(encode_right_half(reader, plan, mid..total)),
        };
        (left, right)
    });
    let head = left.map_err(|(_, scratch)| scratch)?;
    match right {
        Some(Ok(tail)) => merge_encoded_halves(head, tail),
        Some(Err(_)) | None => Err(head.state.into_scratch()),
    }
}

fn encode_right_half<D: DigitWord>(
    reader: &CycleReader<'_, D>,
    plan: &RamPortPlan,
    range: Range<usize>,
) -> Result<TailHalf, BinaryJoltProverError> {
    let _span = tracing::info_span!("cuda.memory.read.precompute.half1").entered();
    encode_range_tail(reader, plan, range)
}

fn call_bases(
    call: PortCall,
    id: RamPortId,
    mut words: &[RamPortWord],
    deltas: &mut Vec<u64>,
) -> Result<[u64; 3], RamPortError> {
    let mut bases = [0; 3];
    for (port, abi) in call.ports().enumerate() {
        let (lanes, rest) = words
            .split_at_checked(abi.words)
            .ok_or(RamPortError::Shape)?;
        words = rest;
        bases[port] = lanes.first().ok_or(RamPortError::Shape)?.address as u64;
        for (lane, word) in lanes.iter().enumerate() {
            if word.id != (RamPortId { port, lane, ..id })
                || word.access.delta().is_some() != abi.access.writes()
            {
                return Err(RamPortError::Shape);
            }
            if let Some(delta) = word.access.delta() {
                deltas.push(delta);
            }
        }
    }
    if !words.is_empty() {
        return Err(RamPortError::Shape);
    }
    Ok(bases)
}
