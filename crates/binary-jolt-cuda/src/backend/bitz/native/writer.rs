//! One device transcript, interrupted only to commit the WHIR rows.
use self::submit::Launch;
#[cfg(feature = "cuda")]
use super::messages::ForestWriter;
use super::*;
use crate::backend::bitz::shared::Shared;
#[cfg(feature = "cuda")]
use crate::backend::bitz::shared::SharedTickHandle;
use crate::backend::memory::replay_verifier;
use crate::backend::{outer::sparse::JointOuter, CudaAuxiliaryCommitted};
use crate::bitz::aux_reduce::records_projection::PlacedM;
use crate::bitz::tree::folded::{writer_basis, BatchPlan, ForestLease};
use crate::bitz::{compact::Geometry, query::QueryGeometry};
use crate::device::encoding::{from_limbs, limbs};
use crate::device::telemetry::{self, Producer, Stage};
#[cfg(feature = "cuda")]
use crate::keccak_gkr::{
    SharedTickPlan, SHARED_MAX_BITZ, SHARED_MAX_ROUNDS, SHARED_RECEIPT_CHALLENGES_OFFSET,
    SHARED_RECEIPT_SELECTOR_OFFSET,
};
use binary_jolt_integer::SMALL_PRIMES;
#[cfg(feature = "cuda")]
use binary_jolt_prover::bitz::exponent::lent;
use binary_jolt_prover::bitz::front::{AuxiliaryCommitted, IntegerRun, PlacedGeometry};
use binary_jolt_prover::prover::bigint::SharedKeccakDriver;
#[cfg(feature = "cuda")]
use binary_jolt_transcript::event::ClearSends;
use binary_jolt_transcript::schedule::{EndState, Output};
#[cfg(feature = "cuda")]
use binary_jolt_transcript::sumcheck::append_scheduled_round;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::bitz::exponent::{
    batch::{BatchLayer, ARITY, ARITY_LOG},
    gkr::{child_point, combine_children},
    proof::{ExponentSend, ProofWriter},
};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::chains::Tick;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::grinding::VectorProver;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::transcript::{absorb, bind_derived_clear_hook, Fields128};
use binary_jolt_verifier::{
    bitz::{
        exponent::batch::Batch,
        plan::{BitzVersion, Schedule, WorkWeights},
        prime::PrimeError,
    },
    transcript::BinaryJoltTranscript,
};
use jolt_field::{One, Zero};
use jolt_transcript::{FieldTranscript, Transcript};
pub(in crate::backend) mod submit;
#[cfg(all(test, feature = "test-utils"))]
mod tests;

include!(concat!(env!("OUT_DIR"), "/prime_meter.rs"));

#[derive(Default)]
#[repr(C)]
struct FrontPlan {
    ticket: u64,
    generation: u64,
    source: u64,
    scatter: ScatterReceipt,
    tape: u64,
    retired: u64,
    bits: BitzBitViewArgs,
    placed: PlacedM,
    catalogue: u64,
    windows: u64,
    classes: u64,
    jobs: [u64; 7],
    fq: u64,
    fq_fields: u64,
    subsets: u64,
    subset_fields: u64,
    terminal: u64,
    terminal_fields: u64,
    auxiliary: u64,
    auxiliary_words: u64,
    slots: u64,
    bits_log: u64,
    equation_slots: u64,
    levels: u64,
    native_count: u64,
    wide_count: u64,
    wide_words: u64,
    dimensions: [u32; 8],
    row_log: [u32; 8],
    prices: [[u64; 2]; 4],
    absorb_pos: u64,
    squeeze_pos: u64,
    tiles: u64,
    outer_pairs: u64,
}
const _: () = assert!(size_of::<FrontPlan>() == 592);
#[repr(C)]
struct ForestArgs {
    batch: [u64; 7],
    split: [u64; 4],
    split_fields: [u64; 4],
    tape: u64,
    basis: u64,
    bytes: u64,
}
#[expect(unsafe_code, reason = "query compiled CUDA storage sizes")]
unsafe extern "C" {
    fn binary_jolt_bitz_front_size() -> u64;
    fn binary_jolt_bitz_forest_size(pieces: u32) -> u64;
}
#[cfg(feature = "cuda")]
const OP_ROOTS: u32 = 2;
#[cfg(feature = "cuda")]
const SHARED_TICK_BIT: u64 = 1u64 << 63;
type Table = DeviceTable<F128>;
fn address(t: &Table) -> u64 {
    t.device().addr() as u64
}
fn len(t: &Table) -> u64 {
    t.len() as u64
}
fn checkpoint(t: &BinaryJoltTranscript) -> Result<[F128; 13], BitzError> {
    let state = EndState::capture(t).map_err(|_| BitzError::ScheduleReceipt)?;
    let mut lanes = [0; 26];
    lanes[..25].copy_from_slice(&state.lanes);
    lanes[25] = state.absorb_pos as u64 | ((state.squeeze_pos as u64) << 32);
    Ok(std::array::from_fn(|i| {
        from_limbs([lanes[2 * i], lanes[2 * i + 1]])
    }))
}

#[derive(Debug)]
pub(super) struct Layout {
    storage: [(TableId<F128>, usize); 6],
    sites: Vec<F128>,
    basis: Vec<F128>,
    pieces: usize,
}
const TAPE: usize = 31;
impl Layout {
    #[expect(unsafe_code, reason = "query the compiled CUDA storage layout")]
    pub(super) fn declare(
        shape: &mut Shape,
        integer: &IntegerLayout,
        plan: &BitzPlan,
        pieces: usize,
    ) -> Result<Self, BitzError> {
        let sites = messages::sites(plan)?;
        let basis = writer_basis().map_err(BitzError::Device)?;
        let pieces32 = u32::try_from(pieces).map_err(|_| BitzError::Shape)?;
        // SAFETY: both functions return byte extents without accessing memory.
        let (front, node) = unsafe {
            (
                binary_jolt_bitz_front_size(),
                binary_jolt_bitz_forest_size(pieces32),
            )
        };
        let messages = 5
            + 3 * (integer.log_slots() + integer.log_bits() + integer.equation_slots())
            + Batch::new(&plan.schedule.levels).sent_values() as usize
            + sites.len()
            + pieces;
        let mut slot = |n: usize| Ok::<_, BitzError>((shape.table(n, BITZ_FRONT..=BITZ_FRONT)?, n));
        let storage = [
            slot(front.div_ceil(16) as usize)?,
            slot(node.div_ceil(16) as usize)?,
            slot(TAPE)?,
            slot(messages)?,
            slot(sites.len().max(1))?,
            slot(basis.len())?,
        ];
        Ok(Self {
            storage,
            sites,
            basis,
            pieces,
        })
    }
}
pub(super) type Scatter<'a> =
    dyn FnMut(PayloadWriter<'_>, Option<PayloadWriter<'_>>) -> Result<(), BitzError> + 'a;

pub(super) struct ArithmeticWriter<'a, 'k> {
    pub(super) layouts: &'a BitzLayouts,
    pub(super) ctx: &'a ProofContext,
    pub(super) source: CompactSource,
    pub(super) transcript: &'a mut BinaryJoltTranscript,
    pub(super) wire: &'a mut Output,
    pub(super) scatter: &'a mut Scatter<'a>,
    pub(super) keccak: Option<Shared<'a, 'k>>,
    pub(super) vectors: Option<&'a mut VectorProver>,
}
impl ArithmeticReplay<IntegerRun> for ArithmeticWriter<'_, '_> {
    fn scatter(
        &mut self,
        payloads: (PayloadWriter<'_>, Option<PayloadWriter<'_>>),
        _templates: &[Vec<F128>; 5],
        (catalogue, windows): (PayloadWriter<'_>, &[[u64; 10]]),
        _jobs: usize,
    ) -> Result<(), BitzError> {
        let fields = windows
            .as_flattened()
            .as_chunks::<2>()
            .0
            .iter()
            .copied()
            .map(from_limbs)
            .collect::<Vec<_>>();
        catalogue.write_payload(self.ctx, self.source, &fields)?;
        telemetry::child(Stage::Bitz, Producer::WitnessPayload, || {
            (self.scatter)(payloads.0, payloads.1)
        })
    }

    fn bind(
        &mut self,
        _plan: &BitzPlan,
        records: (RecordTables<'_>, BitzBitViewArgs),
        native: Option<&PlacedRows>,
        banks: &PlacedBanks,
        workspace: ArithmeticWorkspace<'_>,
    ) -> Result<IntegerRun, BitzError> {
        // The verifier registers X and draws the Keccak RAM gathers before the
        // sparse prologue, so `bind_placed_outer` binds it after both.
        self.run(
            records,
            native.map(|p| (*p.reader(), p.fault())),
            banks,
            workspace,
            native.into_iter().flat_map(PlacedRows::leases).collect(),
        )
    }
}

struct PreparedFront {
    config: FrontPlan,
    args: ForestArgs,
    tape_header: [F128; TAPE],
    prime: PrimeParameters,
    auxiliary: Option<Table>,
}

impl ArithmeticWriter<'_, '_> {
    fn prepare_front(
        &self,
        (records, bits): (RecordTables<'_>, BitzBitViewArgs),
        placed: PlacedM,
        banks: &PlacedBanks,
        workspace: &ArithmeticWorkspace<'_>,
        [node, tape, output, sites, basis]: [&Table; 5],
    ) -> Result<PreparedFront, BitzError> {
        let integer = &self.layouts.integer;
        let plan = &self.layouts.plan;
        let layout = self.layouts.writer.as_ref().ok_or(BitzError::Shape)?;
        let meter = Meter::new(&plan.schedule, &BitzVersion::XBIGINT).map_err(device_error)?;
        if meter.spent().1 == 0 {
            return Err(BitzError::Shape);
        }
        let mut tape_header = [F128::default(); TAPE];
        tape_header[..13].copy_from_slice(&checkpoint(self.transcript)?);
        tape_header[13] = from_limbs([address(output), len(output)]);
        tape_header[15] = from_limbs([address(sites), layout.sites.len() as u64]);
        let levels = plan.schedule.levels.as_slice();
        if !(1..=8).contains(&levels.len()) || layout.pieces > workspace.split[3].len() {
            return Err(BitzError::Shape);
        }
        let mut split_fields = workspace.split.each_ref().map(len);
        split_fields[3] = layout.pieces as u64;
        let args = ForestArgs {
            batch: banks.batch.each_ref().map(address),
            split: workspace.split.each_ref().map(address),
            split_fields,
            tape: address(tape),
            basis: address(basis),
            bytes: 16 * len(node),
        };
        let [payload, _, equations, terms, _] = records.primary();
        let (recipe, jobs) = workspace.recipe;
        let [_, subsets, terminal] = &workspace.partials;
        let auxiliary = workspace
            .auxiliary
            .as_ref()
            .map(|(_, _, r)| r.table().ordered_fields());
        let positions = limbs(tape_header[12])[1];
        let config = FrontPlan {
            ticket: workspace.ticket,
            generation: self.source.epoch,
            source: self.source.source_id,
            scatter: workspace.scatter,
            tape: address(tape),
            retired: 0,
            bits,
            placed,
            catalogue: address(&workspace.catalogue),
            windows: len(&workspace.catalogue) / 5,
            classes: integer.blocks().len() as u64,
            jobs: [
                address(equations),
                address(terms),
                address(recipe),
                2 * len(equations),
                2 * len(terms),
                2 * len(recipe),
                jobs as u64,
            ],
            fq: address(&workspace.fq),
            fq_fields: len(&workspace.fq),
            subsets: address(subsets),
            subset_fields: len(subsets),
            terminal: address(terminal),
            terminal_fields: len(terminal),
            auxiliary: auxiliary.as_ref().map_or(0, address),
            auxiliary_words: 2 * auxiliary.as_ref().map_or(0, len),
            slots: integer.log_slots() as u64,
            bits_log: integer.log_bits() as u64,
            equation_slots: integer.equation_slots() as u64,
            levels: levels.len() as u64,
            native_count: integer.m_blocks().map(|(_, b)| b.records).sum(),
            wide_count: integer.bigint_blocks().map(|(_, b)| b.records).sum(),
            wide_words: 2 * len(records.secondary().unwrap_or(payload)),
            dimensions: std::array::from_fn(|i| levels.get(i).map_or(0, |l| l.n().into())),
            row_log: std::array::from_fn(|i| levels.get(i).map_or(0, |l| l.r().into())),
            prices: [
                meter.remaining,
                meter.sieve,
                meter.product,
                meter.permutation,
            ]
            .map(|n| [n as u64, (n >> 64) as u64]),
            absorb_pos: positions & u64::from(u32::MAX),
            squeeze_pos: positions >> 32,
            tiles: QueryGeometry::plan(integer, self.layouts.piop.compact())
                .map_err(device_error)?
                .tiles as u64,
            outer_pairs: Geometry::new(integer, self.layouts.piop.compact(), 0)
                .map_err(device_error)?
                .partial_blocks()
                .max(1),
        };
        let prime = PrimeParameters::new(plan)?;
        Ok(PreparedFront {
            config,
            args,
            tape_header,
            prime,
            auxiliary,
        })
    }

    fn run(
        &mut self,
        (records, bits): (RecordTables<'_>, BitzBitViewArgs),
        native: Option<(PlacedM, &Table)>,
        banks: &PlacedBanks,
        workspace: ArithmeticWorkspace<'_>,
        inputs: Vec<&Table>,
    ) -> Result<IntegerRun, BitzError> {
        let ctx = self.ctx;
        let integer = &self.layouts.integer;
        let plan = &self.layouts.plan;
        let layout = self.layouts.writer.as_ref().ok_or(BitzError::Shape)?;
        let [front, node, tape, output, sites, basis] =
            layout.storage.map(|(slot, n)| ctx.reserve(slot, n));
        let (front, node, tape, output, sites, basis) =
            (front?, node?, tape?, output?, sites?, basis?);
        let (placed, fault) = if let Some(binding) = native {
            binding
        } else {
            ctx.write_host(&workspace.grind, &[F128::default()])?;
            (PlacedM::default(), &workspace.grind)
        };
        if fault.is_read_only()
            || fault.is_empty()
            || !ctx.same_context(&fault.ctx)
            || native.is_some() != integer.has_m_blocks()
        {
            return Err(BitzError::Shape);
        }
        for (tables, descriptors) in banks.forests.iter().zip(&banks.descriptors) {
            for (dst, src) in tables[12..14].iter().zip(descriptors) {
                ctx.write_host(dst, src)?;
            }
        }
        ctx.write_host(&basis, &layout.basis)?;
        ctx.write_host(&sites, &layout.sites)?;
        let version = &BitzVersion::XBIGINT;
        let prepared = self.prepare_front(
            (records, bits),
            placed,
            banks,
            &workspace,
            [&node, &tape, &output, &sites, &basis],
        )?;
        ctx.write_host(&tape, &prepared.tape_header)?;
        let (recipe, _) = workspace.recipe;
        let [_, _, terminal] = &workspace.partials;
        let tables = inputs
            .into_iter()
            .chain(records.primary())
            .chain(records.secondary())
            .chain([
                &front,
                &node,
                &tape,
                &output,
                &sites,
                &basis,
                fault,
                &workspace.catalogue,
                &workspace.fq,
                recipe,
            ])
            .chain(&workspace.partials)
            .chain(&workspace.split)
            .chain(&banks.batch)
            .chain(banks.forests.iter().flatten())
            .chain(&prepared.auxiliary)
            .collect::<Vec<_>>();
        if tables.iter().any(|t| !ctx.same_context(&t.ctx)) {
            return Err(BitzError::Shape);
        }
        let launch = Launch {
            ctx,
            tables,
            config: &prepared.config,
            args: &prepared.args,
            banks,
            front: &front,
            node: &node,
            fault,
            completion: &workspace.partials[0],
        };
        let status = launch.front(&prepared.prime)?;
        if status != 0 {
            return Err(crate::backend::bitz::resident_fault(status));
        }
        let read = || -> Result<_, BitzError> {
            let state = tape.read_prefix(15)?;
            let written = limbs(state[14])[0] as usize;
            Ok((state, output.read_prefix(written)?))
        };
        let (head, values) = read()?;
        let first = messages::front(self.transcript, integer, plan, version, &values)?;
        if head[..13] != checkpoint(self.transcript)? {
            return Err(BitzError::ScheduleReceipt);
        }
        let partials: Vec<u128> = terminal
            .to_host()?
            .into_iter()
            .map(|x| x.to_raw())
            .collect();
        let committed = if let Some((source, reduction, rows)) = workspace.auxiliary {
            let result = commit(source, reduction, rows, self.transcript)?;
            ctx.write_host(&tape, &checkpoint(self.transcript)?)?;
            Some(result)
        } else {
            None
        };
        IntegerRun::send_prefix(
            self.wire,
            first.nonce,
            &first.piop,
            committed
                .as_ref()
                .zip(self.layouts.auxiliary.as_ref().map(|a| &a.source)),
            &partials,
        )
        .map_err(device_error)?;
        #[cfg(feature = "cuda")]
        if let Some(shared) = self.keccak.take() {
            let check_fault = |status: u32| -> Result<(), BitzError> {
                if status != 0 {
                    return Err(crate::backend::bitz::resident_fault(status));
                }
                Ok(())
            };
            let mut cursor = values.len();
            let read_delta_with_head =
                |cursor: &mut usize| -> Result<(Vec<F128>, Vec<F128>), BitzError> {
                    let (head, all) = read()?;
                    let delta = all
                        .get(*cursor..)
                        .ok_or(BitzError::ScheduleReceipt)?
                        .to_vec();
                    *cursor = all.len();
                    Ok((head, delta))
                };
            let read_delta = |cursor: &mut usize| -> Result<Vec<F128>, BitzError> {
                Ok(read_delta_with_head(cursor)?.1)
            };
            let sync_tape = |transcript: &BinaryJoltTranscript,
                             skipped_sites: usize|
             -> Result<(), BitzError> {
                let mut header = tape.read_prefix(17)?;
                header[..13].copy_from_slice(&checkpoint(transcript)?);
                if skipped_sites != 0 {
                    let [next, nonce] = limbs(header[16]);
                    header[16] = from_limbs([next + skipped_sites as u64, nonce]);
                }
                ctx.write_host(&tape, &header)?;
                Ok(())
            };
            let batch = Batch::new(&plan.schedule.levels);
            check_fault(launch.step_op(OP_ROOTS, 0)?)?;
            let roots_delta = read_delta(&mut cursor)?;
            let (bitz_writer, point, claim) =
                messages::forest_head(self.transcript, plan, &roots_delta, &partials, self.wire)?;
            let vectors = self.vectors.take().ok_or(BitzError::ScheduleReceipt)?;
            let mut state = Some((bitz_writer, point, claim, partials, first));
            let mut finished = None;
            let mut bitz_err: Option<BitzError> = None;
            let envelope_res = shared.prove(
                self.transcript,
                vectors,
                self.wire,
                |transcript, driver, shared_handle| {
                    let Some((mut bitz_writer, mut point, mut claim, partials, first)) =
                        state.take()
                    else {
                        bitz_err = Some(BitzError::ScheduleReceipt);
                        return Err(BinaryJoltProverError::Device(Box::new(
                            BitzError::ScheduleReceipt,
                        )));
                    };
                    let run_body = || -> Result<_, BitzError> {
                        let mut standalone = ClearSends;
                        let mut skipped_sites = 0usize;
                        let ticks: Vec<_> = driver.plan().ticks().collect();
                        for tick in ticks {
                            if tick.bitz.is_none() && tick.keccak.is_some() {
                                driver.prove_layer(transcript).map_err(device_error)?;
                                continue;
                            }
                            let layer = tick.bitz.ok_or(BitzError::Shape)?;
                            let parent_vars = layer.parent_vars();
                            if tick.keccak.is_none() {
                                sync_tape(transcript, std::mem::take(&mut skipped_sites))?;
                                check_fault(launch.unshared_layer_rounds(
                                    layer.index(),
                                    round_groups(batch, parent_vars),
                                )?)?;
                                let layer_delta = read_delta(&mut cursor)?;
                                (point, claim) = messages::forest_unshared_layer(
                                    transcript,
                                    batch,
                                    layer,
                                    claim,
                                    &layer_delta,
                                    {
                                        let (out, sends) = lent(driver.stream(), &mut standalone);
                                        ForestWriter::new(&mut bitz_writer, out, sends)
                                    },
                                )?;
                                continue;
                            }
                            bind_derived_clear_hook(transcript, &claim);
                            let (product_value, coeffs) =
                                driver.tick_prologue(transcript).map_err(device_error)?;
                            (point, claim) = run_device_shared_tick(
                                &launch,
                                shared_handle,
                                transcript,
                                driver,
                                &mut bitz_writer,
                                batch,
                                tick,
                                layer,
                                &point,
                                claim,
                                product_value,
                                coeffs,
                            )?;
                            skipped_sites += parent_vars + 1;
                        }
                        sync_tape(transcript, std::mem::take(&mut skipped_sites))?;
                        check_fault(launch.finish_shared_forest(prepared.args.split_fields[3])?)?;
                        let (tail, tail_delta) = read_delta_with_head(&mut cursor)?;
                        let (proof, bound) = messages::forest_tail(
                            transcript,
                            integer,
                            plan,
                            &point,
                            claim,
                            &tail_delta,
                            partials,
                            first,
                            bitz_writer,
                            lent(driver.stream(), &mut standalone),
                        )?;
                        if tail[..13] != checkpoint(transcript)? {
                            return Err(BitzError::ScheduleReceipt);
                        }
                        Ok((proof, bound))
                    };
                    match run_body() {
                        Ok(result) => {
                            finished = Some(result);
                            Ok(())
                        }
                        Err(err) => {
                            bitz_err = Some(err);
                            Err(BinaryJoltProverError::Device(Box::new(
                                BitzError::ScheduleReceipt,
                            )))
                        }
                    }
                },
            );
            if let Some(err) = bitz_err {
                return Err(err);
            }
            envelope_res.map_err(device_error)?;
            let (proof, bound) = finished.ok_or(BitzError::ScheduleReceipt)?;
            return IntegerRun::from_bound_arithmetic(
                proof,
                bound,
                committed,
                self.layouts.auxiliary.as_ref().map(|a| &a.source),
            )
            .map_err(device_error);
        }
        let status = launch.forest(plan)?;
        if status != 0 {
            return Err(crate::backend::bitz::resident_fault(status));
        }
        let (tail, all) = read()?;
        let suffix = all
            .strip_prefix(values.as_slice())
            .ok_or(BitzError::ScheduleReceipt)?;
        let (proof, bound) =
            messages::forest(self.transcript, integer, plan, suffix, partials, first)?;
        if tail[..13] != checkpoint(self.transcript)? {
            return Err(BitzError::ScheduleReceipt);
        }
        self.wire.send("bitz.exponent", &proof.exponent);
        self.wire.fields("bitz.splits", &proof.splits);
        IntegerRun::from_bound_arithmetic(
            proof,
            bound,
            committed,
            self.layouts.auxiliary.as_ref().map(|a| &a.source),
        )
        .map_err(device_error)
    }
}

#[cfg(feature = "cuda")]
fn round_groups(batch: Batch<'_>, parent_vars: usize) -> impl Iterator<Item = (usize, u32)> {
    let slots = batch.slot_log();
    let axes = parent_vars - slots;
    let columns = batch.column_log();
    let rows = (columns + 1..=axes).step_by(2).map(move |round| {
        let count = if round < axes { 2 } else { 1 };
        (round, count)
    });
    (0..=columns)
        .map(|round| (round, 1))
        .chain(rows)
        .chain((slots != 0).then_some((axes + 1, slots as u32)))
}

#[cfg(feature = "cuda")]
#[expect(
    clippy::too_many_arguments,
    reason = "enqueues one shared BitZ+Keccak tick on device and replays its receipt fail-closed"
)]
fn run_device_shared_tick(
    launch: &Launch<'_>,
    handle: &SharedTickHandle,
    transcript: &mut BinaryJoltTranscript,
    driver: &mut dyn SharedKeccakDriver,
    bitz_writer: &mut ProofWriter,
    batch: Batch<'_>,
    tick: Tick,
    layer: BatchLayer,
    point: &[F128],
    claim: F128,
    product_value: F128,
    coeffs: [F128; 2],
) -> Result<(Vec<F128>, F128), BitzError> {
    let b = layer.parent_vars();
    let y = handle.y_vars();
    let k = tick.keccak_rounds();
    let total_rounds = b.max(k);
    if point.len() != b
        || !(1..=SHARED_MAX_BITZ).contains(&b)
        || k != y + 11
        || total_rounds > SHARED_MAX_ROUNDS
    {
        return Err(BitzError::Shape);
    }
    let mut round_spec = Vec::with_capacity(total_rounds);
    let mut round_bits = [0u32; SHARED_MAX_ROUNDS];
    let mut round_bounds = [0u64; SHARED_MAX_ROUNDS];
    for (r, entry) in tick.shared_rounds::<BinaryJoltTranscript>().enumerate() {
        let (degree, bits) = entry.map_err(device_error)?;
        let expected_deg = if r < b { ARITY + 1 } else { 3 };
        if degree != expected_deg || r >= SHARED_MAX_ROUNDS {
            return Err(BitzError::Shape);
        }
        round_bits[r] = bits;
        round_bounds[r] = if bits == 0 {
            0
        } else {
            GrindBits::new(bits).ok_or(BitzError::Shape)?.nonce_bound()
        };
        round_spec.push((degree, bits));
    }
    if round_spec.len() != total_rounds {
        return Err(BitzError::Shape);
    }
    let child_bits = layer.child_grind_bits::<BinaryJoltTranscript>()?;
    let child_bound = if child_bits == 0 {
        0
    } else {
        GrindBits::new(child_bits)
            .ok_or(BitzError::Shape)?
            .nonce_bound()
    };
    let duplex = EndState::capture(transcript).map_err(|_| BitzError::ScheduleReceipt)?;
    let mut bitz_point = [[0u64; 2]; SHARED_MAX_BITZ];
    for (dst, &src) in bitz_point.iter_mut().zip(point.iter()) {
        *dst = limbs(src);
    }
    let mut plan = SharedTickPlan {
        duplex_lanes: duplex.lanes,
        absorb_pos: duplex.absorb_pos as u32,
        squeeze_pos: duplex.squeeze_pos as u32,
        bitz_rounds: b as u32,
        keccak_y_vars: 0,
        keccak_rounds: 0,
        child_bits,
        child_bound,
        bitz_global: address(&launch.banks.batch[3]),
        bitz_slots: address(&launch.banks.batch[4]),
        bitz_fault: address(launch.fault),
        keccak_point: 0,
        keccak_weights: 0,
        keccak_out: 0,
        keccak_sums: 0,
        keccak_nibbles: 0,
        keccak_endpoint_row: 0,
        claims: [limbs(claim), limbs(product_value)],
        coeffs: [limbs(coeffs[0]), limbs(coeffs[1])],
        kappa: [0; 2],
        mu: [[0; 2]; 16],
        bitz_point,
        round_bits,
        round_bounds,
    };

    let state_addr = handle.state_addr();
    let challenges_base = state_addr + SHARED_RECEIPT_CHALLENGES_OFFSET;
    let selector_dev = state_addr + SHARED_RECEIPT_SELECTOR_OFFSET;
    let mut k_table = handle.start_device_tick(&mut plan)?;
    let layer_idx = layer.index() as u64;
    for r in 0..total_rounds {
        let rho_prev_dev = if r == 0 {
            0
        } else {
            challenges_base + ((r - 1) as u64) * 16
        };
        if r < b {
            launch.enqueue_shared_round_dev(
                SHARED_TICK_BIT | (layer_idx << 32) | r as u64,
                rho_prev_dev,
            )?;
        }
        if (4..=y).contains(&r) {
            handle.enqueue_round_work(r, &mut k_table, rho_prev_dev)?;
        }
        handle.enqueue_step(r)?;
    }
    let rho_last_bitz_dev = challenges_base + ((b - 1) as u64) * 16;
    launch.enqueue_shared_round_dev(
        SHARED_TICK_BIT | (layer_idx << 32) | b as u64,
        rho_last_bitz_dev,
    )?;
    handle.enqueue_finish()?;
    launch.enqueue_apply_selector_dev(state_addr, selector_dev)?;

    let receipt = handle.download_receipt()?;
    if receipt.bitz_fault != 0 {
        return Err(crate::backend::bitz::resident_fault(receipt.bitz_fault));
    }
    if receipt.status != 0 {
        return Err(BitzError::ScheduleReceipt);
    }

    let mut running_claim = coeffs[0] * claim + coeffs[1] * product_value;
    for (r, &(degree, bits)) in round_spec.iter().enumerate() {
        let compressed = &receipt.round_msgs[r][..degree];
        let mut c1 = running_claim;
        for &c in &compressed[1..] {
            c1 += c;
        }
        append_scheduled_round(transcript, compressed);
        let nonce = (bits != 0).then_some(receipt.round_nonces[r]);
        transcript
            .check_public_grind(bits, nonce)
            .map_err(|_| BitzError::ScheduleReceipt)?;
        let rho: F128 = transcript
            .challenge()
            .map_err(|_| BitzError::ScheduleReceipt)?;
        if rho != receipt.challenges[r] {
            return Err(BitzError::ScheduleReceipt);
        }
        let mut eval = F128::zero();
        for &c in compressed[1..].iter().rev() {
            eval = eval * rho + c;
        }
        running_claim = (eval * rho + c1) * rho + compressed[0];

        driver.write_tick_values(
            ExponentSend::Round {
                layer: layer.index(),
                round: r,
                joint: true,
            },
            compressed,
        );
        driver.write_tick_nonce(bits, nonce).map_err(device_error)?;
    }

    let keccak_terminal_val = driver
        .bind_external_tick(&receipt.challenges[..k], receipt.terminals)
        .map_err(device_error)?;
    let mut bitz_eq = F128::one();
    for (&t, &r) in point.iter().zip(&receipt.challenges[..b]) {
        bitz_eq *= F128::one() + t + r;
    }
    let mut bitz_pad = F128::one();
    for &r in &receipt.challenges[b..total_rounds] {
        bitz_pad *= F128::one() + r;
    }
    let mut bitz_prod = F128::one();
    for &c in &receipt.children {
        bitz_prod *= c;
    }
    let mut keccak_pad = F128::one();
    for &r in &receipt.challenges[k..total_rounds] {
        keccak_pad *= F128::one() + r;
    }
    let expected_final =
        coeffs[0] * bitz_pad * bitz_eq * bitz_prod + coeffs[1] * keccak_pad * keccak_terminal_val;
    if running_claim != expected_final {
        return Err(BitzError::ScheduleReceipt);
    }
    handle.finish_device_tick_layer()?;

    let mut standalone = ClearSends;
    let message = ExponentSend::Children {
        layer: layer.index(),
    };
    let (out, sends) = lent(driver.stream(), &mut standalone);
    let sent = ForestWriter::new(bitz_writer, out, sends).send(message, &receipt.children);
    absorb(
        transcript,
        &Fields128::new(&sent, ARITY).map_err(device_error)?,
    );
    driver.tick_terminals(transcript).map_err(device_error)?;
    let child_nonce = (child_bits != 0).then_some(receipt.child_nonce);
    let (out, sends) = lent(driver.stream(), &mut standalone);
    ForestWriter::new(bitz_writer, out, sends).nonce(child_bits, child_nonce)?;
    transcript
        .check_public_grind(child_bits, child_nonce)
        .map_err(|_| BitzError::ScheduleReceipt)?;
    let selector = transcript
        .challenge_vector(ARITY_LOG)
        .map_err(|_| BitzError::ScheduleReceipt)?;
    if selector.as_slice() != receipt.selector.as_slice() {
        return Err(BitzError::ScheduleReceipt);
    }
    driver.tick_beta(transcript).map_err(device_error)?;
    let next_claim = combine_children(&receipt.children, &selector);
    let next_point = child_point(&receipt.challenges[..b], batch.column_log(), &selector);
    Ok((next_point, next_claim))
}
fn commit(
    source: &AuxSource,
    reduction: &FoldedReduction,
    rows: AuxiliaryRows,
    t: &mut BinaryJoltTranscript,
) -> Result<AuxiliaryCommitted, BitzError> {
    #[expect(
        unsafe_code,
        reason = "the partial pass initializes the resident auxiliary rows"
    )]
    // SAFETY: the partial pass zeroes the row lease and writes every live partial.
    let rows = unsafe { rows.assume_populated() };
    let (commitment, state) =
        CudaAuxiliaryCommitted::commit(source, rows, t, None).map_err(device_error)?;
    let reduction = reduction.clone();
    let rows = state.oracle.rows().clone();
    Ok(AuxiliaryCommitted::Resident {
        commitment,
        state: Box::new(state),
        member: Box::new(move |source, claims, gammas, input| {
            reduction
                .member(&rows, source, claims, gammas, input)
                .map_err(|e| BinaryJoltProverError::Device(Box::new(e)))
        }),
    })
}
