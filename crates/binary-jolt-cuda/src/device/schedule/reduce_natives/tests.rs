#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use std::cell::Cell;

use super::*;
use crate::device::schedule::compile::Step as Lowered;
#[cfg(feature = "cuda")]
use binary_jolt_arith::{Addon, Configuration};
#[cfg(feature = "cuda")]
use binary_jolt_prover::backend::BinaryJoltBackend;
#[cfg(feature = "cuda")]
use binary_jolt_prover::commitment::BitsCommitmentProver;
#[cfg(feature = "cuda")]
use binary_jolt_prover::error::BinaryJoltProverError;
#[cfg(feature = "cuda")]
use binary_jolt_prover::optimized::source::SourcePreparation;
#[cfg(feature = "cuda")]
use binary_jolt_prover::plane::{BinaryJoltWitness, DigitWord};
#[cfg(feature = "cuda")]
use binary_jolt_prover::prover::backend::{
    BatchProof, BitsColumns, ReduceCyclesBatchOutput, ReduceCyclesInputs, TensorClaim,
};
#[cfg(feature = "cuda")]
use binary_jolt_prover::prover::{
    prove_admitted_in, CpuBackend, CpuKernels, ProverPreprocessing, ProvingBackend,
};
use binary_jolt_prover::recorder::ClaimRecorder;
#[cfg(feature = "cuda")]
use binary_jolt_prover::test_programs::{program_words_fixture_with_facts, Program};
use binary_jolt_transcript::schedule::{extract, Channel, ClaimChannels, Error};
#[cfg(feature = "cuda")]
use binary_jolt_transcript::schedule::{
    replay_stream, Output as Wire, ProducerInputs, Run, Values,
};
use binary_jolt_transcript::LaneKeccak;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::admission::{descriptor::rows, Admission, DescriptorPolicy};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::error::BinaryJoltVerifierError;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::hash_suite::HashSuite;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::program::{Isa, MachineConfig, ProgramMode};
use binary_jolt_verifier::public::routes::SHORT_VARIABLES;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::stages::reduce::cycles::verify::from_upstream;
use binary_jolt_verifier::stages::reduce::cycles::{
    BytecodeReadCycleInputClaims, ChunkMirrorInputClaims, RamRaProductInputClaims,
    ReduceCyclesBatchChallenges, ReduceCyclesBatchInputClaims, ReduceCyclesBatchSumchecks,
};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::statement::{CheckedInputs, Statement};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::transcript::PreparedTranscript;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::verifier::{
    verify as verify_proof, ByteAdmission, Single, VerifyRequest,
};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::whir::params::ParameterSet;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::whir::WhirBits;
use jolt_field::{One, Zero};
#[cfg(feature = "cuda")]
use jolt_poly::CompressedPoly;
#[cfg(feature = "cuda")]
use jolt_sumcheck::CompressedSumcheckProof;
use jolt_sumcheck::{ClearSumcheckRecorder, SumcheckRecorder};
use jolt_transcript::{protocol_tag, ProverState, TAG_BYTES};
#[cfg(feature = "cuda")]
use parity::Proved;

type Batch = ReduceCyclesBatchSumchecks<F128>;
type Challenges = ReduceCyclesBatchChallenges<F128>;
type Claims = ReduceCyclesBatchInputClaims<F128>;

const TAG: [u8; TAG_BYTES] = protocol_tag(b"folded reduce natives");
const BASE: usize = 1 << 20;

fn tape() -> ProverState<LaneKeccak> {
    ProverState::new_with_seed(&TAG.into(), &7u64, [0; 32])
}

fn field(seed: u64) -> F128 {
    let mix = |x: u64| x.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29) ^ x;
    F128::from_raw(u128::from(mix(seed)) << 64 | u128::from(mix(!seed)))
}

/// The native batch's schedule as `recorder` records it, with private input
/// claims and public columns.
fn recorded(
    recorder: impl SumcheckRecorder<F128>,
    batch: &Batch,
    challenges: &Challenges,
    claims: &Claims,
) -> Schedule {
    let channels = ClaimChannels {
        inputs: Channel::Private,
        outputs: Channel::Public,
    };
    let degrees = batch.degree_schedule().unwrap();
    extract(
        recorder,
        channels,
        &degrees,
        &[F128::one(); SHEET_COLUMNS],
        |rec, tape| {
            batch
                .begin_batch(claims, challenges, rec, tape)
                .map(|(head, _)| head)
        },
    )
    .unwrap()
}

/// The production schedule: the prover's `ClaimRecorder` absorbs each of the
/// 256 columns alone, as the verifier does.
fn schedule(batch: &Batch, challenges: &Challenges, claims: &Claims) -> Schedule {
    recorded(ClaimRecorder::default(), batch, challenges, claims)
}

/// The canonical schedule over `layout`, each column absorbed alone.
fn canonical(layout: &NativesLayout) -> Schedule {
    batch_schedule(layout, 1).unwrap()
}

/// A schedule of `ops` with `counts` slots and `claim`, if the generic
/// builder admits it.
fn rebuild(
    ops: &[Op],
    (values, digests, nonces): (u32, u32, u32),
    claim: Option<BatchClaim>,
) -> Result<Schedule, Error> {
    let mut builder = Schedule::builder(values, digests, nonces);
    for &op in ops {
        builder.push(op)?;
    }
    builder.build(claim)
}

/// The schedule's values: each member's input claim.
#[cfg(feature = "cuda")]
fn values(schedule: &Schedule, claims: [F128; MEMBERS]) -> Values {
    let mut fields = vec![None; schedule.slot_counts().0 as usize];
    let inputs = schedule.batch_claim().unwrap().inputs;
    assert_eq!(inputs.len as usize, MEMBERS);
    for (k, claim) in claims.into_iter().enumerate() {
        fields[inputs.start as usize + k] = Some(claim);
    }
    let mut values = Values::new(fields, Vec::new());
    values.mark_derived(inputs).unwrap();
    values
}

fn natives<'a>(
    batch: &'a Batch,
    claims: &'a Claims,
    challenges: &'a Challenges,
) -> NativesInputs<'a> {
    NativesInputs {
        bytecode: &batch.bytecode_read_cycle,
        ram: &batch.ram_ra_product,
        ram_challenges: &challenges.ram_ra_product,
        bits: &batch.bits_reduction,
        bits_claims: &claims.bits_reduction,
        bits_challenges: &challenges.bits_reduction,
        mirror: &batch.chunk_mirror,
        mirror_challenges: &challenges.chunk_mirror,
    }
}

/// Random relations at `log_t` over `layout`, with the increment link and a
/// bridge, their challenges from [`tape`], and random rows: the chunk values
/// are affine in the indicators, so any bits are a valid sheet.
pub(super) struct Synthetic {
    pub(super) layout: Layout,
    batch: Batch,
    claims: Claims,
    challenges: Challenges,
    pub(super) rows: Vec<BitsRow>,
}

impl Synthetic {
    pub(super) fn new(log_t: usize, (log_bytecode, log_ram): (usize, usize), seed: u64) -> Self {
        let layout = Layout::new(log_bytecode, log_ram, 0).unwrap();
        Self::with_layout(log_t, layout, seed, false)
    }

    fn with_layout(log_t: usize, layout: Layout, seed: u64, singular: bool) -> Self {
        let rows = (0..1u64 << log_t)
            .map(|t| [0, 1, 2, 3].map(|k| field(seed << 40 | t << 2 | k).to_raw() as u64))
            .collect();
        Self::relations(layout, rows, seed, singular)
    }

    #[cfg(feature = "cuda")]
    fn exempt(log_t: usize) -> impl Iterator<Item = Self> {
        [
            ([1, 2], [2, 2], false),
            ([2, 2], [2, 1], false),
            ([1, 2], [2, 1], false),
            ([1, 2], [2, 1], true),
        ]
        .into_iter()
        .map(move |(bc, ram, singular)| {
            let layout = Layout::from_admitted_widths(
                bc.iter().copied().map(usize::from).sum(),
                ram.iter().copied().map(usize::from).sum(),
                0,
                Configuration::RV64I,
                &bc,
                &ram,
            )
            .unwrap();
            Self::with_layout(log_t, layout, 23, singular)
        })
    }

    #[cfg(feature = "cuda")]
    pub(super) fn from_rows(layout: Layout, rows: Vec<BitsRow>, seed: u64) -> Self {
        Self::relations(layout, rows, seed, false)
    }

    fn relations(layout: Layout, rows: Vec<BitsRow>, seed: u64, singular: bool) -> Self {
        assert!(rows.len().is_power_of_two());
        let log_t = rows.len().trailing_zeros() as usize;
        let point = |len: usize, tag: u64| -> Vec<F128> {
            (0..len as u64)
                .map(|k| field(seed << 40 | tag << 32 | k))
                .collect()
        };
        let (r_3, r_4, r_5) = (point(log_t, 3), point(log_t, 4), point(log_t, 5));
        let mut a_bc = point(layout.log_K_bytecode(), 6);
        let mut a_ram = point(layout.log_K_ram(), 7);
        if singular {
            a_bc.fill(F128::one());
            a_ram.fill(F128::one());
        }
        let x = point(SHORT_VARIABLES, 8);
        let h = [0, 1, 2, 3, 4].map(|k| point(5, 9)[k]);
        let bits = BitsReduction::new(&layout, r_3.clone(), r_5.clone(), x.clone()).unwrap();
        let bridge = point(16, 10)
            .into_iter()
            .enumerate()
            .map(|(word, weight)| (16 * word, weight))
            .collect();
        let batch = Batch {
            bytecode_read_cycle: BytecodeReadCycle::new(
                &layout,
                h,
                a_bc.clone(),
                r_3.clone(),
                r_4.clone(),
                r_5.clone(),
            )
            .unwrap(),
            ram_ra_product: RamRaProduct::new(&layout, a_ram.clone(), r_4, r_5).unwrap(),
            bits_reduction: bits.with_inc_link().with_bridge(bridge),
            chunk_mirror: ChunkMirror::new(&layout, &a_bc, &a_ram, &x, r_3).unwrap(),
        };
        let mut challenges = batch.draw_challenges(&mut tape()).unwrap();
        if singular {
            challenges.chunk_mirror.mu.fill(F128::zero());
        }
        let claims = Claims {
            bytecode_read_cycle: BytecodeReadCycleInputClaims {
                address_claim: F128::zero(),
            },
            ram_ra_product: RamRaProductInputClaims {
                ram_ra_read: F128::zero(),
                ram_ra_val: F128::zero(),
            },
            bits_reduction: BitsReductionInputClaims {
                inc_link: Some(point(2, 11)[0]),
                bridge: Some(point(2, 11)[1]),
                ..Default::default()
            },
            chunk_mirror: ChunkMirrorInputClaims::default(),
        };
        Self {
            layout,
            batch,
            claims,
            challenges,
            rows,
        }
    }

    pub(super) fn inputs(&self) -> NativesInputs<'_> {
        natives(&self.batch, &self.claims, &self.challenges)
    }

    fn schedule(&self) -> Schedule {
        schedule(&self.batch, &self.challenges, &self.claims)
    }
}

/// Disjoint fake device regions for pure Rust core/step refusal tests.
#[derive(Default)]
struct FakeRegions(Cell<usize>);

impl FakeRegions {
    fn region(&self, fields: usize) -> Region {
        let next = self.0.get();
        let region = Region {
            address: BASE + next * size_of::<F128>(),
            fields,
            read_only: false,
        };
        self.0.set(next + fields.max(1));
        region
    }
}

/// The address of field `index` of `region`.
fn at(region: Region, index: usize) -> *const c_void {
    ptr::without_provenance(region.address + index * size_of::<F128>())
}

/// A schedule step with draw `k` at field `k` of `draws`, the first `drawn`
/// set, leasing every table but `omitted`.
#[derive(Clone, Copy)]
struct Step {
    index: usize,
    op: Op,
    draws: Region,
    drawn: usize,
    out: Region,
    omitted: Option<Region>,
}

impl Slots<Region> for Step {
    fn index(&self) -> usize {
        self.index
    }

    fn op(&self) -> Op {
        self.op
    }

    fn draw(&self, draw: usize) -> Result<*const c_void, Failure> {
        (draw < self.drawn)
            .then(|| at(self.draws, draw))
            .ok_or(Failure::UnsetValue)
    }

    fn input(&self, table: Region) -> Result<*const c_void, Failure> {
        (self.omitted != Some(table))
            .then(|| at(table, 0))
            .ok_or(Failure::Sink)
    }

    fn destination(&self) -> (*mut c_void, Handle) {
        (at(self.out, 0).cast_mut(), ptr::null_mut())
    }
}

/// Counts kernel launches on refusal tests that expect zero launches.
#[derive(Default)]
struct Noop(Cell<usize>);

impl Kernels for Noop {
    unsafe fn launch(&self, _: Launch, _: &NativesArgs, _: Handle) -> i32 {
        self.0.set(self.0.get() + 1);
        SUCCESS
    }
}

/// The fake table regions of a run: rows, constants, both banks and scratch.
fn tables(
    arena: &FakeRegions,
    layout: &NativesLayout,
    constants: &[F128],
    rows: &[BitsRow],
) -> NativesRegions {
    let [a, b] = layout.bank_fields();
    NativesRegions {
        rows: arena.region(rows.len() * 2),
        consts: arena.region(constants.len()),
        a: arena.region(a),
        b: arena.region(b),
        scratch: arena.region(layout.scratch_fields()),
    }
}

/// The native relations of one batch.
#[cfg(feature = "cuda")]
type Relations<'a> = (&'a Batch, &'a Claims, &'a Challenges);

/// Runs one native batch at `log T` from a transcript and returns its proof and point.
#[cfg(feature = "cuda")]
type Runner = fn(
    usize,
    &Layout,
    Relations<'_>,
    &[BitsRow],
    &mut ProverState<LaneKeccak>,
    &mut Wire,
) -> Proved;

/// The batch proof and point of `run`.
#[cfg(feature = "cuda")]
fn receipt(run: &Run, log_t: usize) -> Proved {
    let proof = BatchProof {
        rounds: CompressedSumcheckProof {
            round_polynomials: (run.records.rounds.iter())
                .map(|m| CompressedPoly::new(m.compressed.clone()))
                .collect(),
            pow_nonces: run.records.nonces.iter().flatten().copied().collect(),
        },
        values: BitsColumns(run.records.computed.clone()),
    };
    (
        proof,
        run.records.squeezed[MEMBERS..MEMBERS + log_t].to_vec(),
    )
}

mod parity;

#[cfg(feature = "cuda")]
mod device {
    use super::parity::{matches_cpu, Proved};
    use super::*;
    use crate::device::schedule::TailMode;
    use crate::device::Device;
    use binary_jolt_transcript::schedule::EndState;

    /// Runs `schedule` over `layout` from `start` on device 0 in one captured launch.
    fn run_on_device(
        schedule: &Schedule,
        layout: &Layout,
        inputs: &NativesInputs<'_>,
        rows: &[BitsRow],
        values: &Values,
        start: &EndState,
    ) -> Run {
        let mut shape = Shape::new(rows.len().trailing_zeros(), 1, Vec::new());
        let declaration =
            NativesDeclaration::new(&mut shape, schedule.clone(), layout, 0..=0).unwrap();
        let device = Device::new(0, &shape).unwrap();
        let ctx = device.begin().unwrap();
        let prepared = declaration.prepare(&ctx, inputs, rows).unwrap();
        assert_eq!(
            prepared.launches(TailMode::Auto).unwrap(),
            declaration.lowered.spans.len()
        );
        prepared.run(start, values, TailMode::Auto).unwrap()
    }

    /// Runs the native batch on device 0 from `transcript`'s end state, then
    /// replays the receipt into `transcript` using the device's computed columns.
    fn prove_on_device(
        log_t: usize,
        layout: &Layout,
        (batch, claims, challenges): Relations<'_>,
        rows: &[BitsRow],
        transcript: &mut ProverState<LaneKeccak>,
        out: &mut Wire,
    ) -> Proved {
        let schedule = schedule(batch, challenges, claims);
        let inputs = natives(batch, claims, challenges);
        let (head, _) = batch
            .begin_batch(
                claims,
                challenges,
                &mut ClaimRecorder::default(),
                &mut tape(),
            )
            .unwrap();
        let input_claims: [F128; MEMBERS] = std::array::from_fn(|k| head.members[k].input_claim);
        let values = values(&schedule, input_claims);
        let start = EndState::capture(transcript).unwrap();
        let run = run_on_device(&schedule, layout, &inputs, rows, &values, &start);
        let wire: Vec<F128> = (run.records.rounds.iter())
            .flat_map(|m| m.compressed.clone())
            .collect();
        let first = (2 * MEMBERS + log_t) as u32;
        let columns = |slot: u32, _: ProducerInputs<'_>| {
            let column = slot.checked_sub(first);
            let value = column.and_then(|k| run.records.computed.get(k as usize));
            value.copied().ok_or(Failure::Sink)
        };
        let _ = replay_stream(
            &schedule,
            transcript,
            &mut values.clone(),
            &run,
            &wire,
            columns,
            out,
        )
        .unwrap();
        receipt(&run, log_t)
    }

    // keep: (a) borrowing a device table with later sheets uses the caller's lease and replays the same receipt as host upload
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn device_natives_resident_rows_match_host_upload() {
        for synthetic in
            std::iter::once(Synthetic::new(5, (20, 20), 17)).chain(Synthetic::exempt(13))
        {
            check_device_resident_rows(&synthetic);
        }
    }

    fn check_device_resident_rows(synthetic: &Synthetic) {
        let log_t = synthetic.rows.len().ilog2() as usize;
        let schedule = synthetic.schedule();
        let inputs = synthetic.inputs();
        let values = values(&schedule, [F128::zero(); MEMBERS]);
        let start = EndState::capture(&tape()).unwrap();
        let uploaded = run_on_device(
            &schedule,
            &synthetic.layout,
            &inputs,
            &synthetic.rows,
            &values,
            &start,
        );
        let mut shape = Shape::new(log_t as u32, 2, Vec::new());
        let mut packed = row_fields(&synthetic.rows);
        packed.resize(4 << log_t, F128::one());
        let rows_id = shape.table(packed.len(), 0..=0).unwrap();
        let declaration = NativesDeclaration::new_with_resident_rows(
            &mut shape,
            schedule,
            &synthetic.layout,
            0..=0,
        )
        .unwrap();
        let device = Device::new(0, &shape).unwrap();
        let ctx = device.begin().unwrap();
        let resident = DeviceTable::from_host(&ctx, rows_id, &packed).unwrap();
        let prepared = declaration
            .prepare_with_resident_rows(&ctx, &inputs, &resident)
            .unwrap();
        assert!(ptr::eq(prepared.rows.table(), &raw const resident));
        assert_eq!(
            prepared.launches(TailMode::Graph).unwrap(),
            declaration.lowered.spans.len()
        );
        assert_eq!(
            prepared.run(&start, &values, TailMode::Graph).unwrap(),
            uploaded
        );
    }

    // keep: (a) on a device, each configuration's native batch proves through ProofContext with the CPU's bytes
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn device_natives_prove_with_cpu_bytes() {
        matches_cpu(prove_on_device);
    }
}
