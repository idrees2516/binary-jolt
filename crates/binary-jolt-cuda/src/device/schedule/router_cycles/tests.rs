#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use std::cell::Cell;
use std::ffi::c_void;
use std::ptr;
use std::sync::Arc;

#[cfg(feature = "cuda")]
use binary_jolt_arith::{Addon, Configuration, CycleFacts, Layout as TraceGeometry};
use binary_jolt_kernels::router::cycle::RouterRoundPlan;
#[cfg(feature = "cuda")]
use binary_jolt_kernels::router::cycle::{RouterCycleMember, RoutersCycleCore};
#[cfg(feature = "cuda")]
use binary_jolt_kernels::router::lift::source_lift_deferred;
use binary_jolt_kernels::router::lift::{lift_plan, LiftPlan};
use binary_jolt_kernels::router::shape::{synthetic_router_shapes, RouterShape};
#[cfg(feature = "cuda")]
use binary_jolt_kernels::source::layout::TraceLayout;
#[cfg(feature = "cuda")]
use binary_jolt_kernels::source::trace::TraceView;
use binary_jolt_kernels::source::{CycleSource, ValidatedTrace};
#[cfg(feature = "cuda")]
use binary_jolt_kernels::source::{OptionalGroup, PrepareRequest};
use binary_jolt_kernels::synth::{SynthProfile, SyntheticTrace};
use binary_jolt_pcs::backend::CheckedCommitShape;
#[cfg(feature = "cuda")]
use binary_jolt_prover::key::StaticBytecode;
#[cfg(feature = "cuda")]
use binary_jolt_prover::optimized::routers::router_shapes;
#[cfg(feature = "cuda")]
use binary_jolt_prover::plane::{BinaryJoltWitness, WitnessTraceRef};
#[cfg(feature = "cuda")]
use binary_jolt_prover::test_programs::{program_facts_under, Program};
#[cfg(feature = "cuda")]
use binary_jolt_transcript::schedule::{run_host, OpSink, ProducerInputs, RoundMessage, Values};
use binary_jolt_transcript::schedule::{BatchClaim, Channel, RoundEncoding, ValueRange};
#[cfg(feature = "cuda")]
use binary_jolt_transcript::LaneKeccak;
use binary_jolt_verifier::commitment::BitsGeometry;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::program::ProgramMode;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::public::routes::RouteTensors;
use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
use jolt_sumcheck::GroupMemberInput;
#[cfg(feature = "cuda")]
use jolt_sumcheck::{GroupedRounds, ProveRounds};
#[cfg(feature = "cuda")]
use jolt_transcript::{protocol_tag, ProverState, TAG_BYTES};

use super::state::FIELDS;
use super::*;
use crate::device::budget::ROUTER_CYCLES;
use crate::device::{fits, ExpandCapacity, DEVICE_BYTES};

/// A named change to a good set of regions.
type Tamper = (&'static str, fn(&mut Regions<Region>));

#[cfg(feature = "cuda")]
const TAG: [u8; TAG_BYTES] = protocol_tag(b"folded router cycles");
const BASE: usize = 1 << 24;
const ZERO: F128 = F128::from_raw(0);
const ONE: F128 = F128::from_raw(1);
/// The factor positions of each role, as `WeightedRoles::columns` orders them.
#[cfg(feature = "cuda")]
const ROLE_FACTORS: [&[usize]; SHAPES] = [&[0], &[1, 2, 3], &[1, 2, 4], &[1, 5], &[6, 7]];

#[cfg(feature = "cuda")]
fn tape() -> ProverState<LaneKeccak> {
    ProverState::new_with_seed(&TAG.into(), &11u64, [0; 32])
}

fn field(seed: u64) -> F128 {
    let mix = |x: u64| x.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29) ^ x;
    F128::from_raw(u128::from(mix(seed)) << 64 | u128::from(mix(!seed)))
}

fn point(len: usize, seed: u64) -> Vec<F128> {
    (0..len as u64).map(|k| field(seed << 16 | k)).collect()
}

/// The value at `point` of the multilinear extension of `column`.
#[cfg(feature = "cuda")]
fn evaluate(column: &[F128], point: &[F128]) -> F128 {
    let weights = equality(point);
    column.iter().zip(&weights).map(|(&v, &w)| v * w).sum()
}

/// Slot layout of a synthetic `router.cycles` schedule: the member claims,
/// the batching draws, one challenge per round, then the terminal outputs.
#[derive(Clone, Copy)]
struct Layout {
    log_t: usize,
    members: usize,
    outputs: usize,
}

impl Layout {
    fn challenges(self) -> u32 {
        2 * self.members as u32
    }

    fn out(self) -> u32 {
        self.challenges() + self.log_t as u32
    }

    fn slots(self) -> u32 {
        self.out() + self.outputs as u32
    }
}

/// The batch claim of `layout`: member claims, then the batching draws.
fn batch_claim(layout: Layout) -> BatchClaim {
    let members = layout.members as u32;
    BatchClaim {
        inputs: ValueRange {
            start: 0,
            len: members,
        },
        coefficients: ValueRange {
            start: members,
            len: members,
        },
    }
}

/// The batch at `layout`: draws, rounds of degree `degree` and challenges,
/// then the outputs in absorbs of `split` fields and the rest.
fn schedule_with(layout: Layout, degree: usize, split: usize) -> Schedule {
    build(layout, degree, split, batch_claim(layout), None)
}

/// [`schedule_with`] under `claim`, with `extra` first when given.
fn build(
    layout: Layout,
    degree: usize,
    split: usize,
    claim: BatchClaim,
    extra: Option<Op>,
) -> Schedule {
    let rounds = Rounds {
        degree,
        encoding: RoundEncoding::Private,
        digests: 0,
    };
    build_with(layout, rounds, split, claim, extra)
}

/// How [`build_with`] encodes its rounds, and the digest slots it declares.
#[derive(Clone, Copy)]
struct Rounds {
    degree: usize,
    encoding: RoundEncoding,
    digests: u32,
}

/// [`build`] with `rounds`.
fn build_with(
    layout: Layout,
    rounds: Rounds,
    split: usize,
    claim: BatchClaim,
    extra: Option<Op>,
) -> Schedule {
    let Rounds {
        degree,
        encoding,
        digests,
    } = rounds;
    let mut builder = Schedule::builder(layout.slots(), digests, 0);
    let members = layout.members as u32;
    if let Some(op) = extra {
        builder.push(op).unwrap();
    }
    builder
        .push(Op::Squeeze {
            into: ValueRange {
                start: members,
                len: members,
            },
        })
        .unwrap();
    for round in 0..layout.log_t as u32 {
        builder
            .push(Op::AbsorbRound {
                round,
                form: RoundForm::Plain { degree },
                encoding,
            })
            .unwrap();
        builder
            .push(Op::Squeeze {
                into: ValueRange {
                    start: layout.challenges() + round,
                    len: 1,
                },
            })
            .unwrap();
    }
    let split = split.min(layout.outputs) as u32;
    for (start, len) in [(0, split), (split, layout.outputs as u32 - split)] {
        builder
            .push(Op::Absorb {
                channel: Channel::Public,
                values: ValueRange {
                    start: layout.out() + start,
                    len,
                },
                source: FieldSource::Computed,
            })
            .unwrap();
    }
    builder.build(Some(claim)).unwrap()
}

fn schedule(layout: Layout) -> Schedule {
    schedule_with(layout, DEGREE, SHAPES)
}

fn plan_for(layout: Layout, additive: bool) -> Result<RouterCyclesPlan, ScheduleError> {
    RouterCyclesPlan::new(&schedule(layout), layout.log_t, additive)
}

#[cfg(feature = "cuda")]
struct ResidentOpenings {
    columns: Vec<(RouterCyclesOpening, Vec<F128>)>,
}

/// A trace with its five router shapes and the CPU's lift.
struct Fixture<S: CycleSource = SyntheticTrace> {
    log_t: usize,
    trace: ValidatedTrace<S>,
    #[cfg(feature = "cuda")]
    shapes: Vec<RouterShape>,
    #[cfg(feature = "cuda")]
    x: Vec<F128>,
    #[cfg(feature = "cuda")]
    r_cycle: Vec<F128>,
    #[cfg(feature = "cuda")]
    unit: RouterRoundPlan,
    image: RouterCyclesImage,
    /// Each column at every cycle, unscaled: sources, factors, then the flag.
    #[cfg(feature = "cuda")]
    dense: Vec<Vec<F128>>,
    flags: Option<Vec<bool>>,
    #[cfg(feature = "cuda")]
    resident: Option<ResidentOpenings>,
}

impl Fixture {
    fn new(log_t: usize, seed: u64, additive: bool) -> Self {
        let rows = 1 << log_t.saturating_sub(2);
        let source =
            Arc::new(SyntheticTrace::new(SynthProfile::AllRows, log_t, rows, seed).unwrap());
        let flags = additive.then(|| {
            (0..source.cycles())
                .map(|c| source.bytecode_index(c) % 3 == 1)
                .collect::<Vec<_>>()
        });
        let shapes = synthetic_router_shapes().unwrap();
        Self::from_trace(source.clone(), shapes, seed, flags, |lift, unit| {
            RouterCyclesImage::compile(source.as_ref(), lift, unit, additive).unwrap()
        })
    }
}

impl<S: CycleSource> Fixture<S> {
    fn from_trace(
        source: Arc<S>,
        shapes: Vec<RouterShape>,
        seed: u64,
        flags: Option<Vec<bool>>,
        compile: impl FnOnce(&LiftPlan, &RouterRoundPlan) -> RouterCyclesImage,
    ) -> Self {
        let log_t = source.cycles().ilog2() as usize;
        let trace = ValidatedTrace::new(source.clone()).unwrap();
        let x = point(17, seed);
        #[cfg(feature = "cuda")]
        let mut r_cycle = point(log_t, seed + 1);
        #[cfg(feature = "cuda")]
        if seed % 3 == 2 {
            // A singular coordinate: round 0's linear factor has `l1 = 0`.
            r_cycle[0] = ZERO;
        }
        let unit_members: Vec<_> = (0..SHAPES)
            .map(|slot| GroupMemberInput {
                slot,
                coefficient: ONE,
                input_claim: ZERO,
            })
            .collect();
        let unit = RouterRoundPlan::new(&shapes, &x, &unit_members).unwrap();
        let lift = lift_plan(&trace, &shapes, &x).unwrap();
        let image = compile(&lift, &unit);
        #[cfg(feature = "cuda")]
        let dense = {
            let (deferred, _) = source_lift_deferred(&trace, &shapes, &x, |_| true).unwrap();
            let mut dense = deferred.materialize_tables();
            for (table, &column) in unit.tables().iter().zip(unit.columns()) {
                dense.push(
                    (0..source.cycles())
                        .map(|c| source.digit(column, c).map_or(ZERO, |d| table[d]))
                        .collect(),
                );
            }
            if let Some(flags) = &flags {
                dense.push(
                    flags
                        .iter()
                        .map(|&f| F128::from_raw(u128::from(f)))
                        .collect(),
                );
            }
            dense
        };
        Self {
            log_t,
            trace,
            #[cfg(feature = "cuda")]
            shapes,
            #[cfg(feature = "cuda")]
            x,
            #[cfg(feature = "cuda")]
            r_cycle,
            #[cfg(feature = "cuda")]
            unit,
            image,
            #[cfg(feature = "cuda")]
            dense,
            flags,
            #[cfg(feature = "cuda")]
            resident: None,
        }
    }

    fn layout(&self) -> Layout {
        #[cfg(feature = "cuda")]
        let outputs = self.resident.as_ref().map_or(
            SHAPES + FACTORS + usize::from(self.flags.is_some()),
            |resident| resident.columns.len(),
        );
        #[cfg(not(feature = "cuda"))]
        let outputs = SHAPES + FACTORS + usize::from(self.flags.is_some());
        Layout {
            log_t: self.log_t,
            members: SHAPES,
            outputs,
        }
    }

    fn plan(&self) -> RouterCyclesPlan {
        let layout = self.layout();
        let additive = self.flags.is_some();
        #[cfg(feature = "cuda")]
        if let Some(resident) = &self.resident {
            let openings: Vec<_> = resident
                .columns
                .iter()
                .map(|(opening, _)| *opening)
                .collect();
            return RouterCyclesPlan::build(
                &schedule(layout),
                self.log_t,
                additive,
                std::array::from_fn(|i| i),
                Some(&openings),
            )
            .unwrap();
        }
        plan_for(layout, additive).unwrap()
    }

    /// Each shape's honest claim at `r_cycle`.
    #[cfg(feature = "cuda")]
    fn claims(&self) -> Vec<F128> {
        let weights = equality(&self.r_cycle);
        let roles = self.unit.roles();
        let mut claims = vec![ZERO; SHAPES];
        for (role, factors) in ROLE_FACTORS.iter().enumerate() {
            let shape = roles.sources()[role];
            claims[shape] = (0..1 << self.log_t)
                .map(|c| {
                    let mut selector: F128 = (factors.iter())
                        .map(|&p| self.dense[SHAPES + roles.columns()[p]][c])
                        .product();
                    if role == 4 && self.flags.is_some() {
                        selector += self.dense[COLUMNS - 1][c];
                    }
                    weights[c] * self.dense[shape][c] * selector
                })
                .sum();
        }
        claims
    }

    #[cfg(feature = "cuda")]
    fn values(&self) -> Values {
        let layout = self.layout();
        let mut fields = vec![None; layout.slots() as usize];
        for (slot, claim) in self.claims().into_iter().enumerate() {
            fields[slot] = Some(claim);
        }
        Values::new(fields, Vec::new())
    }

    #[cfg(feature = "cuda")]
    fn optional_group(&self) -> OptionalGroup {
        let request = PrepareRequest {
            present: vec![],
            optional: vec![RoutersCycleCore::columns(&self.shapes)],
        };
        let (_, mut groups) =
            ValidatedTrace::prepare(Arc::clone(self.trace.source()), request).unwrap();
        groups.optional.remove(0)
    }
}

#[cfg(feature = "cuda")]
fn resident_fixture(additive: bool, compress_suffix: bool) -> Fixture<TraceView<u64>> {
    resident_fixture_at(6, additive, compress_suffix)
}

#[cfg(feature = "cuda")]
fn resident_fixture_at(
    log_t: u8,
    additive: bool,
    compress_suffix: bool,
) -> Fixture<TraceView<u64>> {
    let configuration = if additive {
        Configuration::RV64I.with(Addon::Xgf128)
    } else {
        Configuration::RV64I
    };
    let (_, _, mut witness, mut facts) = program_facts_under(
        Program::ByteCopy,
        log_t,
        ProgramMode::Committed,
        configuration,
    );
    if additive {
        let bytecode = (**witness.bytecode()).clone().with_continuations().unwrap();
        let pad_pc = bytecode.pad_pc().unwrap();
        let [.., penultimate, last] = facts.as_mut_slice() else {
            unreachable!("ByteCopy runs at least two cycles");
        };
        penultimate.next_pc = pad_pc;
        *last = CycleFacts {
            bytecode_index: bytecode.pad_index().unwrap() as u32,
            next_pc: pad_pc,
            ..CycleFacts::default()
        };
        let layout = TraceGeometry::new_with_configuration(
            bytecode.log_K(),
            witness.layout().log_K_ram(),
            witness.layout().lowest_address(),
            configuration,
        )
        .unwrap();
        witness = BinaryJoltWitness::from_facts(
            layout,
            StaticBytecode::new(Arc::new(bytecode)).unwrap(),
            &facts,
            witness.initial_ram().to_vec(),
        )
        .unwrap();
    }
    let WitnessTraceRef::Narrow(trace) = witness.trace() else {
        unreachable!("fixture digits fit in a word");
    };
    let source = trace.view();
    let layout = witness.layout();
    let columns = TraceLayout::new(layout);
    let bytecode = witness.bytecode().rows();
    let routes = RouteTensors::lane(layout, false).unwrap();
    let shapes = router_shapes(&columns, layout, &routes).unwrap();
    let flags = additive.then(|| {
        let flags: Vec<_> = (0..source.cycles())
            .map(|c| bytecode[source.bytecode_index(c)].exit)
            .collect();
        assert_eq!(flags.iter().filter(|&&exit| exit).count(), 1);
        flags
    });
    let mut fixture = Fixture::from_trace(Arc::clone(source), shapes, 1560, flags, |lift, unit| {
        let program = Arc::new(ResidentProgram::new(lift, unit, &columns, bytecode).unwrap());
        let reference =
            RouterCyclesImage::compile_resident(lift, unit, additive, &columns, &program).unwrap();
        let mut shape = Shape::new(u32::from(log_t), 1, Vec::new());
        let device = ResidentProgram::declare(&mut shape, lift, unit, &columns, bytecode).unwrap();
        let compact =
            RouterCyclesImage::compile_resident(lift, unit, additive, &columns, &device).unwrap();
        let prefix = compact.values();
        let args = compact.args();
        assert_eq!(args.rows as usize, prefix.len());
        assert_eq!(args.endpoints as usize, prefix.len() + 5 * bytecode.len());
        assert_eq!(
            compact.device_fields(),
            prefix.len() + 10 * bytecode.len() + 5
        );
        let recipes = &prefix[prefix.len() - 25..];
        let expected = reference.values();
        for (row, packed) in device.packed().as_chunks::<3>().0.iter().enumerate() {
            let lift_word = |word: u64| {
                (0..8)
                    .map(|i| prefix[i * 256 + ((word >> (8 * i)) & 255) as usize])
                    .sum::<F128>()
            };
            let words = [packed[0], packed[1]].map(F128::to_raw);
            let values = [
                words[0] as u64,
                (words[0] >> 64) as u64,
                words[1] as u64,
                (words[1] >> 64) as u64,
            ]
            .map(lift_word);
            let endpoint = reference.args().endpoints as usize + 1 + 5 * row;
            assert_eq!(values, expected[endpoint..endpoint + 4]);
            assert_eq!(packed[2], expected[endpoint + 4]);
            for (s, recipe) in recipes.as_chunks::<5>().0.iter().enumerate() {
                let value = recipe[0]
                    + recipe[1..]
                        .iter()
                        .zip(values)
                        .map(|(&c, w)| c * w)
                        .sum::<F128>();
                assert_eq!(
                    value,
                    expected[reference.args().rows as usize + row * SHAPES + s]
                );
            }
        }
        reference
    });
    let lift = lift_plan(&fixture.trace, &fixture.shapes, &fixture.x).unwrap();
    let words = [
        (
            RouterCyclesOpening::Word(SourceWord::Rs1Value),
            (0..source.cycles())
                .map(|c| {
                    lift.lift()
                        .evaluate(source.trace_word(TraceLayout::rs1_value(), c))
                })
                .collect(),
        ),
        (
            RouterCyclesOpening::Word(SourceWord::PC),
            (0..source.cycles())
                .map(|c| {
                    lift.lift()
                        .evaluate(source.bytecode_word(TraceLayout::pc(), source.bytecode_index(c)))
                })
                .collect(),
        ),
    ];
    let factors = [
        (Factor::Variant, columns.variant()),
        (Factor::Pos(0), columns.pos(0).unwrap()),
        (Factor::AccessKind, columns.access_kind()),
        (Factor::ShouldBranch, columns.should_branch()),
    ]
    .map(|(factor, column)| {
        let index = fixture
            .unit
            .columns()
            .iter()
            .position(|&c| c == column)
            .unwrap();
        (
            RouterCyclesOpening::Factor(factor),
            fixture.dense[SHAPES + index].clone(),
        )
    });
    let mut openings: Vec<_> = words.into_iter().chain(factors).collect();
    if additive {
        openings.push((
            RouterCyclesOpening::Exit,
            fixture.dense[COLUMNS - 1].clone(),
        ));
    }
    let _ = compress_suffix;
    fixture.resident = Some(ResidentOpenings { columns: openings });
    fixture
}

/// The CPU reference: the weighted `RoutersCycleCore` for the native
/// members, and the dense columns' values at the final point for the outputs.
#[cfg(feature = "cuda")]
struct Reference<'a, S: CycleSource> {
    fixture: &'a Fixture<S>,
    core: RoutersCycleCore,
    members: Vec<RouterCycleMember>,
    claim: F128,
    message: Vec<F128>,
    outputs: Vec<F128>,
}

#[cfg(feature = "cuda")]
impl<'a, S: CycleSource> Reference<'a, S> {
    fn new(fixture: &'a Fixture<S>) -> Self {
        let (deferred, _) =
            source_lift_deferred(&fixture.trace, &fixture.shapes, &fixture.x, |_| true).unwrap();
        let mut core = RoutersCycleCore::new(
            fixture.optional_group(),
            &fixture.shapes,
            &fixture.r_cycle,
            &fixture.x,
            deferred.materialize_tables(),
        )
        .unwrap();
        if let Some(flags) = &fixture.flags {
            let branch = fixture.unit.roles().sources()[4];
            core = core.with_additive(branch, flags.clone()).unwrap();
        }
        let members = core.members();
        Self {
            fixture,
            core,
            members,
            claim: ZERO,
            message: Vec::new(),
            outputs: Vec::new(),
        }
    }

    /// Configures the core for round 0 under draws `squeezed` and `claims`,
    /// and returns the batched claim.
    fn configure(&mut self, squeezed: &[F128], claims: &[F128]) -> F128 {
        let inputs: Vec<_> = (0..SHAPES)
            .map(|slot| GroupMemberInput {
                slot,
                coefficient: squeezed[slot],
                input_claim: claims[slot],
            })
            .collect();
        self.core.configure(&inputs).unwrap();
        inputs.iter().map(|i| i.coefficient * i.input_claim).sum()
    }

    /// Round `round`'s wire `[c0, c2, c3, c4, c5, c1]` under draws `squeezed`.
    fn round(&mut self, round: usize, squeezed: &[F128]) -> [F128; DEGREE + 1] {
        let bind = round.checked_sub(1).map(|k| squeezed[SHAPES + k]);
        self.claim = match bind {
            None => self.configure(squeezed, &self.fixture.claims()),
            Some(r) => (self.message.iter().rev()).fold(ZERO, |v, &c| v * r + c),
        };
        let message = self.core.prove_round(bind, round, self.claim).unwrap();
        for member in &mut self.members {
            member.accept_group_round(bind, round).unwrap();
        }
        let mut total = message.coefficients().to_vec();
        total.resize(DEGREE + 1, ZERO);
        self.message = total.clone();
        [total[0], total[2], total[3], total[4], total[5], total[1]]
    }

    /// The outputs at the final point, after checking every CPU member's
    /// terminal values against them.
    fn outputs(&mut self, squeezed: &[F128]) -> Vec<F128> {
        let fixture = self.fixture;
        let point = &squeezed[SHAPES..SHAPES + fixture.log_t];
        let last = point[fixture.log_t - 1];
        self.core.finish_rounds(last).unwrap();
        for member in &mut self.members {
            member.accept_group_finish(last).unwrap();
        }
        let outputs: Vec<F128> = fixture.dense.iter().map(|c| evaluate(c, point)).collect();
        let roles = fixture.unit.roles();
        for (role, factors) in ROLE_FACTORS.iter().enumerate() {
            let shape = roles.sources()[role];
            let (source, mut selectors) = self.members[shape].final_values().unwrap();
            assert_eq!(source, outputs[shape], "shape {shape} source");
            let mut expected: Vec<_> = (factors.iter())
                .map(|&p| outputs[SHAPES + roles.columns()[p]])
                .collect();
            if role == 4 && fixture.flags.is_some() {
                assert_eq!(selectors.pop(), Some(outputs[COLUMNS - 1]), "additive");
            }
            selectors.sort_unstable_by_key(|v| v.to_raw());
            expected.sort_unstable_by_key(|v| v.to_raw());
            assert_eq!(selectors, expected, "shape {shape} selectors");
        }
        if let Some(resident) = &fixture.resident {
            resident
                .columns
                .iter()
                .map(|(_, column)| evaluate(column, point))
                .collect()
        } else {
            outputs
        }
    }
}

#[cfg(feature = "cuda")]
impl<S: CycleSource> OpSink for Reference<'_, S> {
    fn round_message(
        &mut self,
        round: u32,
        inputs: ProducerInputs<'_>,
    ) -> Result<RoundMessage, Failure> {
        let wire = self.round(round as usize, inputs.recorded.squeezed);
        Ok(RoundMessage {
            compressed: wire[..DEGREE].to_vec(),
            omitted: wire[DEGREE],
        })
    }

    fn computed_field(&mut self, slot: u32, inputs: ProducerInputs<'_>) -> Result<F128, Failure> {
        let offset = (slot - self.fixture.layout().out()) as usize;
        if self.outputs.is_empty() {
            self.outputs = self.outputs(inputs.recorded.squeezed);
        }
        self.outputs.get(offset).copied().ok_or(Failure::Sink)
    }
}

/// Disjoint fake device addresses for pure Rust core/step refusal tests.
#[derive(Default)]
struct FakeRegions(Cell<usize>);

impl FakeRegions {
    fn place(&self, bytes: usize) -> usize {
        let start = self.0.get().next_multiple_of(16);
        self.0.set(start + bytes.max(1));
        BASE + start
    }

    fn region(&self, fields: usize) -> Region {
        Region {
            address: self.place(fields * size_of::<F128>()),
            fields,
            read_only: false,
        }
    }

    fn raw(&self, len: usize, elem_bytes: usize) -> Raw {
        Raw {
            address: self.place(len * elem_bytes),
            len,
        }
    }
}

/// Counts kernel launches on refusal tests that expect zero launches.
#[derive(Default)]
struct Noop(Cell<usize>);

impl Kernels for Noop {
    unsafe fn launch(&self, _: Launch<'_>, _: Handle) -> Status {
        self.0.set(self.0.get() + 1);
        SUCCESS
    }
}

/// A schedule step with draw `k` at field `k` of `draws`, the first `drawn`
/// set, leasing every region but `omitted`, with the schedule's status field
/// at `status`.
#[derive(Clone, Copy)]
struct Step {
    index: usize,
    op: Op,
    draws: Region,
    drawn: usize,
    out: Region,
    status: Region,
    omitted: Option<Region>,
}

fn address(region: Region, index: usize) -> *const c_void {
    ptr::without_provenance(region.address + index * size_of::<F128>())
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
            .then(|| address(self.draws, draw))
            .ok_or(Failure::UnsetValue)
    }

    fn input(&self, table: Region) -> Result<*const c_void, Failure> {
        (self.omitted != Some(table))
            .then(|| address(table, 0))
            .ok_or(Failure::Sink)
    }

    fn destination(&self) -> (*mut c_void, Handle) {
        (address(self.out, 0).cast_mut(), ptr::null_mut())
    }
}

impl StatusField for Step {
    fn status(&self) -> *mut c_void {
        address(self.status, 0).cast_mut()
    }
}

/// Fake disjoint regions matching `fixture`'s shapes for refusal tests.
fn fake_regions<S: CycleSource>(
    arena: &FakeRegions,
    fixture: &Fixture<S>,
    plan: &RouterCyclesPlan,
) -> Regions<Region> {
    let source = fixture.trace.source().as_ref();
    let cycles = source.cycles();
    let words: Vec<_> = (0..source.trace_words())
        .map(|_| arena.raw(cycles, size_of::<u64>()))
        .collect();
    let index = arena.raw(cycles, size_of::<u32>());
    let digits = (fixture.image.layout().digits != 0)
        .then(|| arena.raw(digit_words(source, &fixture.image).len(), size_of::<u64>()));
    let flags = fixture
        .flags
        .as_ref()
        .map(|_| arena.raw(cycles.div_ceil(64), size_of::<u64>()));
    let [a, b] = plan.bank_fields();
    Regions {
        words,
        index,
        digits,
        flags,
        image: arena.region(fixture.image.values().len()),
        public: arena.region(plan.public_fields()),
        banks: [arena.region(a * COLUMNS), arena.region(b * COLUMNS)],
        state: arena.region(FIELDS),
        resident: None,
        endpoint: None,
    }
}

/// The launches a run of `plan` enqueues, in order.
fn launches(plan: &RouterCyclesPlan) -> Vec<&'static str> {
    let mut log = Vec::new();
    for &(_, step) in plan.steps() {
        match step {
            RouterCyclesStep::Round { round, .. } => {
                if round == 0 {
                    log.push("configure");
                }
                log.push("round");
                log.push("finish");
            }
            RouterCyclesStep::Terminal { .. } => log.push("terminal"),
        }
    }
    log
}

#[cfg(feature = "cuda")]
fn check_resident_image_transfers(fixture: &Fixture<TraceView<u64>>) {
    use crate::device::{Device, DeviceTelemetry};

    let reference = fixture.image.resident.as_ref().unwrap();
    let layout = TraceLayout::new(&reference.origin().layout);
    let mut shape = Shape::new(fixture.log_t as u32, 1, Vec::new());
    let lift = lift_plan(&fixture.trace, &fixture.shapes, &fixture.x).unwrap();
    let program =
        ResidentProgram::declare(&mut shape, &lift, &fixture.unit, &layout, reference.rows())
            .unwrap();
    let stream = StreamInputs::new(program.shared_rows(), program.origin());
    let additive = fixture.flags.is_some();
    let image =
        RouterCyclesImage::compile_resident(&lift, &fixture.unit, additive, &layout, &program)
            .unwrap();
    let id = shape
        .table(image.device_fields(), ROUTER_CYCLES..=ROUTER_CYCLES)
        .unwrap();
    let device = Device::new(0, &shape).unwrap();
    let ctx = device.begin().unwrap();
    let members = (0..SHAPES)
        .map(|slot| GroupMemberInput {
            slot,
            coefficient: ONE,
            input_claim: ZERO,
        })
        .collect::<Vec<_>>();
    for cut in 0..3 {
        let x = point(17, 2300 + cut);
        let lift = lift_plan(&fixture.trace, &fixture.shapes, &x).unwrap();
        let unit = RouterRoundPlan::new(&fixture.shapes, &x, &members).unwrap();
        let image =
            RouterCyclesImage::compile_resident(&lift, &unit, additive, &layout, &program).unwrap();
        let before = DeviceTelemetry::local();
        let staged = DeviceImage::prepare(&ctx, id, &image, Some(&stream)).unwrap();
        let delta = DeviceTelemetry::local().since(before);
        let fixed = if cut == 0 { program.packed().len() } else { 0 };
        assert_eq!(delta.h2d_bytes, (image.values().len() + fixed) as u64 * 16);
        assert_eq!(delta.d2h_bytes, 0);
        assert_eq!(staged.table.len(), image.device_fields());
        assert_eq!(delta.launches, 1);
        let expected =
            RouterCyclesImage::compile_resident(&lift, &unit, additive, &layout, reference)
                .unwrap();
        let actual = staged.table.to_host().unwrap();
        let start = expected.args().rows as usize;
        let end = start + SHAPES * reference.rows().len();
        assert_eq!(
            &actual[image.args().rows as usize..image.args().endpoints as usize],
            &expected.values()[start..end]
        );
        assert_eq!(
            &actual[image.args().endpoints as usize..],
            &expected.values()[expected.args().endpoints as usize..]
        );
    }
}

// keep: (c) the plan accepts exactly the five-member router.cycles batch shape with private rounds, takes its member coefficients from the schedule's batch claim, and fails closed on every other
#[test]
fn plan_fails_closed_on_other_schedules() {
    let layout = Layout {
        log_t: 4,
        members: SHAPES,
        outputs: SHAPES + FACTORS + 1,
    };
    let plan = plan_for(layout, true).unwrap();
    assert_eq!(plan.steps().len(), layout.log_t + 2);
    assert_eq!(plan.first_write(), 3);
    assert_eq!(plan.batch_claim(), batch_claim(layout));
    assert_eq!(plan.coefficients, [0, 1, 2, 3, 4]);
    let refused = |schedule: &Schedule, log_t: usize, additive| {
        RouterCyclesPlan::new(schedule, log_t, additive).is_err()
    };
    let primary = schedule(layout);
    // Canonical grinds follow the absorbed message and precede the bind.
    let with_grinds = |nonce_offset| {
        let mut builder = Schedule::builder(layout.slots(), 0, layout.log_t as u32 + 1);
        for &op in primary.ops() {
            builder.push(op).unwrap();
            if let Op::AbsorbRound { round, .. } = op {
                builder
                    .push(Op::Grind {
                        bits: 1,
                        nonce: round + nonce_offset,
                    })
                    .unwrap();
            }
        }
        builder.build(Some(batch_claim(layout))).unwrap()
    };
    assert!(!refused(&with_grinds(0), 4, true), "canonical grinds");
    assert!(refused(&with_grinds(1), 4, true), "wrong grind nonce index");
    assert!(refused(&primary, 5, true), "log T");
    assert!(refused(&primary, 3, true), "log T");
    assert!(refused(&primary, 4, false), "outputs");
    assert!(refused(&primary, 0, true), "empty");
    let max = usize::from(LOG_T_MAX);
    let at_max = Layout {
        log_t: max,
        ..layout
    };
    let above_max = Layout {
        log_t: max + 1,
        ..layout
    };
    assert!(plan_for(at_max, true).is_ok());
    assert!(plan_for(above_max, true).is_err());
    let degree = schedule_with(layout, DEGREE - 1, SHAPES);
    assert!(refused(&degree, 4, true), "degree");
    let public = Rounds {
        degree: DEGREE,
        encoding: RoundEncoding::PublicWords { prefix: 1 },
        digests: 0,
    };
    let public = build_with(layout, public, SHAPES, batch_claim(layout), None);
    assert!(refused(&public, 4, true), "public words");
    for members in [SHAPES + 1, SHAPES + 6] {
        let many = Layout { members, ..layout };
        assert!(refused(&schedule(many), 4, true), "{members} members");
    }
    // The batch claim decides which draws weight the members.
    let claim = batch_claim(layout);
    let range = |start, len| ValueRange { start, len };
    let with = |claim: BatchClaim| build(layout, DEGREE, SHAPES, claim, None);
    let late = BatchClaim {
        inputs: range(0, 2),
        coefficients: range(layout.challenges(), 2),
    };
    let undrawn = BatchClaim {
        inputs: range(layout.members as u32, layout.members as u32),
        coefficients: range(0, layout.members as u32),
    };
    let drawn_inputs = BatchClaim {
        inputs: claim.coefficients,
        ..claim
    };
    let few = BatchClaim {
        inputs: range(0, SHAPES as u32 - 1),
        coefficients: range(layout.members as u32, SHAPES as u32 - 1),
    };
    for (name, claim) in [
        ("late draw", late),
        ("undrawn", undrawn),
        ("drawn input", drawn_inputs),
        ("few members", few),
    ] {
        assert!(refused(&with(claim), 4, true), "{name}");
    }
    // A coefficient slot drawn twice before round 0 takes its later draw.
    let redrawn = Op::Squeeze {
        into: claim.coefficients,
    };
    let twice = build(layout, DEGREE, SHAPES, claim, Some(redrawn));
    let shifted = RouterCyclesPlan::new(&twice, 4, true).unwrap();
    assert_eq!(shifted.coefficients, [5, 6, 7, 8, 9]);
    let extra = build(layout, DEGREE, SHAPES, claim, Some(Op::AbsorbWord(7)));
    assert!(refused(&extra, 4, true), "other op");
    // Every op outside the plan, or a different op at a planned index, is refused.
    let (index, step) = plan.steps()[1];
    assert_eq!(plan.step_for(index, primary.ops()[index]), Ok(step));
    assert_eq!(
        plan.step_for(index + 1, primary.ops()[index + 1]),
        Err(Failure::Sink)
    );
    assert_eq!(
        plan.step_for(index, Op::AbsorbWord(0)),
        Err(Failure::TableShape)
    );
}

// keep: (b) an oversized squeeze returns a typed error before allocating draw records
#[test]
fn plan_rejects_oversized_squeeze() {
    let layout = Layout {
        log_t: 1,
        members: SHAPES,
        outputs: SHAPES + FACTORS,
    };
    let start = SHAPES as u32;
    let len = u32::MAX - 32;
    let mut builder = Schedule::builder(start + len, 0, 0);
    for op in [
        Op::Squeeze {
            into: ValueRange { start, len },
        },
        Op::AbsorbRound {
            round: 0,
            form: RoundForm::Plain { degree: DEGREE },
            encoding: RoundEncoding::Private,
        },
        Op::Squeeze {
            into: ValueRange { start, len: 1 },
        },
        Op::Absorb {
            channel: Channel::Public,
            values: ValueRange {
                start: layout.out(),
                len: layout.outputs as u32,
            },
            source: FieldSource::Computed,
        },
    ] {
        builder.push(op).unwrap();
    }
    let schedule = builder.build(Some(batch_claim(layout))).unwrap();
    assert!(matches!(
        RouterCyclesPlan::new(&schedule, layout.log_t, false),
        Err(ScheduleError::Op {
            op_index: 0,
            kind: Failure::TableShape,
        })
    ));
}

// keep: (c) the core refuses short, read-only or overlapping tables, and a word count, digit or flag table the image does not match
#[test]
fn core_fails_closed_on_bad_tables() {
    let fixture = Fixture::new(4, 1900, true);
    let plan = fixture.plan();
    let arena = FakeRegions::default();
    let good = fake_regions(&arena, &fixture, &plan);
    assert!(RouterCyclesCore::new(&plan, &fixture.image, good.clone()).is_ok());
    let tampers: Vec<Tamper> = vec![
        ("short bank a", |t| {
            t.banks[0] = Region {
                fields: t.banks[0].fields - 1,
                ..t.banks[0]
            }
        }),
        ("short bank b", |t| {
            t.banks[1] = Region {
                fields: t.banks[1].fields - 1,
                ..t.banks[1]
            }
        }),
        ("short state", |t| {
            t.state = Region {
                fields: t.state.fields - 1,
                ..t.state
            }
        }),
        ("short public", |t| {
            t.public = Region {
                fields: t.public.fields - 1,
                ..t.public
            }
        }),
        ("read-only state", |t| {
            t.state = Region {
                read_only: true,
                ..t.state
            }
        }),
        ("read-only bank", |t| {
            t.banks[1] = Region {
                read_only: true,
                ..t.banks[1]
            }
        }),
        ("overlap", |t| {
            t.banks[1] = Region {
                address: t.banks[0].address,
                ..t.banks[1]
            }
        }),
        ("words", |t| t.words.truncate(t.words.len() - 1)),
        ("word length", |t| t.words[0].len -= 1),
        ("index length", |t| t.index.len -= 1),
        ("digits", |t| t.digits = None),
        ("flags", |t| t.flags = None),
    ];
    for (name, tamper) in tampers {
        let mut tables = good.clone();
        tamper(&mut tables);
        assert!(
            RouterCyclesCore::new(&plan, &fixture.image, tables).is_err(),
            "{name}"
        );
    }
}

// keep: (c) a step holding other than the planned draws, or missing a lease, launches nothing
#[test]
fn unset_draws_and_unleased_tables_launch_nothing() {
    let fixture = Fixture::new(4, 1910, true);
    let plan = fixture.plan();
    let arena = FakeRegions::default();
    let noop = Noop::default();
    let tables = fake_regions(&arena, &fixture, &plan);
    let core = RouterCyclesCore::new(&plan, &fixture.image, tables.clone()).unwrap();
    let draws = arena.region(32);
    let out = arena.region(COLUMNS);
    let status = arena.region(1);
    for &(index, step) in plan.steps() {
        let op = schedule(fixture.layout()).ops()[index];
        let needed = match step {
            RouterCyclesStep::Round { round, .. } => SHAPES + round,
            RouterCyclesStep::Terminal { bind, .. } => bind + 1,
        };
        let enqueue_at = |drawn, omitted| Step {
            index,
            op,
            draws,
            drawn,
            out,
            status,
            omitted,
        };
        noop.0.set(0);
        assert_eq!(plan.draws_at(step), needed, "op {index}");
        for drawn in [needed - 1, needed + 1] {
            assert!(
                core.enqueue(&enqueue_at(drawn, None), &noop).is_err(),
                "op {index}: {drawn} draws"
            );
        }
        let used: Vec<_> = match step {
            RouterCyclesStep::Round { round, .. } => {
                let mut used = vec![tables.image, tables.public, tables.state];
                if round >= plan.first_write() {
                    used.push(tables.banks[usize::from(!plan.writes_a(round))]);
                }
                if round > plan.first_write() {
                    used.push(tables.banks[usize::from(!plan.writes_a(round - 1))]);
                }
                used
            }
            RouterCyclesStep::Terminal { .. } => {
                let last = plan.log_t() - 1;
                vec![
                    tables.banks[usize::from(!plan.writes_a(last))],
                    tables.state,
                ]
            }
        };
        for table in used {
            assert_eq!(
                core.enqueue(&enqueue_at(needed, Some(table)), &noop),
                Err(Failure::Sink),
                "op {index}: {table:?}"
            );
        }
        assert_eq!(noop.0.get(), 0, "op {index}: launched");
    }
}

// keep: (d) at log T 26 both banks take 42 bytes per cycle, within the 63 that the arena plan reserves for router.cycles native and links
#[test]
fn banks_fit_the_router_cycles_reservation() {
    let cycles = 1_u64 << 26;
    assert_eq!(bank_bytes(26), 42 * cycles);
    for log_t in 1..=30 {
        let bytes = bank_bytes(log_t);
        assert!(
            bytes <= 63 * (1 << log_t) + 2 * 2 * COLUMNS as u64 * 16,
            "log T {log_t}"
        );
    }
    let plan = plan_for(
        Layout {
            log_t: 26,
            members: SHAPES,
            outputs: SHAPES + FACTORS,
        },
        false,
    )
    .unwrap();
    assert_eq!(plan.bank_fields(), [1 << 23, 1 << 22]);
    assert!(FIELDS * size_of::<F128>() < 2 << 20);
}

// keep: (d) every launch argument matches its CUDA struct size, and a log T 26 run takes 55 launches
#[test]
fn argument_layouts_and_launch_count() {
    assert_eq!(size_of::<ImageArgs>(), 920);
    assert_eq!(size_of::<RoundArgs>(), 1192);
    assert_eq!(size_of::<ConfigureArgs>(), 232);
    assert_eq!(size_of::<FinishArgs>(), 104);
    assert_eq!(size_of::<EndpointArgs>(), 1328);
    assert_eq!(size_of::<TerminalArgs>(), 1112);
    let plan = plan_for(
        Layout {
            log_t: 26,
            members: SHAPES,
            outputs: SHAPES + FACTORS,
        },
        false,
    )
    .unwrap();
    assert_eq!(launches(&plan).len(), 1 + 2 * 26 + 2);
    assert_eq!(plan.producer_launches(), 55);
}

// keep: (b) the program lowers the schedule it validated and refuses an image or shape that does not match it; a log T 26 batch is 29 interpreter and 55 producer kernels, no grinds, in 57 spans
#[test]
fn program_binds_the_schedule_and_counts_graph_nodes() {
    let fixture = Fixture::new(4, 2100, true);
    let layout = fixture.layout();
    let program = |log_t: u32, schedule: Schedule, image: RouterCyclesImage| {
        let mut shape = Shape::new(log_t, 1, Vec::new());
        RouterCyclesProgram::new(&mut shape, schedule, image, 0..=0)
    };
    let bound = program(4, schedule(layout), fixture.image.clone()).unwrap();
    assert_eq!(bound.plan(), &fixture.plan());
    let nodes = bound.graph_nodes();
    let rounds = layout.log_t;
    assert_eq!(
        nodes,
        GraphNodes {
            interpreters: rounds + 3,
            producer: 1 + 2 * rounds + 2,
            grinds: 0,
            spans: 2 * (rounds + 2) + 1,
        }
    );
    assert_eq!(nodes.producer, launches(&fixture.plan()).len());
    let plain = Fixture::new(4, 2101, false);
    let image = || fixture.image.clone();
    assert!(program(5, schedule(layout), image()).is_err(), "log T");
    assert!(
        program(4, schedule(layout), plain.image.clone()).is_err(),
        "additive"
    );
    let members = Layout {
        members: SHAPES + 1,
        ..layout
    };
    assert!(program(4, schedule(members), image()).is_err(), "members");
    assert!(program(4, schedule(plain.layout()), plain.image.clone()).is_ok());

    let layout = Layout {
        log_t: 26,
        members: SHAPES,
        outputs: SHAPES + FACTORS,
    };
    let plan = plan_for(layout, false).unwrap();
    let mut shape = Shape::new(26, 1, Vec::new());
    let lowered = SchedulePlan::new(&mut shape, schedule(layout)).unwrap();
    let nodes = graph_nodes(&lowered, &plan);
    assert_eq!(
        nodes,
        GraphNodes {
            interpreters: 29,
            producer: 55,
            grinds: 0,
            spans: 57,
        }
    );
    assert_eq!(nodes.total(), 29 + 55);
}

// keep: (b) a program refused before or after it declares its tables leaves the shape's plan, and so its peak, unchanged, and the corrected program then plans as on a fresh shape
#[test]
fn refused_programs_leave_the_shape_unchanged() {
    let image = Fixture::new(4, 2200, true).image;
    let layout = Layout {
        log_t: 20,
        members: SHAPES,
        outputs: SHAPES + FACTORS + 1,
    };
    let live = 0..=9;
    let mut shape = Shape::new(20, 1, Vec::new());
    let before = fits(&shape).unwrap();
    let declare = |shape: &mut Shape, schedule| {
        RouterCyclesProgram::new(shape, schedule, image.clone(), live.clone())
    };
    // Public-word rounds are refused before any table is declared.
    let public = Rounds {
        degree: DEGREE,
        encoding: RoundEncoding::PublicWords { prefix: 1 },
        digests: 0,
    };
    let public = build_with(layout, public, SHAPES, batch_claim(layout), None);
    assert!(declare(&mut shape, public).is_err(), "public words");
    assert_eq!(fits(&shape).unwrap(), before, "public words");
    // The lowering refuses a data table past `u32` slots after the router
    // plan accepted the schedule and the program declared its tables.
    let wide = Rounds {
        degree: DEGREE,
        encoding: RoundEncoding::Private,
        digests: u32::MAX / 2,
    };
    let wide = build_with(layout, wide, SHAPES, batch_claim(layout), None);
    assert!(RouterCyclesPlan::new(&wide, layout.log_t, true).is_ok());
    assert!(declare(&mut shape, wide).is_err(), "lowering");
    assert_eq!(fits(&shape).unwrap(), before, "lowering");

    assert!(declare(&mut shape, schedule(layout)).is_ok());
    let mut fresh = Shape::new(20, 1, Vec::new());
    assert!(declare(&mut fresh, schedule(layout)).is_ok());
    let (after, expected) = (fits(&shape).unwrap(), fits(&fresh).unwrap());
    assert_eq!(after.bytes(), expected.bytes());
    assert_eq!(after.tables.len(), expected.tables.len());
    assert!(after.bytes() > before.bytes(), "the program's tables count");
}

// keep: (d) at log T 26 the native program with the additive column declares its 42-byte banks plus 2 bytes per packed digit per cycle, and the whole plan with the WHIR commit, spartan.outer, trace expansion, the estimated router.cycles region and these tables stays within the 31 GiB arena
#[test]
fn native_program_fits_the_t26_arena() {
    let log_t = 26;
    let image = Fixture::new(4, 2300, true).image;
    let commit = CheckedCommitShape::trace(
        BitsGeometry { log_rows: log_t },
        ParameterSet::trace(1).unwrap(),
        TraceOpening::Public,
    )
    .unwrap();
    // The mask-63 block's estimated record domain of a quarter of the cycles.
    let mut shape = Shape::new(log_t as u32, 1, vec![log_t as u32 - 2]);
    shape.commit(&commit).unwrap();
    shape.outer(1 << (log_t - 12)).unwrap();
    shape
        .expand(ExpandCapacity::for_trace(log_t as u32, true, 1 << 16))
        .unwrap();
    let without = fits(&shape).unwrap();
    let layout = Layout {
        log_t,
        members: SHAPES,
        outputs: SHAPES + FACTORS + 1,
    };
    let live = ROUTER_CYCLES..=ROUTER_CYCLES;
    let program =
        RouterCyclesProgram::new(&mut shape, schedule(layout), image.clone(), live).unwrap();
    let cycles = 1_u64 << log_t;
    let fields = FIELDS + program.plan().public_fields() + image.values().len();
    let digits = (cycles * u64::from(image.layout().digits)).div_ceil(4);
    let declared = bank_bytes(log_t) + fields as u64 * 16 + 8 * digits + 8 * cycles.div_ceil(64);
    // The banks take 42 bytes per cycle and the packed digits 2 per digit:
    // 72 bytes per cycle with the synthetic shapes' 15 digits, more than the
    // 63 that the estimated router.cycles region holds.
    assert_eq!(bank_bytes(log_t), 42 * cycles);
    let bound = (42 + 2 * MAX_DIGITS as u64 + 1) * cycles;
    assert!(declared <= bound, "{declared} > {bound}");
    // The plan still reserves that estimated region beside the tables, and
    // the whole arena stays within the device.
    let plan = fits(&shape).unwrap();
    assert!(plan.bytes() >= without.bytes());
    assert!(plan.bytes() <= without.bytes() + declared);
    assert!(
        plan.bytes() < DEVICE_BYTES,
        "peak {} >= {DEVICE_BYTES}",
        plan.bytes()
    );
}

#[cfg(feature = "cuda")]
mod device {
    use super::*;
    use crate::device::{Device, ExpandedTrace};
    use binary_jolt_transcript::schedule::EndState;

    /// The fixture's trace words and bytecode index in tables that
    /// [`Self::declare`] adds to the shape before the device opens and
    /// [`Self::upload`] fills read-only.
    struct Trace {
        words: Vec<(TableId<u64>, Vec<u64>)>,
        index: (TableId<u32>, Vec<u32>),
    }

    impl Trace {
        fn declare(shape: &mut Shape, fixture: &Fixture) -> Self {
            let source = fixture.trace.source().as_ref();
            let cycles = source.cycles();
            let words = (0..source.trace_words())
                .map(|w| {
                    let values = (0..cycles).map(|c| source.trace_word(w, c)).collect();
                    (shape.table::<u64>(cycles, 0..=0).unwrap(), values)
                })
                .collect();
            let index = (0..cycles)
                .map(|c| source.bytecode_index(c) as u32)
                .collect();
            Self {
                words,
                index: (shape.table::<u32>(cycles, 0..=0).unwrap(), index),
            }
        }

        fn upload(&self, ctx: &ProofContext) -> ExpandedTrace {
            let words = (self.words.iter())
                .map(|(id, w)| DeviceTable::from_host(ctx, *id, w).unwrap())
                .map(DeviceTable::into_read_only)
                .collect();
            let (id, index) = &self.index;
            let index = DeviceTable::from_host(ctx, *id, index).unwrap();
            ExpandedTrace::from_tables(words, index.into_read_only())
        }
    }

    /// The fixture's digit words and additive flag words.
    fn inputs(fixture: &Fixture) -> (Vec<u64>, Vec<u64>) {
        let source = fixture.trace.source().as_ref();
        let digits = if fixture.image.layout().digits == 0 {
            Vec::new()
        } else {
            digit_words(source, &fixture.image)
        };
        let flags = fixture.flags.as_ref().map_or_else(Vec::new, |flags| {
            let mut words = vec![0_u64; source.cycles().div_ceil(64)];
            for (c, &flag) in flags.iter().enumerate() {
                words[c / 64] |= u64::from(flag) << (c % 64);
            }
            words
        });
        (digits, flags)
    }

    // keep: (e) on the device the prepared unit's run from the same freshly initialized transcript equals the CPU reference's run (records and end state) at log T 1 to 10, per round and as one graph, and a run under other claims is refused
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn device_receipt_matches_the_cpu() {
        for additive in [false, true] {
            check_resident_image_transfers(&resident_fixture(additive, false));
        }
        for (log_t, additive) in [(1, true), (4, false), (7, true), (10, true)] {
            let fixture = Fixture::new(log_t, 2000 + log_t as u64, additive);
            let schedule = schedule(fixture.layout());
            let start = EndState::capture(&tape()).unwrap();
            let mut reference = Reference::new(&fixture);
            let host = run_host(
                &schedule,
                &mut tape(),
                &mut fixture.values(),
                &mut reference,
            )
            .unwrap();

            let mut shape = Shape::new(log_t as u32, 1, Vec::new());
            let trace = Trace::declare(&mut shape, &fixture);
            let image = fixture.image.clone();
            let program = RouterCyclesProgram::new(&mut shape, schedule, image, 0..=0).unwrap();
            let device = Device::new(0, &shape).unwrap();
            let ctx = device.begin().unwrap();
            let expanded = trace.upload(&ctx);
            let (digits, flags) = inputs(&fixture);
            let claims = fixture.claims();
            let inputs = RouterCyclesInputs {
                trace: &expanded,
                r_cycle: &fixture.r_cycle,
                claims: &claims,
                digits: &digits,
                flags: &flags,
            };
            let unit = program.prepare(&ctx, inputs).unwrap();
            for mode in [TailMode::PerRound, TailMode::Graph] {
                let run = unit.run(&start, &fixture.values(), mode).unwrap();
                assert_eq!(run, host, "log T {log_t}, {mode:?}");
            }
            let spans = program.graph_nodes().spans;
            assert_eq!(unit.launches(TailMode::Graph).unwrap(), spans);
            assert_eq!(unit.launches(TailMode::PerRound).unwrap(), spans);
            let mut fields = vec![None; fixture.layout().slots() as usize];
            for (slot, claim) in claims.iter().enumerate() {
                fields[slot] = Some(*claim + ONE);
            }
            let other = Values::new(fields, Vec::new());
            assert!(unit.run(&start, &other, TailMode::Graph).is_err());
            let short = RouterCyclesInputs {
                claims: &claims[1..],
                ..inputs
            };
            assert!(program.prepare(&ctx, short).is_err());
        }
    }

    // keep: (e) on the device a singular round whose uploaded claims miss `l0 q(0)` fails the public run with RoundSum at that round's op, per round and as one graph, where the honest claims run
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn device_run_refuses_an_inconsistent_singular_claim() {
        let log_t = 5;
        let fixture = Fixture::new(log_t, 1517, true);
        assert_eq!(fixture.r_cycle[0], ZERO);
        let schedule = schedule(fixture.layout());
        let start = EndState::capture(&tape()).unwrap();
        let mut shape = Shape::new(log_t as u32, 1, Vec::new());
        let trace = Trace::declare(&mut shape, &fixture);
        let image = fixture.image.clone();
        let program = RouterCyclesProgram::new(&mut shape, schedule, image, 0..=0).unwrap();
        let round = program.plan().steps()[0].0;
        let device = Device::new(0, &shape).unwrap();
        let ctx = device.begin().unwrap();
        let expanded = trace.upload(&ctx);
        let (digits, flags) = inputs(&fixture);
        let honest = fixture.claims();
        let tampered: Vec<F128> = (honest.iter().enumerate())
            .map(|(shape, &claim)| claim + field(1900 + shape as u64))
            .collect();
        for (claims, refused) in [(&honest, false), (&tampered, true)] {
            let inputs = RouterCyclesInputs {
                trace: &expanded,
                r_cycle: &fixture.r_cycle,
                claims,
                digits: &digits,
                flags: &flags,
            };
            let unit = program.prepare(&ctx, inputs).unwrap();
            let mut fields = vec![None; fixture.layout().slots() as usize];
            for (slot, &claim) in claims.iter().enumerate() {
                fields[slot] = Some(claim);
            }
            let values = Values::new(fields, Vec::new());
            for mode in [TailMode::PerRound, TailMode::Graph] {
                let run = unit.run(&start, &values, mode);
                if refused {
                    assert!(
                        matches!(
                            run,
                            Err(ScheduleError::Op { op_index, kind: Failure::RoundSum })
                                if op_index == round
                        ),
                        "{mode:?}: {run:?}"
                    );
                } else {
                    assert!(run.is_ok(), "{mode:?}: {run:?}");
                }
            }
        }
    }
}

// keep: (b) a nested reader used to hide an overlapping writer from the adjacent-span check
#[test]
fn nested_ranges_match_pairwise_admission() {
    let region = |lo, hi, read_only| Region {
        address: lo * size_of::<F128>(),
        fields: hi - lo,
        read_only,
    };
    let choices = [
        region(0, 16, true),
        region(2, 4, true),
        region(8, 10, false),
        region(0, 16, false),
        region(4, 8, false),
        region(3, 3, false),
        region(0, 4, true),
    ];
    for a in choices {
        for b in choices {
            for c in choices {
                let ok = [(a, b), (b, c), (a, c)].iter().all(|(x, y)| {
                    x.fields == 0
                        || y.fields == 0
                        || (x.read_only && y.read_only)
                        || x.address + x.fields * size_of::<F128>() <= y.address
                        || y.address + y.fields * size_of::<F128>() <= x.address
                });
                assert_eq!(super::disjoint([a, b, c].into_iter()), ok);
            }
        }
    }
    for bad in [
        Region {
            address: usize::MAX,
            ..choices[0]
        },
        Region {
            fields: usize::MAX,
            ..choices[0]
        },
    ] {
        assert!(!super::disjoint([bad].into_iter()));
    }
}
