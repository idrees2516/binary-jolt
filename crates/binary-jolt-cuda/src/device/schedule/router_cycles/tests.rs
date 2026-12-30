#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use std::sync::Arc;

use binary_jolt_kernels::router::cycle::{RouterCycleMember, RouterRoundPlan, RoutersCycleCore};
use binary_jolt_kernels::router::lift::{lift_plan, source_lift_deferred};
use binary_jolt_kernels::router::shape::{synthetic_router_shapes, RouterShape};
use binary_jolt_kernels::source::{CycleSource, OptionalGroup, PrepareRequest, ValidatedTrace};
use binary_jolt_kernels::synth::{SynthProfile, SyntheticTrace};
use binary_jolt_transcript::schedule::{
    run_host, BatchClaim, Channel, EndState, OpSink, ProducerInputs, RoundEncoding, RoundMessage,
    ValueRange, Values,
};
use binary_jolt_transcript::LaneKeccak;
use jolt_sumcheck::{GroupMemberInput, GroupedRounds, ProveRounds};
use jolt_transcript::{protocol_tag, ProverState, TAG_BYTES};

use super::*;
use crate::device::{Device, ExpandedTrace};

const TAG: [u8; TAG_BYTES] = protocol_tag(b"folded router cycles");
const ZERO: F128 = F128::from_raw(0);
const ONE: F128 = F128::from_raw(1);
/// The factor positions of each role, as `WeightedRoles::columns` orders them.
const ROLE_FACTORS: [&[usize]; SHAPES] = [&[0], &[1, 2, 3], &[1, 2, 4], &[1, 5], &[6, 7]];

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

fn evaluate(column: &[F128], point: &[F128]) -> F128 {
    let weights = equality(point);
    column.iter().zip(&weights).map(|(&v, &w)| v * w).sum()
}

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

fn schedule(layout: Layout) -> Schedule {
    let mut builder = Schedule::builder(layout.slots(), 0, 0);
    let members = layout.members as u32;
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
                form: RoundForm::Plain { degree: DEGREE },
                encoding: RoundEncoding::Private,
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
    let split = SHAPES.min(layout.outputs) as u32;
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
    builder.build(Some(batch_claim(layout))).unwrap()
}

struct Fixture {
    log_t: usize,
    trace: ValidatedTrace<SyntheticTrace>,
    shapes: Vec<RouterShape>,
    x: Vec<F128>,
    r_cycle: Vec<F128>,
    unit: RouterRoundPlan,
    image: RouterCyclesImage,
    dense: Vec<Vec<F128>>,
    flags: Option<Vec<bool>>,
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
        let trace = ValidatedTrace::new(source.clone()).unwrap();
        let x = point(17, seed);
        let mut r_cycle = point(log_t, seed + 1);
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
        let image = RouterCyclesImage::compile(source.as_ref(), &lift, &unit, additive).unwrap();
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
        Self {
            log_t,
            trace,
            shapes,
            x,
            r_cycle,
            unit,
            image,
            dense,
            flags,
        }
    }

    fn layout(&self) -> Layout {
        Layout {
            log_t: self.log_t,
            members: SHAPES,
            outputs: SHAPES + FACTORS + usize::from(self.flags.is_some()),
        }
    }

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

    fn values(&self) -> Values {
        let layout = self.layout();
        let mut fields = vec![None; layout.slots() as usize];
        for (slot, claim) in self.claims().into_iter().enumerate() {
            fields[slot] = Some(claim);
        }
        Values::new(fields, Vec::new())
    }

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

struct Reference<'a> {
    fixture: &'a Fixture,
    core: RoutersCycleCore,
    members: Vec<RouterCycleMember>,
    claim: F128,
    message: Vec<F128>,
    outputs: Vec<F128>,
}

impl<'a> Reference<'a> {
    fn new(fixture: &'a Fixture) -> Self {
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
        self.message.clone_from(&total);
        [total[0], total[2], total[3], total[4], total[5], total[1]]
    }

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
        outputs
    }
}

impl OpSink for Reference<'_> {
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

// keep: (c) on the device the prepared unit's run from the same freshly initialized transcript equals the CPU reference's run (records and end state) at log T 1 to 10, per round and as one graph, and a run under other claims is refused
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn device_receipt_matches_the_cpu() {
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
