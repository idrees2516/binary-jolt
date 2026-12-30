use std::{error::Error, iter::once};

use binary_jolt_cuda::schedule::{SchedulePlan, TailMode};
use binary_jolt_cuda::Shape;
use binary_jolt_kernels::round::{DenseProducts, ProductTerm};
use binary_jolt_transcript::schedule::{
    replay, run_host, Channel, Failure, FieldSource, Mismatch, Op, OpSink, ProducerInputs,
    ReducedClaim, RoundMessage, Run, Schedule, ValueRange, Values,
};
use binary_jolt_transcript::{prepare_public_grind, LaneKeccak, LANE_RATE_BYTES};
use jolt_field::F128;
use jolt_poly::UnivariatePoly;
use jolt_sumcheck::{prove_single, round_pow_bits, ProveRounds, SingleFormat, SingleInstance};
use jolt_transcript::{protocol_tag, FieldTranscript, ProverState, Transcript, TAG_BYTES};
use rand_chacha::rand_core::{RngCore, SeedableRng};
use rand_chacha::ChaCha20Rng;

use super::support::{
    batch_values, dense_schedule, draw, schedule as build, snapshot, DenseFixture, Messages, INPUT,
};
use super::{proof, random_values, ONE};

type Tape = ProverState<LaneKeccak>;
const TAG: [u8; TAG_BYTES] = protocol_tag(b"gpu schedule conformance");
const fn range(start: u32, len: u32) -> ValueRange {
    ValueRange { start, len }
}

fn tape() -> Tape {
    Tape::new_with_seed(&TAG.into(), &71u64, [0; 32])
}

fn host_run(schedule: &Schedule, values: &Values, sink: &mut dyn OpSink) -> Run {
    run_host(schedule, &mut tape(), &mut values.clone(), sink).unwrap()
}

fn replay_run(
    schedule: &Schedule,
    values: &Values,
    run: &Run,
    expected: &Run,
    evaluate: impl Fn(u32, &[F128]) -> Result<F128, Failure>,
) -> Result<Option<ReducedClaim>, Mismatch> {
    let proof_fields: Vec<_> = expected
        .records
        .rounds
        .iter()
        .flat_map(|message| message.compressed.iter().copied())
        .collect();
    replay(
        schedule,
        &mut tape(),
        &mut values.clone(),
        run,
        &proof_fields,
        |slot, inputs| evaluate(slot, inputs.recorded.squeezed),
    )
}

fn no_computed(_: u32, _: &[F128]) -> Result<F128, Failure> {
    Err(Failure::UnsetValue)
}

fn slots(channel: Channel, values: ValueRange) -> Op {
    Op::Absorb {
        channel,
        values,
        source: FieldSource::Slots,
    }
}

// keep: (d) schedules preserve native transcript bytes and both cursors across receipts
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn sponge_random_schedules_match_host() {
    let mut rng = ChaCha20Rng::seed_from_u64(0x99_62);
    for seed in 0..12 {
        let prefix = random_values(&mut rng, seed);
        let start_tape = || {
            let mut initial = tape();
            initial.append_values(&prefix);
            if seed % 2 == 1 {
                let _: F128 = initial.challenge().unwrap();
            }
            initial
        };
        let random_ops = (0..64).map(|_| {
            let count = rng.next_u32() % 17;
            let kind = rng.next_u32() % 7;
            match kind {
                0 => Op::Label(&TAG),
                1 | 2 => slots(
                    [Channel::Private, Channel::Public][(kind - 1) as usize],
                    range(0, count.min(8)),
                ),
                3 => Op::AbsorbDigest { digest: 0 },
                4 => draw(8, count),
                5 => Op::SqueezeIndices {
                    count,
                    bits: rng.next_u32() % 33,
                    into: 8,
                },
                _ => Op::Grind {
                    bits: rng.next_u32() % 6,
                    nonce: 0,
                },
            }
        });
        let suffix = [draw(8, 1), slots(Channel::Public, range(0, 8))];
        let schedule = build((32, 1, 1), None, random_ops.chain(suffix)).unwrap();
        let successor = build((1, 0, 0), None, [draw(0, 1)]).unwrap();
        let mut digest = [0; 32];
        rng.fill_bytes(&mut digest);
        let fields = random_values(&mut rng, 8)
            .into_iter()
            .map(Some)
            .chain([None; 24]);
        let values = Values::new(fields, vec![digest]);
        let mut shape = Shape::new(0, 1, Vec::new());
        let plans = [schedule, successor].map(|schedule| {
            let plan = SchedulePlan::new(&mut shape, schedule.clone()).unwrap();
            (plan, schedule)
        });
        let ctx = proof(&shape);
        let mut host = start_tape();
        let mut initial = start_tape();
        let mut start = snapshot(&mut initial);
        for ((plan, schedule), values) in
            plans.into_iter().zip([values, Values::new([None], vec![])])
        {
            let expected = run_host(
                &schedule,
                &mut host,
                &mut values.clone(),
                &mut Messages::default(),
            )
            .unwrap();
            let actual = plan
                .prepare(&ctx)
                .unwrap()
                .run(&start, &values, &(), TailMode::Persistent)
                .unwrap();
            assert_eq!(actual, expected);
            if values.digest_count() != 0 {
                assert_eq!(actual.end_state.absorb_pos, LANE_RATE_BYTES);
            }
            let _ = replay(
                &schedule,
                &mut initial,
                &mut values.clone(),
                &actual,
                &[],
                |_, _| Err(Failure::UnsetValue),
            )
            .unwrap();
            start = actual.end_state;
        }
    }
}

// keep: (d) schedule grinding returns the earliest passing chunk's least nonce across 12-bit and 24-bit difficulties
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn grind_matches_host() {
    const BITS: u32 = 12;
    const CHUNK: u64 = 1 << BITS;
    let initial = Tape::new_with_seed(&TAG.into(), &6u64, [0; 32]);
    let oracle = prepare_public_grind(&initial).unwrap();
    let first = oracle.search(BITS).unwrap().unwrap();
    assert!((CHUNK..2 * CHUNK).contains(&first));
    assert!(oracle.search_from(BITS, first + 1).unwrap().0.unwrap() < 2 * CHUNK);
    assert!(oracle.search_from(BITS, 2 * CHUNK).unwrap().0.is_some());
    assert_device_grind(initial, BITS, first, TailMode::PerRound, 2);

    let initial = tape();
    let oracle = prepare_public_grind(&initial).unwrap();
    let first = oracle.search(24).unwrap().unwrap();
    assert_ne!(oracle.search(20).unwrap(), Some(first));
    assert_device_grind(initial, 24, first, TailMode::Auto, 1);
}

fn assert_device_grind(mut initial: Tape, bits: u32, first: u64, mode: TailMode, launches: usize) {
    let schedule = build((1, 0, 1), None, [Op::Grind { bits, nonce: 0 }, draw(0, 1)]).unwrap();
    let mut shape = Shape::new(0, 1, Vec::new());
    let plan = SchedulePlan::new(&mut shape, schedule.clone()).unwrap();
    let ctx = proof(&shape);
    let mut values = Values::new([None], vec![]);
    let prepared = plan.prepare(&ctx).unwrap();
    assert_eq!(prepared.launches(&(), mode).unwrap(), launches);
    let actual = prepared
        .run(&snapshot(&mut initial), &values, &(), mode)
        .unwrap();
    assert_eq!(actual.records.nonces, [Some(first)]);
    let _ = replay(
        &schedule,
        &mut initial,
        &mut values,
        &actual,
        &[],
        |_, _| Err(Failure::UnsetValue),
    )
    .unwrap();
}

fn product(left: Vec<F128>, right: Vec<F128>, rounds: usize) -> DenseProducts<3> {
    DenseProducts::new(
        vec![left, right],
        vec![ProductTerm {
            coefficient: ONE,
            factors: vec![0, 1],
        }],
        rounds,
    )
    .unwrap()
}

struct CpuDense<F> {
    product: DenseProducts<3>,
    rounds: usize,
    omitted: Vec<F128>,
    computed: F,
}

impl<F> CpuDense<F> {
    fn message(&mut self, bind: Option<F128>) -> Result<Vec<F128>, Box<dyn Error>> {
        if let Some(bind) = bind {
            self.product.bind(bind)?;
        }
        Ok(self.product.message())
    }
}

impl<F> ProveRounds<F128, Box<dyn Error>> for CpuDense<F> {
    fn num_rounds(&self) -> usize {
        self.rounds
    }

    fn prove_round(
        &mut self,
        bind: Option<F128>,
        _: usize,
        _: F128,
    ) -> Result<UnivariatePoly<F128>, Box<dyn Error>> {
        let coefficients = self.message(bind)?;
        self.omitted.push(coefficients[1]);
        Ok(UnivariatePoly::new(coefficients))
    }

    fn finish_rounds(&mut self, bind: F128) -> Result<(), Box<dyn Error>> {
        self.product.bind(bind).map_err(Into::into)
    }
}

impl<F: Fn(u32, &[F128]) -> Result<F128, Failure>> OpSink for CpuDense<F> {
    fn round_message(
        &mut self,
        _: u32,
        inputs: ProducerInputs<'_>,
    ) -> Result<RoundMessage, Failure> {
        let terms = self
            .message(inputs.recorded.squeezed.last().copied())
            .map_err(|_| Failure::Sink)?;
        Ok(RoundMessage {
            compressed: vec![terms[0], terms[2]],
            omitted: terms[1],
        })
    }

    fn computed_field(&mut self, slot: u32, inputs: ProducerInputs<'_>) -> Result<F128, Failure> {
        (self.computed)(slot, inputs.recorded.squeezed)
    }
}

// keep: (c) the dense CUDA tail and fused rounds match CPU sumcheck proofs and replay
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn dense_tail_matches_cpu_sumcheck() {
    let mut rng = ChaCha20Rng::seed_from_u64(0x66_12);
    let bits = round_pow_bits::<F128, Tape>(2).unwrap();
    for (rounds, grind) in (10..=20)
        .map(|rounds| (rounds, true))
        .chain(once((10, false)))
    {
        let entries = 1 << rounds;
        let left = random_values(&mut rng, entries);
        let right = random_values(&mut rng, entries);
        let product = product(left.clone(), right.clone(), rounds);
        let input_claim = product.sum();
        let prefix = slots(Channel::Private, INPUT);
        let schedule = dense_schedule(rounds as u32, Some(prefix), grind.then_some(bits)).unwrap();
        let initial = batch_values(input_claim, rounds as u32);
        let mut cpu = CpuDense {
            rounds,
            product,
            omitted: Vec::new(),
            computed: no_computed,
        };
        let (expected, reduced) = if grind {
            let (proved, reduced) = prove_single(
                &mut cpu,
                &SingleInstance {
                    input_claim,
                    rounds,
                    degree: 2,
                    format: SingleFormat::Compressed,
                },
                &mut tape(),
            )
            .unwrap();
            let messages: Vec<_> = proved
                .rounds
                .into_iter()
                .zip(cpu.omitted)
                .map(|(compressed, omitted)| RoundMessage {
                    compressed,
                    omitted,
                })
                .collect();
            let expected = host_run(&schedule, &initial, &mut Messages(messages.into_iter()));
            assert!(expected
                .records
                .nonces
                .iter()
                .copied()
                .flatten()
                .eq(proved.pow_nonces));
            (expected, Some(reduced))
        } else {
            (host_run(&schedule, &initial, &mut cpu), None)
        };

        let fixture = DenseFixture::new(schedule.clone(), rounds as u32, &left, &right).unwrap();
        let prepared = fixture.plan.prepare(&fixture.ctx).unwrap();
        let start = snapshot(&mut tape());

        let routes: &[_] = match (grind, rounds) {
            (false, _) => &[TailMode::Persistent, TailMode::PerRound],
            (true, 10) => &[TailMode::Graph],
            (true, _) => &[TailMode::Auto],
        };
        let producer = fixture.producer();
        for &mode in routes {
            let large_rounds = rounds.saturating_sub(16);
            let launches = if matches!(mode, TailMode::PerRound) {
                1 + 2 * rounds
            } else {
                // The initial absorb and each large round precede the one tail launch.
                1 + usize::from(large_rounds != 0) + 4 * large_rounds
            };
            assert_eq!(prepared.launches(&producer, mode).unwrap(), launches);
            let actual = prepared.run(&start, &initial, &producer, mode).unwrap();
            assert_eq!(actual, expected, "entries={entries}");
            let replayed = replay_run(&schedule, &initial, &actual, &expected, no_computed)
                .unwrap()
                .unwrap();
            if let Some(reduced) = &reduced {
                assert_eq!(replayed.point, reduced.challenges);
                assert_eq!(replayed.value, reduced.output_claim);
            }
        }
    }
}
