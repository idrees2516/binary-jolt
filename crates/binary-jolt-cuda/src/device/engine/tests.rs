//! Device parity and contract-guard test for the Phase P2 batch engine core against the CPU prover.

use std::ops::Range;
use std::sync::Arc;

use binary_jolt_arith::BitLinearMap;
use binary_jolt_kernels::ram_output::RamOutputCore;
use binary_jolt_transcript::schedule::{
    run_host, BatchClaim, Channel, EndState, Failure, FieldSource, Op, OpSink, ProducerInputs,
    RoundEncoding, RoundForm, RoundMessage, Run, Schedule, ValueRange, Values,
};
use binary_jolt_transcript::LaneKeccak;
use jolt_field::{One, Zero, F128};
use jolt_poly::UnivariatePoly;
use jolt_sumcheck::ProveRounds;
use jolt_transcript::{protocol_tag, ProverState, TAG_BYTES};

use super::{
    compute_tail_start, suffix_fields, suffix_windows, BatchDecl, BatchSession, CoreStorage,
    EngineError, EqMode, EqSource, EvalDecl, Expr, FusedGruenSpec, FusedRoundSpec, LoweredSchedule,
    MemberDecl, PhaseDecl, PhaseKind, SummandKind, TailGruenSpec, TailMemberSpec, TailTerminalSpec,
};
use crate::device::{Device, DeviceTable, ProofContext, Shape, TableId};

const TAG: [u8; TAG_BYTES] = protocol_tag(b"p2 engine core parity");
const N_VARS: usize = 14;
const DEGREE: usize = 3;
const WIRE_WIDTH: usize = 8;

fn tape() -> ProverState<LaneKeccak> {
    ProverState::new_with_seed(&TAG.into(), &7u64, [0; 32])
}

fn field(seed: u64) -> F128 {
    let mix = |x: u64| x.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29) ^ x;
    F128::from_raw((u128::from(mix(seed)) << 64) | u128::from(mix(!seed)))
}

fn slot(start: usize, len: usize) -> ValueRange {
    ValueRange {
        start: start as u32,
        len: len as u32,
    }
}

fn eq_eval(point: &[F128], index: usize) -> F128 {
    point
        .iter()
        .enumerate()
        .map(|(k, &r)| {
            if (index >> k) & 1 == 1 {
                r
            } else {
                F128::one() + r
            }
        })
        .product()
}

fn compress_cubic(coeffs: &[F128]) -> RoundMessage {
    RoundMessage {
        compressed: vec![
            coeffs.first().copied().unwrap_or(F128::zero()),
            coeffs.get(2).copied().unwrap_or(F128::zero()),
            coeffs.get(3).copied().unwrap_or(F128::zero()),
        ],
        omitted: coeffs.get(1).copied().unwrap_or(F128::zero()),
    }
}

struct BankPairIds {
    a: [TableId<F128>; 2],
    b: [TableId<F128>; 2],
    half: usize,
}

type BankTables = ([DeviceTable<F128>; 2], [DeviceTable<F128>; 2]);

impl BankPairIds {
    fn declare(shape: &mut Shape, len: usize) -> Result<Self, EngineError> {
        let half = (len / 2).max(2);
        Ok(Self {
            a: [shape.table(len, 0..=0)?, shape.table(len, 0..=0)?],
            b: [shape.table(half, 0..=0)?, shape.table(half, 0..=0)?],
            half,
        })
    }

    fn init(
        self,
        ctx: &ProofContext,
        col0: &[F128],
        col1: &[F128],
    ) -> Result<BankTables, EngineError> {
        let zeros = vec![F128::zero(); self.half];
        Ok((
            [
                DeviceTable::from_host(ctx, self.a[0], col0)?,
                DeviceTable::from_host(ctx, self.a[1], col1)?,
            ],
            [
                DeviceTable::from_host(ctx, self.b[0], &zeros)?,
                DeviceTable::from_host(ctx, self.b[1], &zeros)?,
            ],
        ))
    }
}

fn pair_quad_decl(rounds: usize) -> BatchDecl {
    BatchDecl {
        name: "core.pair_quad",
        members: vec![MemberDecl {
            name: "pair_quad",
            offset: 0,
            phases: vec![PhaseDecl {
                name: "gruen_cycles",
                rounds,
                degree: DEGREE as u8,
                kind: PhaseKind::Gruen {
                    summand: SummandKind::PairQuad,
                },
                expr: Some(Expr::mul(
                    Expr::eq_point(0, "tau"),
                    Expr::mul(Expr::table(0, "mask"), Expr::table(1, "val")),
                )),
            }],
            eval: EvalDecl {
                name: "final_val",
                count: 1,
            },
            initial_claim_known: true,
        }],
    }
}

#[expect(clippy::unwrap_used, reason = "fixture schedule construction")]
fn build_single_schedule(rounds: usize, wire_degree: usize, redraw_coeff_slot: bool) -> Schedule {
    let mut builder = Schedule::builder((2 + rounds + 1) as u32, 0, 0);
    builder.push(Op::Label(&TAG)).unwrap();
    builder.push(Op::Squeeze { into: slot(1, 1) }).unwrap();
    for round in 0..rounds {
        builder
            .push(Op::AbsorbRound {
                round: round as u32,
                form: RoundForm::Plain {
                    degree: wire_degree,
                },
                encoding: RoundEncoding::Private,
            })
            .unwrap();
        let dst = if redraw_coeff_slot && round == 0 {
            1
        } else {
            2 + round
        };
        builder.push(Op::Squeeze { into: slot(dst, 1) }).unwrap();
    }
    builder
        .push(Op::Absorb {
            channel: Channel::Public,
            values: slot(2 + rounds, 1),
            source: FieldSource::Computed,
        })
        .unwrap();
    builder
        .build(Some(BatchClaim {
            inputs: slot(0, 1),
            coefficients: slot(1, 1),
        }))
        .unwrap()
}

struct CpuRamOutputSink {
    core: RamOutputCore,
    claim: F128,
    last: Option<UnivariatePoly<F128>>,
    output: Option<F128>,
}

impl OpSink for CpuRamOutputSink {
    fn round_message(
        &mut self,
        round: u32,
        inputs: ProducerInputs<'_>,
    ) -> Result<RoundMessage, Failure> {
        let sq = inputs.recorded.squeezed;
        let bind = if round == 0 {
            None
        } else {
            let &r_prev = sq.last().ok_or(Failure::Sink)?;
            if let Some(last) = &self.last {
                self.claim = last.evaluate(r_prev);
            }
            Some(r_prev)
        };
        let poly = self
            .core
            .prove_round(bind, round as usize, self.claim)
            .map_err(|_| Failure::Sink)?;
        let scale = sq[0];
        let scaled: Vec<F128> = (0..=DEGREE)
            .map(|k| poly.coefficients().get(k).copied().unwrap_or(F128::zero()) * scale)
            .collect();
        self.last = Some(poly);
        Ok(compress_cubic(&scaled))
    }

    fn computed_field(&mut self, _: u32, inputs: ProducerInputs<'_>) -> Result<F128, Failure> {
        if self.output.is_none() {
            let &bind = inputs.recorded.squeezed.last().ok_or(Failure::Sink)?;
            self.core.finish_rounds(bind).map_err(|_| Failure::Sink)?;
            self.output = Some(self.core.final_value());
        }
        self.output.take().ok_or(Failure::Sink)
    }
}

struct PairQuadFixture {
    tau: Vec<F128>,
    mask_col: Vec<F128>,
    val_col: Vec<F128>,
    initial_claim: F128,
    final_words: Vec<u64>,
    mask_range: Range<usize>,
    io: Vec<u64>,
    lift: Arc<BitLinearMap<F128>>,
}

impl PairQuadFixture {
    fn new(rounds: usize, zero_tau_indices: &[usize]) -> Self {
        let len = 1usize << rounds;
        let start = (len / 120).max(1);
        let end = (len - len / 12).max(start + 1);
        let mask_range = start..end;
        let final_words: Vec<u64> = (0..len)
            .map(|i| field(0x1000 + i as u64).to_raw() as u64)
            .collect();
        let io = vec![0u64; mask_range.len()];
        let weights: [F128; 64] = std::array::from_fn(|b| field(0x9000 + b as u64));
        let lift = Arc::new(BitLinearMap::new(&weights));
        let mut tau: Vec<F128> = (0..rounds).map(|i| field(0x2000 + i as u64)).collect();
        for &idx in zero_tau_indices {
            tau[idx] = F128::zero();
        }
        let mask_col: Vec<F128> = (0..len)
            .map(|i| {
                if mask_range.contains(&i) {
                    F128::one()
                } else {
                    F128::zero()
                }
            })
            .collect();
        let val_col: Vec<F128> = final_words.iter().map(|&w| lift.evaluate(w)).collect();
        let initial_claim: F128 = mask_range
            .clone()
            .map(|i| eq_eval(&tau, i) * val_col[i])
            .sum();
        Self {
            tau,
            mask_col,
            val_col,
            initial_claim,
            final_words,
            mask_range,
            io,
            lift,
        }
    }

    #[expect(clippy::unwrap_used, reason = "fixture failure fails the test")]
    fn run_cpu(&self, schedule: &Schedule, values: &Values) -> Run {
        let core = RamOutputCore::new(
            Arc::new(self.final_words.clone()),
            self.mask_range.clone(),
            &self.io,
            Arc::clone(&self.lift),
            &self.tau,
        )
        .unwrap();
        let mut sink = CpuRamOutputSink {
            core,
            claim: self.initial_claim,
            last: None,
            output: None,
        };
        run_host(schedule, &mut tape(), &mut values.clone(), &mut sink).unwrap()
    }

    #[expect(clippy::unwrap_used, reason = "fixture failure fails the test")]
    fn run_gpu(
        &self,
        schedule: &Schedule,
        decl: &BatchDecl,
        values: &Values,
        omit_at_one_round: Option<usize>,
    ) -> Result<Run, EngineError> {
        let rounds = self.tau.len();
        let lowered = LoweredSchedule::lower(schedule, decl)?;
        let tail_start = compute_tail_start(decl, &lowered, &[0], &[rounds]);
        assert_eq!(tail_start, 2);
        let start = EndState::capture(&tape()).unwrap();

        let mut shape = Shape::new(rounds as u32, 1, Vec::new());
        let core = CoreStorage::declare(&mut shape, &lowered, 0..=0)?;
        let tau_id = shape.table::<F128>(rounds, 0..=0)?;
        let eq_id = shape.table::<F128>(suffix_fields(rounds), 0..=0)?;
        let bank_ids = BankPairIds::declare(&mut shape, self.mask_col.len())?;

        let device = Device::new(0, &shape)?;
        let ctx = device.begin()?;
        let tau_dev = DeviceTable::from_host(&ctx, tau_id, &self.tau)?;
        let eq_dev = ctx.reserve(eq_id, suffix_fields(rounds))?;
        let (bank_a, bank_b) = bank_ids.init(&ctx, &self.mask_col, &self.val_col)?;

        let mut session = BatchSession::start(&ctx, core, decl, &lowered, &start, values)?;
        session.run_prefix()?;
        session.build_eq(
            EqSource::Table {
                table: &tau_dev,
                offset: 0,
            },
            &eq_dev,
            rounds as u32,
            EqMode::SuffixWindows,
            None,
        )?;

        let windows = suffix_windows(rounds);
        let mut active_in_a = true;
        for (round, &window) in windows.iter().enumerate().take(tail_start) {
            let (src, dst) = if active_in_a {
                (&bank_a, &bank_b)
            } else {
                (&bank_b, &bank_a)
            };
            let do_bind = round > 0;
            let from_refs = [&src[0], &src[1]];
            let dst_refs = [&dst[0], &dst[1]];
            session.run_fused_round(&FusedRoundSpec {
                member_idx: 0,
                batch_round: round,
                summand: SummandKind::PairQuad,
                from: &from_refs,
                to: do_bind.then_some(&dst_refs[..]),
                pairs: 1u64 << (rounds - round - 1),
                bind_prev: do_bind,
                gruen: Some(FusedGruenSpec {
                    tau: &tau_dev,
                    eq: &eq_dev,
                    window,
                    at_one: self.tau[round] == F128::zero() && omit_at_one_round != Some(round),
                    zero_high: false,
                }),
                reset_wire: true,
                finish_round: true,
                blocks: None,
            })?;
            session.run_round_grinds(round)?;
            if do_bind {
                active_in_a = !active_in_a;
            }
        }

        let (a_refs, b_refs) = ([&bank_a[0], &bank_a[1]], [&bank_b[0], &bank_b[1]]);
        session.run_tail(
            tail_start,
            &[TailMemberSpec {
                member_idx: 0,
                summand: SummandKind::PairQuad,
                bank_a: &a_refs,
                bank_b: &b_refs,
                active_in_a,
                pairs: 1u32 << (rounds - tail_start - 1),
                needs_entry_bind: tail_start > 0,
                gruen: Some(TailGruenSpec {
                    tau: &tau_dev,
                    eq: &eq_dev,
                    windows: &windows[tail_start..],
                    active_log_t: rounds as u32,
                }),
                terminal: Some(TailTerminalSpec {
                    first_output: 0,
                    first_col: 1,
                    lanes: 1,
                    extra: None,
                }),
            }],
            true,
        )?;
        session.finish()
    }
}

fn single_values(schedule: &Schedule, init: F128) -> Values {
    let mut fields = vec![None; schedule.slot_counts().0 as usize];
    fields[0] = Some(init);
    Values::new(fields, Vec::new())
}

// keep: (c) engine core parity against CPU RamOutputCore (14 rounds, zero tau in fused/tail, redrawn slot 1, width 8, and RoundSum fault)
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
#[expect(clippy::unwrap_used, reason = "fixture failure fails the test")]
fn core_pair_quad_batch_matches_cpu_prover() {
    let fixture = PairQuadFixture::new(N_VARS, &[0, 1, 5]);
    let schedule = build_single_schedule(N_VARS, WIRE_WIDTH, true);
    let values = single_values(&schedule, fixture.initial_claim);
    let decl = pair_quad_decl(N_VARS);
    let lowered = LoweredSchedule::lower(&schedule, &decl).unwrap();
    assert_eq!(lowered.rounds()[0].native_degree, DEGREE as u8);
    assert_eq!(lowered.rounds()[0].scheduled_width, WIRE_WIDTH as u32);

    let cpu_run = fixture.run_cpu(&schedule, &values);
    let gpu_run = fixture.run_gpu(&schedule, &decl, &values, None).unwrap();
    assert_eq!(gpu_run, cpu_run);
    for round in &gpu_run.records.rounds {
        assert_eq!(round.compressed.len(), WIRE_WIDTH);
        assert!(round.compressed[DEGREE..].iter().all(Zero::is_zero));
    }

    let err = fixture
        .run_gpu(&schedule, &decl, &values, Some(1))
        .unwrap_err();
    assert!(matches!(
        err,
        EngineError::ScheduleOp {
            kind: Failure::RoundSum,
            ..
        }
    ));
}
