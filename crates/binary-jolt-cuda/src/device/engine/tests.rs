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
    compute_tail_start, split_point_layout, suffix_fields, suffix_windows, BatchDecl, BatchSession,
    CoreStorage, EngineError, EqMode, EqProtection, EqSource, EvalDecl, Expr, ExternalSinkMode,
    ExternalSinkSpec, FusedGruenSpec, FusedRoundSpec, LoweredSchedule, MemberDecl, PhaseDecl,
    PhaseKind, SummandKind, TableAccess, TailGruenSpec, TailMemberSpec, TailTerminalSpec,
    MAX_BLOCKS,
};
use crate::device::{Device, DeviceTable, ProofContext, Shape, TableId, SUCCESS};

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

fn plain_quad_member(
    name: &'static str,
    rounds: usize,
    eval_name: &'static str,
    count: usize,
) -> MemberDecl {
    MemberDecl {
        name,
        offset: 0,
        phases: vec![PhaseDecl {
            name: "quad",
            rounds,
            degree: 2,
            kind: PhaseKind::Plain {
                summand: Some(SummandKind::PlainQuad),
            },
            expr: Some(Expr::mul(Expr::table(0, "x"), Expr::table(1, "y"))),
        }],
        eval: EvalDecl {
            name: eval_name,
            count,
        },
        initial_claim_known: false,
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

#[expect(clippy::unwrap_used, reason = "guard assertion failure fails the test")]
fn assert_launch_and_lowerer_guards() {
    const ROUNDS: usize = 4;
    let schedule = build_single_schedule(ROUNDS, DEGREE, true);
    let values = single_values(&schedule, field(0x11));
    let decl = pair_quad_decl(ROUNDS);

    // Lowerer rejections: duplicate coefficient draw before round 0 and under-sized wire width.
    let mut dup = Schedule::builder(5, 0, 0);
    for op in [
        Op::Squeeze { into: slot(1, 1) },
        Op::Squeeze { into: slot(1, 1) },
        Op::AbsorbRound {
            round: 0,
            form: RoundForm::Plain { degree: DEGREE },
            encoding: RoundEncoding::Private,
        },
        Op::Squeeze { into: slot(2, 1) },
        Op::Absorb {
            channel: Channel::Public,
            values: slot(3, 1),
            source: FieldSource::Computed,
        },
    ] {
        dup.push(op).unwrap();
    }
    let dup_sched = dup
        .build(Some(BatchClaim {
            inputs: slot(0, 1),
            coefficients: slot(1, 1),
        }))
        .unwrap();
    assert!(matches!(
        LoweredSchedule::lower(&dup_sched, &pair_quad_decl(1)),
        Err(EngineError::ScheduleOp {
            kind: Failure::ClaimShape,
            ..
        })
    ));
    assert!(matches!(
        LoweredSchedule::lower(&build_single_schedule(ROUNDS, DEGREE - 1, false), &decl),
        Err(EngineError::ScheduleOp {
            kind: Failure::RoundWidth,
            ..
        })
    ));

    // Checked launch guards: aliasing, read-only output, invalid draw, zero-bit protection, block cap.
    let lowered = LoweredSchedule::lower(&schedule, &decl).unwrap();
    let start = EndState::capture(&tape()).unwrap();
    let (_, _, split_len) = split_point_layout(ROUNDS, false);
    let tbl_len = split_len.max(1 << ROUNDS);
    let mut shape = Shape::new(ROUNDS as u32, 1, Vec::new());
    let core = CoreStorage::declare(&mut shape, &lowered, 0..=0).unwrap();
    let t_id = shape.table::<F128>(tbl_len, 0..=0).unwrap();
    let eq_id = shape.table::<F128>(suffix_fields(ROUNDS), 0..=0).unwrap();
    let ro_id = shape.table::<F128>(1 << ROUNDS, 0..=0).unwrap();
    let pw_id = shape.table::<F128>(1, 0..=0).unwrap();

    let device = Device::new(0, &shape).unwrap();
    let ctx = device.begin().unwrap();
    let tbl = DeviceTable::from_host(&ctx, t_id, &vec![F128::one(); tbl_len]).unwrap();
    let eq_dev = ctx.reserve(eq_id, suffix_fields(ROUNDS)).unwrap();
    let ro_tbl = DeviceTable::from_host(&ctx, ro_id, &vec![F128::one(); 1 << ROUNDS])
        .unwrap()
        .into_read_only();
    let pw_dev = ctx.reserve(pw_id, 1).unwrap();
    let mut session = BatchSession::start(&ctx, core, &decl, &lowered, &start, &values).unwrap();

    let src = EqSource::Table {
        table: &tbl,
        offset: 0,
    };
    assert!(session
        .build_eq(
            src,
            &tbl,
            ROUNDS as u32,
            EqMode::SplitPoint { lo_bits: 2 },
            None
        )
        .is_err());
    assert!(session
        .build_eq(
            src,
            &ro_tbl,
            ROUNDS as u32,
            EqMode::SplitPoint { lo_bits: 2 },
            None
        )
        .is_err());
    assert!(session
        .build_eq(
            EqSource::Draws(&[0; ROUNDS]),
            &eq_dev,
            ROUNDS as u32,
            EqMode::SuffixWindows,
            None
        )
        .is_err());
    assert!(session
        .build_eq(
            src,
            &eq_dev,
            0,
            EqMode::SplitPoint { lo_bits: 0 },
            Some(EqProtection {
                ranges: &tbl,
                gamma: &tbl,
                range_count: 1,
                pw_out: &pw_dev,
                pw_offset: 0,
            }),
        )
        .is_err());
    assert!(session
        .build_eq(
            src,
            &eq_dev,
            ROUNDS as u32,
            EqMode::SplitPoint { lo_bits: 2 },
            Some(EqProtection {
                ranges: &tbl,
                gamma: &tbl,
                range_count: 1,
                pw_out: &eq_dev,
                pw_offset: 0,
            }),
        )
        .is_err());
    let gruen = Some(FusedGruenSpec {
        tau: &tbl,
        eq: &eq_dev,
        window: suffix_windows(ROUNDS)[0],
        at_one: true,
        zero_high: false,
    });
    assert!(session
        .run_fused_round(&FusedRoundSpec {
            member_idx: 0,
            batch_round: 0,
            summand: SummandKind::PairQuad,
            from: &[&tbl, &ro_tbl],
            to: Some(&[&tbl, &pw_dev]),
            pairs: 1 << (ROUNDS - 1),
            bind_prev: false,
            gruen,
            reset_wire: true,
            finish_round: true,
            blocks: None,
        })
        .is_err());
    assert!(session
        .run_fused_round(&FusedRoundSpec {
            member_idx: 0,
            batch_round: 0,
            summand: SummandKind::PairQuad,
            from: &[&tbl, &ro_tbl],
            to: None,
            pairs: 1 << (ROUNDS - 1),
            bind_prev: false,
            gruen,
            reset_wire: true,
            finish_round: true,
            blocks: Some(MAX_BLOCKS + 1),
        })
        .is_err());

    let ext_sink = ExternalSinkSpec {
        member_idx: 0,
        batch_round: 0,
        member_degree: 3,
        mode: ExternalSinkMode::GruenCubic {
            tau: &tbl,
            at_one: true,
        },
        reset_wire: true,
        finish_round: false,
        blocks: 1,
    };
    // SAFETY: closures below perform no CUDA memory accesses and return SUCCESS or validation errors.
    unsafe {
        assert!(session
            .launch_external("bje_test_ro", None, &[TableAccess::write(&ro_tbl)], |_| {
                Ok(SUCCESS)
            })
            .is_err());
        assert!(session
            .launch_external(
                "bje_test_alias",
                None,
                &[TableAccess::read(&tbl), TableAccess::write(&tbl)],
                |_| Ok(SUCCESS),
            )
            .is_err());
        assert!(session
            .launch_external(
                "bje_test_blocks",
                Some(ExternalSinkSpec {
                    blocks: MAX_BLOCKS + 1,
                    ..ext_sink
                }),
                &[],
                |_| Ok(SUCCESS),
            )
            .is_err());
        assert!(session
            .launch_external(
                "bje_test_unregistered",
                None,
                &[TableAccess::read(&tbl)],
                |v| {
                    assert!(v.input(&eq_dev).is_err());
                    assert!(v.output(&tbl).is_err());
                    assert!(v.coeff_ptr(1).is_err());
                    assert!(v.draw_ptr(0).is_err());
                    let _ = v.input(&eq_dev)?;
                    Ok(SUCCESS)
                },
            )
            .is_err());
        session
            .launch_external(
                "bje_test_checked",
                Some(ext_sink),
                &[TableAccess::read(&ro_tbl), TableAccess::write(&pw_dev)],
                |v| {
                    assert!(v.sink().is_some());
                    assert!(!v.fault_ptr().is_null());
                    assert!(!v.coeff_ptr(0)?.is_null());
                    assert!(!v.challenge_ptr(0)?.is_null());
                    assert!(!v.draw_ptr(v.lowered().coeff_slots()[0])?.is_null());
                    assert!(!v.output_slot_ptr(0, 1)?.is_null());
                    assert!(v.output_slot_ptr(0, 2).is_err());
                    assert!(!v.input(&tbl)?.is_null());
                    assert!(!v.input(&ro_tbl)?.is_null());
                    assert!(!v.output(&pw_dev)?.is_null());
                    Ok(SUCCESS)
                },
            )
            .unwrap();
    }
    session.run_post().unwrap();
    assert!(session.write_member_claim(0, 0, 0).is_err());
    assert!(session.write_output_from_table(0, &tbl, 0, 1).is_err());
    assert!(session.run_post().is_err());
    // SAFETY: closure performs no CUDA memory accesses and checks closed-span rejection.
    unsafe {
        assert!(session
            .launch_external("bje_test_closed_post", None, &[], |v| {
                let _ = v.output_slot_ptr(0, 1)?;
                Ok(SUCCESS)
            })
            .is_err());
    }
}

#[expect(clippy::unwrap_used, reason = "guard assertion failure fails the test")]
fn assert_receipt_write_span_guards() {
    // Prefix-exit fixture: exit 0 covers outputs 0..3, postfix covers outputs 3..5.
    const TOTAL: usize = 4;
    const PREFIX: usize = 2;
    let mut exit_builder = Schedule::builder(13, 0, 0);
    exit_builder.push(Op::Label(&TAG)).unwrap();
    exit_builder.push(Op::Squeeze { into: slot(2, 2) }).unwrap();
    for r in 0..TOTAL {
        exit_builder
            .push(Op::AbsorbRound {
                round: r as u32,
                form: RoundForm::Plain { degree: 2 },
                encoding: RoundEncoding::Private,
            })
            .unwrap();
        exit_builder
            .push(Op::Squeeze {
                into: slot(4 + r, 1),
            })
            .unwrap();
        if r + 1 == PREFIX {
            exit_builder
                .push(Op::Absorb {
                    channel: Channel::Public,
                    values: slot(8, 3),
                    source: FieldSource::Computed,
                })
                .unwrap();
            exit_builder.push(Op::RestartClaim { from: 8 }).unwrap();
        }
    }
    exit_builder
        .push(Op::Absorb {
            channel: Channel::Public,
            values: slot(11, 2),
            source: FieldSource::Computed,
        })
        .unwrap();
    let exit_sched = exit_builder
        .build(Some(BatchClaim {
            inputs: slot(0, 2),
            coefficients: slot(2, 2),
        }))
        .unwrap();
    let exit_decl = BatchDecl {
        name: "core.guard_exit",
        members: vec![
            plain_quad_member("native", TOTAL, "term", 2),
            plain_quad_member("prefix", PREFIX, "exit", 3),
        ],
    };
    let exit_lowered = LoweredSchedule::lower(&exit_sched, &exit_decl).unwrap();
    assert_eq!(exit_lowered.post_first_output(), 3);

    let mut fields = vec![None; 13];
    fields[0] = Some(field(0x21));
    fields[1] = Some(field(0x22));
    let exit_values = Values::new(fields, Vec::new());
    let start = EndState::capture(&tape()).unwrap();
    let ones = vec![F128::one(); 1 << TOTAL];

    let mut shape = Shape::new(TOTAL as u32, 1, Vec::new());
    let core = CoreStorage::declare(&mut shape, &exit_lowered, 0..=0).unwrap();
    let bank_ids = BankPairIds::declare(&mut shape, ones.len()).unwrap();
    let src_id = shape.table::<F128>(2, 0..=0).unwrap();

    let device = Device::new(0, &shape).unwrap();
    let ctx = device.begin().unwrap();
    let (bank_a, bank_b) = bank_ids.init(&ctx, &ones, &ones).unwrap();
    let src_dev = DeviceTable::from_host(&ctx, src_id, &[F128::one(); 2]).unwrap();
    let (a_refs, b_refs) = ([&bank_a[0], &bank_a[1]], [&bank_b[0], &bank_b[1]]);
    let mut session =
        BatchSession::start(&ctx, core, &exit_decl, &exit_lowered, &start, &exit_values).unwrap();

    let tail_spec = |first_output| TailMemberSpec {
        member_idx: 0,
        summand: SummandKind::PlainQuad,
        bank_a: &a_refs,
        bank_b: &b_refs,
        active_in_a: true,
        pairs: 1u32 << (TOTAL - PREFIX - 1),
        needs_entry_bind: true,
        gruen: None,
        terminal: Some(TailTerminalSpec {
            first_output,
            first_col: 0,
            lanes: 2,
            extra: None,
        }),
    };

    // Pending span is exit 0 (0..3): postfix index 3 and premature tail/post are rejected.
    assert!(session.write_member_claim(0, 1, 3).is_err());
    assert!(session.write_output_from_table(3, &src_dev, 0, 1).is_err());
    assert!(session.run_post().is_err());
    assert!(session.run_tail(PREFIX, &[tail_spec(3)], true).is_err());
    // SAFETY: closure performs no CUDA memory accesses and verifies pending exit span checks.
    unsafe {
        session
            .launch_external("bje_test_exit_span", None, &[], |v| {
                assert!(!v.output_slot_ptr(0, 3)?.is_null());
                assert!(v.output_slot_ptr(3, 1).is_err());
                Ok(SUCCESS)
            })
            .unwrap();
    }

    // Absorb exit 0: closes 0..3 and opens postfix 3..5.
    session.run_exit(0).unwrap();
    assert!(session.run_exit(0).is_err());
    assert!(session.write_member_claim(0, 1, 0).is_err());
    assert!(session.write_output_from_table(0, &src_dev, 0, 1).is_err());
    // SAFETY: closure performs no CUDA memory accesses and verifies closed exit / open postfix span.
    unsafe {
        session
            .launch_external("bje_test_post_span", None, &[], |v| {
                assert!(v.output_slot_ptr(0, 1).is_err());
                assert!(!v.output_slot_ptr(3, 2)?.is_null());
                Ok(SUCCESS)
            })
            .unwrap();
    }
    // Tail rejects stale exit index 0 and accepts valid postfix index 3.
    assert!(session.run_tail(PREFIX, &[tail_spec(0)], true).is_err());
    session.run_tail(PREFIX, &[tail_spec(3)], true).unwrap();
    assert!(session.write_member_claim(0, 3, 3).is_err());
    assert!(session.write_output_from_table(3, &src_dev, 0, 1).is_err());
    assert!(session.run_post().is_err());
    assert!(session.run_tail(PREFIX, &[tail_spec(3)], true).is_err());

    // Two-member tail fixture: reject duplicate and partially overlapping terminal intervals.
    let mut dup_builder = Schedule::builder(12, 0, 0);
    dup_builder.push(Op::Label(&TAG)).unwrap();
    dup_builder.push(Op::Squeeze { into: slot(2, 2) }).unwrap();
    for r in 0..TOTAL {
        dup_builder
            .push(Op::AbsorbRound {
                round: r as u32,
                form: RoundForm::Plain { degree: 2 },
                encoding: RoundEncoding::Private,
            })
            .unwrap();
        dup_builder
            .push(Op::Squeeze {
                into: slot(4 + r, 1),
            })
            .unwrap();
    }
    dup_builder
        .push(Op::Absorb {
            channel: Channel::Public,
            values: slot(8, 4),
            source: FieldSource::Computed,
        })
        .unwrap();
    let dup_sched = dup_builder
        .build(Some(BatchClaim {
            inputs: slot(0, 2),
            coefficients: slot(2, 2),
        }))
        .unwrap();
    let dup_decl = BatchDecl {
        name: "core.guard_overlap",
        members: vec![
            plain_quad_member("m0", TOTAL, "out0", 2),
            plain_quad_member("m1", TOTAL, "out1", 2),
        ],
    };
    let dup_lowered = LoweredSchedule::lower(&dup_sched, &dup_decl).unwrap();
    let mut dup_fields = vec![None; 12];
    dup_fields[0] = Some(field(0x31));
    dup_fields[1] = Some(field(0x32));
    let dup_values = Values::new(dup_fields, Vec::new());

    let mut shape2 = Shape::new(TOTAL as u32, 1, Vec::new());
    let core2 = CoreStorage::declare(&mut shape2, &dup_lowered, 0..=0).unwrap();
    let b0_ids = BankPairIds::declare(&mut shape2, ones.len()).unwrap();
    let b1_ids = BankPairIds::declare(&mut shape2, ones.len()).unwrap();
    let src2_id = shape2.table::<F128>(1, 0..=0).unwrap();

    let device2 = Device::new(0, &shape2).unwrap();
    let ctx2 = device2.begin().unwrap();
    let (m0_a, m0_b) = b0_ids.init(&ctx2, &ones, &ones).unwrap();
    let (m1_a, m1_b) = b1_ids.init(&ctx2, &ones, &ones).unwrap();
    let src2_dev = DeviceTable::from_host(&ctx2, src2_id, &[F128::one()]).unwrap();
    let (m0_ar, m0_br) = ([&m0_a[0], &m0_a[1]], [&m0_b[0], &m0_b[1]]);
    let (m1_ar, m1_br) = ([&m1_a[0], &m1_a[1]], [&m1_b[0], &m1_b[1]]);
    let mut session2 =
        BatchSession::start(&ctx2, core2, &dup_decl, &dup_lowered, &start, &dup_values).unwrap();

    let mk_member = |member_idx, first_output, lanes| {
        let (ba, bb) = if member_idx == 0 {
            (&m0_ar[..], &m0_br[..])
        } else {
            (&m1_ar[..], &m1_br[..])
        };
        TailMemberSpec {
            member_idx,
            summand: SummandKind::PlainQuad,
            bank_a: ba,
            bank_b: bb,
            active_in_a: true,
            pairs: 1u32 << (TOTAL - PREFIX - 1),
            needs_entry_bind: true,
            gruen: None,
            terminal: Some(TailTerminalSpec {
                first_output,
                first_col: 0,
                lanes,
                extra: None,
            }),
        }
    };
    assert!(session2
        .run_tail(PREFIX, &[mk_member(0, 0, 1), mk_member(1, 0, 1)], false)
        .is_err());
    assert!(session2
        .run_tail(PREFIX, &[mk_member(0, 0, 2), mk_member(1, 1, 1)], false)
        .is_err());
    session2
        .run_tail(PREFIX, &[mk_member(0, 0, 2), mk_member(1, 2, 1)], false)
        .unwrap();
    assert!(session2
        .write_output_from_table(1, &src2_dev, 0, 1)
        .is_err());
    session2
        .write_output_from_table(3, &src2_dev, 0, 1)
        .unwrap();
    session2.run_post().unwrap();
    assert!(session2
        .write_output_from_table(3, &src2_dev, 0, 1)
        .is_err());
}

// keep: (c) engine core parity against CPU RamOutputCore (14 rounds, zero tau in fused/tail, redrawn slot 1, width 8, fault and launch/receipt guards)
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

    assert_launch_and_lowerer_guards();
    assert_receipt_write_span_guards();
}
