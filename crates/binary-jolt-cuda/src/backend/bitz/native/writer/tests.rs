use super::*;
use std::error::Error;

use crate::bitz::compact::test_support::SOURCE;
use crate::{backend::bitz::ResidentFault, backend::CudaAuxiliaryCommitted, device::Device};

// keep: (d) Replay resident writes for M, X, mixed, retry and a single level, including arena reuse.
#[test]
#[ignore = "device suite: resident arithmetic requires sm_120"]
fn borrowed_proof_parity() -> Result<(), Box<dyn Error>> {
    for case in oracle::fixtures()? {
        let source = CompactSource {
            trace_rows: 1 << case.log_t,
            ..SOURCE
        };
        let mut shape = Shape::new(case.log_t.into(), 1, Vec::new());
        let mut layouts = BitzLayouts::arithmetic(
            &mut shape,
            &case.layout,
            &case.plan,
            case.source.as_ref(),
            Vec::new(),
        )?;
        let extra = shape.table(16, BITZ_FRONT..=BITZ_FRONT)?;
        let flag = shape.table(1, BITZ_FRONT..=BITZ_FRONT)?;
        let ctx = Device::new(0, &shape)?.begin()?;
        let n = case.native.len();
        let (layout, rows) = case.sheet()?;
        let [low, high] = layout.pos_ra();
        let columns = [
            u64::from(low.start()),
            u64::from(high.start()),
            layout.should_branch() as u64,
            layout.jalr_low_bit() as u64,
            layout.keys_differ() as u64,
        ];
        let mut words = [0; 32];
        words[..rows.len() * 4].copy_from_slice(rows.as_flattened());
        for (i, r) in case.native.iter().enumerate() {
            for (j, v) in [r.rs1, r.rs2, 0, r.rd].into_iter().enumerate() {
                words[8 + j * n + i] = v;
            }
        }
        let trace = Table::from_host(&ctx, extra, &oracle::packed(&words, 16))?;
        let fault = ctx.reserve(flag, 1)?;
        let (advice, mut scatter) = case.scatter(&layouts, &ctx, source)?;
        let mut expected = Some(case.run);
        if case.retry {
            assert!(expected
                .as_ref()
                .ok_or(BitzError::Shape)?
                .fixture_arithmetic()?
                .prime_nonce
                .is_some());
        }
        for pass in 0..=2 {
            let refuse = pass == 0;
            if let Some(aux) = &layouts.auxiliary {
                let rows = aux.whir.reserve(&ctx)?;
                ctx.write_host(rows.table(), &vec![[u64::MAX; 4]; rows.table().len()])?;
            }
            let mut transcript = replay_verifier(&case.seed);
            let mut wire = Output::default();
            let run = if n == 0 {
                use super::submit::Input;
                let out = &mut layouts.writer.as_mut().ok_or(BitzError::Shape)?.storage[3].1;
                let saved = refuse.then(|| std::mem::replace(out, 3));
                let result = layouts.submit_placed(
                    &ctx,
                    Some(Input {
                        source,
                        native: None,
                        transcript: &mut transcript,
                        wire: &mut wire,
                        scatter: scatter.as_mut(),
                        keccak: None,
                        vectors: None,
                    }),
                );
                if let Some(len) = saved {
                    layouts.writer.as_mut().ok_or(BitzError::Shape)?.storage[3].1 = len;
                    assert!(result.is_err_and(|e| matches!(e, BinaryJoltProverError::Device(d)
                        if matches!(d.downcast_ref(), Some(BitzError::Resident(ResidentFault::BadPlan))))));
                    assert_eq!(checkpoint(&transcript)?, checkpoint(&case.seed)?);
                    continue;
                }
                result?
            } else {
                let mut writer = ArithmeticWriter {
                    ctx: &ctx,
                    layouts: &layouts,
                    source,
                    transcript: &mut transcript,
                    wire: &mut wire,
                    scatter: scatter.as_mut(),
                    keccak: None,
                    vectors: None,
                };
                ctx.write_host(&fault, &[F128::from_raw(u128::from(refuse))])?;
                let result = layouts.staged(
                    &ctx,
                    source,
                    &mut writer,
                    |writer, records, banks, workspace| {
                        let slab = records.primary()[0];
                        let (view, _) =
                            folded_view(records, Some(slab), true, case.layout.rectangles().len())
                                .map_err(device_error)?;
                        let placed = PlacedM::new(
                            address(slab),
                            advice,
                            address(&trace),
                            std::array::from_fn(|i| address(&trace) + 64 + (i * n * 8) as u64),
                            columns,
                            n,
                            address(&fault),
                        )
                        .map_err(device_error)?;
                        writer.run(
                            (records, view),
                            Some((placed, &fault)),
                            banks,
                            workspace,
                            vec![&trace],
                        )
                    },
                );
                if refuse {
                    assert!(matches!(
                        result,
                        Err(BitzError::Resident(ResidentFault::InvalidCycle))
                    ));
                    assert_eq!(checkpoint(&transcript)?, checkpoint(&case.seed)?);
                    continue;
                }
                result?
            };
            let cpu = expected
                .as_ref()
                .ok_or(BitzError::Shape)?
                .fixture_arithmetic()?;
            let actual = run.fixture_arithmetic()?;
            assert_eq!(actual.piop.to_bytes()?, cpu.piop.to_bytes()?);
            assert_eq!(actual, cpu, "pass {pass}");
            assert_eq!(checkpoint(&transcript)?, checkpoint(&case.final_state)?);
            // keep: (b) A new epoch cannot reuse a successful X scatter by skipping the write.
            if pass == 1 && n == 0 {
                use crate::bitz::compact::CompactError;
                drop(run);
                let source = CompactSource {
                    epoch: source.epoch + 1,
                    ..source
                };
                let mut writer = ArithmeticWriter {
                    ctx: &ctx,
                    layouts: &layouts,
                    source,
                    transcript: &mut transcript,
                    wire: &mut wire,
                    scatter: &mut |_, _| Ok(()),
                    keccak: None,
                    vectors: None,
                };
                assert!(matches!(
                    layouts.produce(&ctx, BorrowedArithmetic { source, native: None, writer: &mut writer }),
                    Err(BitzError::Device(e)) if matches!(e.downcast_ref::<RecordError>(),
                        Some(RecordError::Compact(CompactError::Identity)))
                ));
                assert_eq!(checkpoint(&transcript)?, checkpoint(&case.final_state)?);
            } else if pass == 2 && case.source.is_some() {
                let mut cpu = replay_verifier(&case.final_state);
                opening(
                    expected.take().ok_or(BitzError::Shape)?,
                    run,
                    &mut cpu,
                    &mut transcript,
                )?;
            }
        }
    }
    Ok(())
}

fn opening(
    reference: IntegerRun,
    run: IntegerRun,
    cpu: &mut BinaryJoltTranscript,
    resident: &mut BinaryJoltTranscript,
) -> Result<(), Box<dyn Error>> {
    use binary_jolt_arith::LOG_SHEET_COLUMNS;
    use binary_jolt_prover::bitz::auxiliary::AuxProverCommitted;
    use binary_jolt_prover::{bitz::auxiliary, stages::hosted::prove_standalone};
    use binary_jolt_verifier::stages::{
        hosted::HostSchedule, reduce::cycles::columns::ColumnsClaim,
    };
    let reference = reference.fixture_auxiliary(cpu)?;
    let actual = run.fixture_auxiliary(resident)?;
    assert_eq!(reference.commitment, actual.commitment);
    let committed = reference
        .state
        .downcast::<AuxProverCommitted>()
        .map_err(|_| BitzError::Shape)?;
    let (left, right) = (reference.member, actual.member);
    assert_eq!(checkpoint(cpu)?, checkpoint(resident)?);
    let schedule = HostSchedule::standalone(&[left.degrees()])?;
    let (a, mut first) = prove_standalone(vec![left], schedule.into_schedule(), cpu)?;
    let schedule = HostSchedule::standalone(&[right.degrees()])?;
    let (b, mut second) = prove_standalone(vec![right], schedule.into_schedule(), resident)?;
    assert_eq!(a.proof, b.proof);
    let a = first.pop().ok_or(BitzError::Shape)?;
    let b = second.pop().ok_or(BitzError::Shape)?;
    assert_eq!(a.point, b.point);
    assert_eq!(a.output_claims, b.output_claims);
    assert_eq!(checkpoint(cpu)?, checkpoint(resident)?);
    let (column, row) = a.point.split_at(LOG_SHEET_COLUMNS);
    let claim = ColumnsClaim::new(
        column.to_vec(),
        row.to_vec(),
        a.output_claims.try_into().map_err(|_| BitzError::Shape)?,
    );
    let expected = auxiliary::open(committed.into_pending(claim.clone()), cpu)?;
    let state = actual
        .state
        .downcast::<CudaAuxiliaryCommitted>()
        .map_err(|_| BitzError::Shape)?;
    let bytes = auxiliary::open_with(resident, |t| state.oracle.open(&claim.opening(), t))?;
    assert_eq!(expected, bytes);
    assert_eq!(checkpoint(cpu)?, checkpoint(resident)?);
    Ok(())
}
