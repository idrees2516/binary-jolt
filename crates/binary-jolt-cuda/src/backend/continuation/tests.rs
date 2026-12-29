use std::error::Error;

use binary_jolt_arith::{Addon, Configuration, SHEET_COLUMNS};
use binary_jolt_kernels::column_pass::column_pass;
use binary_jolt_pcs::snapshot::Snapshot;
use binary_jolt_prover::continuation::ContinuationSnapshots;
use binary_jolt_verifier::{
    program::ProgramMode,
    snapshot::{verify_certificate, SnapshotContext, SnapshotRequest},
    transcript::Identity,
};
use jolt_field::F128;

type TestResult<T> = Result<T, Box<dyn Error>>;

const RELEASE_CONFIG: Configuration = Configuration::ALL_ON.with(Addon::Xbigint);

// keep: (d) device snapshot commits, columns and certificate openings preserve CPU bytes.
#[test]
#[ignore = "bounded device test: requires CUDA"]
fn device_resident_snapshot_and_certificate_sanitizer() -> TestResult<()> {
    // Exact n = 8 and n = 9 schedules. synccheck times out on Johnson's 20-bit query grinds.
    check_device_snapshot_certificates(10, &[1 << 8, (1 << 8) + 5])
}

// keep: (d) device snapshots preserve CPU bytes on both sides of the Johnson threshold.
#[test]
#[ignore = "requires a CUDA device"]
fn device_resident_snapshot_and_certificate_johnson() -> TestResult<()> {
    let mut lens: Vec<_> = (5..=13).map(|n| 1 << n).collect();
    lens.push((1 << 13) + 5);
    check_device_snapshot_certificates(14, &lens)
}

fn check_device_snapshot_certificates(max_log_words: u8, lens: &[u64]) -> TestResult<()> {
    use crate::device::whir::snapshot::tests::check_scalar_opening;
    use crate::{CudaBackend, Shape};
    use binary_jolt_arith::LOG_ROW_WORDS;
    use binary_jolt_verifier::whir::params::Schedule;

    let mut shape = Shape::new(10, 1, Vec::new());
    shape.continuation_snapshots(max_log_words, 3)?;
    let backend = CudaBackend::new(0, &shape)?;
    let session = backend.session(&shape)?;
    for &len in lens {
        let n = Snapshot::word_exponent_for_extent(len.try_into()?)?;
        let check = || check_snapshot_certificates(&session, &[len]);
        if n <= 13 {
            let schedule = Schedule::snapshot(usize::from(n) - LOG_ROW_WORDS)?;
            check_scalar_opening(&schedule, check)?;
        } else {
            check()?;
        }
    }
    // keep: (e) identical-root snapshots fail ambiguous lookup and respect cut, side and cancel.
    if max_log_words == 10 {
        use binary_jolt_prover::continuation::SnapshotSlotSide;
        let (words, row) = (vec![1_u64; 1 << 8], [F128::from_raw(7); 6]);
        let a = session.commit_for_cut(0, &words, words.len())?;
        let b = session.commit_for_cut(1, &words, words.len())?;
        let id = a.identity();
        let cols = |cut, side| session.columns_for_cut(cut, side, id, &row);
        assert!(session.columns(id, &row).is_err());
        assert!(cols(0, SnapshotSlotSide::Outgoing)?.is_some());
        a.promote_to_incoming();
        b.cancel();
        assert!(cols(1, SnapshotSlotSide::Incoming)?.is_some());
        assert!(cols(1, SnapshotSlotSide::Outgoing).is_err());
        b.promote_to_incoming();
        assert!(cols(2, SnapshotSlotSide::Incoming).is_err());
    }
    Ok(())
}

/// Checks a snapshot of each extent in `lens` words against the CPU: identity,
/// both requests' columns, certificate.
fn check_snapshot_certificates(
    snapshots: &dyn ContinuationSnapshots,
    lens: &[u64],
) -> TestResult<()> {
    let context = SnapshotContext {
        identity: Identity::new(RELEASE_CONFIG, ProgramMode::Public, 1),
        key_digest: [7; 32],
        cut: 1,
    };
    let seals = [[11; 32], [13; 32]];
    for &len in lens {
        let words: Vec<u64> = (1..=len)
            .map(|word| word.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .collect();
        let cpu = Snapshot::commit_extent(&words, words.len())?;
        let resident = snapshots.commit(&words, words.len())?;
        let identity = cpu.identity();
        assert_eq!(resident.identity(), identity);
        let request = |chunk: u32, salt: u128| -> TestResult<SnapshotRequest> {
            let row_point: Vec<_> = (0..usize::from(identity.n()) - 2)
                .map(|index| F128::from_raw(salt + (1 << (index + 68))))
                .collect();
            let columns: Box<[F128; SHEET_COLUMNS]> = snapshots
                .columns(identity, &row_point)?
                .ok_or("released snapshot")?;
            assert_eq!(*columns, column_pass(cpu.rows(), &row_point)?);
            Ok(SnapshotRequest {
                chunk,
                snapshot: identity,
                row_point,
                column_point: std::array::from_fn(|index| F128::from_raw(salt + index as u128)),
                columns,
            })
        };
        let (out, input) = (request(0, 101)?, request(1, 303)?);
        let expected = cpu.prove_certificate(&context, &out, &input, &seals)?;
        let actual = resident.prove_certificate(&context, &out, &input, &seals)?;
        assert_eq!(actual, expected);
        verify_certificate(&context, &out, &input, &seals, &actual)?;
        assert!(snapshots.columns(identity, &out.row_point).is_err());
    }
    Ok(())
}
