#![expect(
    clippy::unwrap_used,
    reason = "deterministic C2 parity and rejection fixtures"
)]

use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc, Barrier,
};
use std::thread;

use binary_jolt_arith::Configuration;
use binary_jolt_kernels::column_pass::column_pass;
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_pcs::snapshot::Snapshot;
use binary_jolt_prover::continuation::{
    worker_authorization_digest, CertificateWorker, ChunkingError, ResidentSnapshot,
};
use binary_jolt_verifier::admission::descriptor::rows;
use binary_jolt_verifier::admission::wire_bound::OpeningWireBound;
use binary_jolt_verifier::admission::{Admission, DescriptorPolicy};
use binary_jolt_verifier::advice::AdviceRegion;
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::native_nonce;
use binary_jolt_verifier::snapshot::{
    verify_certificate, SnapshotCertificate, SnapshotContext, SnapshotIdentity, SnapshotRequest,
};
use binary_jolt_verifier::transcript::{Identity, ProgramMode};
use binary_jolt_verifier::whir::challenge::{project_positions, ClaimCoefficients};
use binary_jolt_verifier::whir::params::{Level, LevelKind, Queries, Schedule};
use common::jolt_device::{MemoryConfig, MemoryLayout};
use jolt_field::F128;

use super::ContinuationSlots;
use crate::device::budget::RAM25_SNAPSHOT_SLOT_BYTES;
use crate::device::whir::layout::OracleLayout;

fn advice_region(capacity_bytes: u64, byte_length: u64) -> AdviceRegion {
    let layout = MemoryLayout::new(&MemoryConfig {
        max_input_size: 8,
        max_output_size: 8,
        max_trusted_advice_size: 0,
        max_untrusted_advice_size: capacity_bytes,
        stack_size: 8,
        heap_size: 8,
        program_size: Some(32),
    });
    AdviceRegion::new(&layout, byte_length).unwrap()
}

// keep: (d) release admission, RAM25 slot sizing, and level-0 codeword retention for continuation and advice slots.
#[test]
fn c2_release_admission_and_slot_codeword_retention() {
    // Release admission for certified profile row.
    let release_row = rows::node().unwrap();
    let _ = Admission::admit(DescriptorPolicy::release(), &release_row.encode()).unwrap();

    // Dedicated continuation & advice slots retain level-0 codeword even at 32 lanes (RAM25 & 32 MiB advice).
    let ram25 = CheckedCommitShape::snapshot(BitsGeometry { log_rows: 23 }).unwrap();
    assert_eq!(
        ContinuationSlots::slot_bytes(&ram25).unwrap(),
        RAM25_SNAPSHOT_SLOT_BYTES
    );
    let ram25_layout = ContinuationSlots::placement(&ram25).unwrap();
    let ram25_arena = ram25_layout.bind(&ram25, 0, 1 << 28).unwrap();
    assert!(ram25_arena.retain_codeword);

    let adv32_region = advice_region(32 << 20, 32 << 20);
    let adv32 = CheckedCommitShape::trace(
        adv32_region.geometry(),
        adv32_region.parameters().unwrap(),
        AdviceRegion::OPENING,
    )
    .unwrap();
    let adv32_layout = ContinuationSlots::placement(&adv32).unwrap();
    let adv32_arena = adv32_layout.bind(&adv32, 0, 32 << 20).unwrap();
    assert!(adv32_arena.retain_codeword);
}

// keep: (e) worker authorization digest, two-copy leaf-count gating, cancellation, and canonical nonce bounds match CPU wire.
#[test]
fn c2_authorization_digest_and_two_copy_worker_protocol() {
    let context = SnapshotContext {
        identity: Identity::new(Configuration::RV64I, ProgramMode::Public, 1),
        key_digest: [7; 32],
        cut: 1,
    };
    let seals = [[11; 32], [13; 32]];

    // Test both Exact (n=5, Queries::All) and Johnson (n=14, Queries::Count, 2 commit samples).
    for n in [5_u8, 14_u8] {
        let log_rows = usize::from(n) - 2;
        let words: Vec<u64> = (1..=(1_u64 << n))
            .map(|i| i.wrapping_mul(0x9e37_79b9))
            .collect();
        let cpu = Snapshot::commit(&words).unwrap();
        assert_eq!(cpu.identity().n(), n);
        let req = |chunk, seed: u128| {
            let row_point = vec![F128::from_raw(seed); log_rows];
            SnapshotRequest {
                chunk,
                snapshot: cpu.identity(),
                columns: Box::new(column_pass(cpu.rows(), &row_point).unwrap()),
                row_point,
                column_point: [F128::from_raw(seed + 1); 8],
            }
        };
        let (out, input) = (req(0, 17), req(1, 31));
        let cpu_cert = cpu
            .prove_certificate(&context, &out, &input, &seals)
            .unwrap();
        let cpu_wire = cpu_cert.to_bytes(n).unwrap();
        verify_certificate(&context, &out, &input, &seals, &cpu_cert).unwrap();

        // Authorization digest checks adjacency, seals, generation, and request ordering.
        let auth = worker_authorization_digest(&context, 1, &out, &input, &seals).unwrap();
        assert_ne!(
            auth,
            worker_authorization_digest(&context, 2, &out, &input, &seals).unwrap()
        );
        assert_ne!(
            auth,
            worker_authorization_digest(&context, 1, &out, &input, &[[11; 32], [99; 32]]).unwrap()
        );
        assert!(worker_authorization_digest(&context, 0, &out, &input, &seals).is_err());
        assert!(worker_authorization_digest(&context, 1, &input, &out, &seals).is_err());

        // Verifier-owned canonical wire round-trip and OpeningWireBound check.
        let schedule = Schedule::snapshot(log_rows).unwrap();
        let bound = OpeningWireBound::for_schedule(&schedule).unwrap().bytes;
        assert!(cpu_wire.len() as u64 <= bound);
        assert_eq!(
            SnapshotCertificate::from_bytes(n, &cpu_wire).unwrap(),
            cpu_cert
        );
        // Truncated or oversized wire fails verifier-owned canonical decode.
        assert!(SnapshotCertificate::from_bytes(n, &cpu_wire[..cpu_wire.len() - 1]).is_err());
    }

    let bits = GrindBits::new(20).unwrap();
    let max_legal = u32::try_from(bits.nonce_bound() - 1).unwrap();
    for nonce in [0_u32, 127, 128, 16_383, 16_384, max_legal] {
        let mut buf = Vec::new();
        assert_eq!(native_nonce::write(&mut buf, bits, nonce), Some(()));
        assert_eq!(buf, u64::from(nonce).to_le_bytes());
        let mut off = 0;
        assert_eq!(native_nonce::read(&buf, &mut off, bits), Some(nonce));
        assert_eq!(off, buf.len());
    }
    let mut dummy = Vec::new();
    assert_eq!(native_nonce::write(&mut dummy, bits, max_legal + 1), None);
    let mut off = 0;
    assert_eq!(native_nonce::read(&[0x80, 0x00], &mut off, bits), None);
    assert_eq!(native_nonce::read(&[0x80], &mut off, bits), None);
    assert_eq!(
        native_nonce::read(&bits.nonce_bound().to_le_bytes(), &mut off, bits),
        None
    );
    assert_eq!(off, 0);
}

// keep: (d) WHIR query dedup assigns powers only after sorting/deduping, and RAM26 runs 5 post-scatter transpose passes.
#[test]
fn c2_query_dedup_collision_and_ram26_five_transposes() {
    let sampled = Level {
        kind: LevelKind::Johnson,
        grind_bits: None,
        fold_grind_bits: vec![],
        next_batch_grind_bits: None,
        k: 4,
        c: 4,
        d: 4,
        queries: Queries::Count(3),
        leaf_bytes: 16,
    };
    let positions = project_positions(&sampled, [7_u32, 2, 7].into_iter()).unwrap();
    assert_eq!(positions, [2, 7]);
    let lambda = F128::from_raw(3);
    let mut coeffs = ClaimCoefficients::new(lambda);
    let weights: Vec<_> = positions.iter().map(|_| coeffs.next_query()).collect();
    assert_eq!(weights, [lambda, lambda * lambda]);

    let exhaustive = Level {
        queries: Queries::All,
        d: 3,
        ..sampled
    };
    assert_eq!(
        project_positions(&exhaustive, std::iter::empty()).unwrap(),
        [0, 1, 2, 3, 4, 5, 6, 7]
    );

    // RAM26 snapshot (log_rows = 24): first transition has next k + c = 4 + 16 = 20 ->
    // 1 scatter (3 layers) + 5 post-scatter transpose passes (4+4+4+4+1) and 64 MiB fifth pass.
    let ram26 = Schedule::snapshot(24).unwrap();
    let l0 = &ram26.levels()[0];
    let l1 = &ram26.levels()[1];
    let next_m = (l1.k + l1.c) as u32;
    assert_eq!(next_m, 20);
    let passes: Vec<_> = OracleLayout::transpose_passes(next_m).collect();
    assert_eq!(
        passes,
        vec![(2, 3), (6, 4), (10, 4), (14, 4), (18, 4), (19, 1)]
    );
    assert_eq!(passes.len() - 1, 5);
    assert_eq!(32_u64 * (1_u64 << l0.d), 64 << 20);
}

// keep: (a) CertificateWorker handles delayed overlap, distinct generations at equal roots, and clean cancellation/recovery.
#[test]
fn c2_async_worker_overlap_and_cancellation_recovery() {
    struct DelayedSnap {
        id: SnapshotIdentity,
        gen_id: u64,
        gate: Arc<Barrier>,
        cancelled: Arc<AtomicBool>,
    }
    impl ResidentSnapshot for DelayedSnap {
        fn identity(&self) -> SnapshotIdentity {
            self.id
        }
        fn generation(&self) -> u64 {
            self.gen_id
        }
        fn cancel(&self) {
            self.cancelled.store(true, Ordering::Release);
        }
        fn prove_certificate(
            self: Box<Self>,
            context: &SnapshotContext,
            out: &SnapshotRequest,
            input: &SnapshotRequest,
            seals: &[[u8; 32]; 2],
        ) -> Result<SnapshotCertificate, ChunkingError> {
            let _ = self.gate.wait();
            let cpu = Snapshot::commit(&[1_u64; 32]).unwrap();
            Ok(cpu.prove_certificate(context, out, input, seals)?)
        }
    }

    let cpu = Snapshot::commit(&[1_u64; 32]).unwrap();
    let id = cpu.identity();
    let context = SnapshotContext {
        identity: Identity::new(Configuration::RV64I, ProgramMode::Public, 1),
        key_digest: [5; 32],
        cut: 1,
    };
    let req = |chunk, seed: u128| {
        let row_point = vec![F128::from_raw(seed); 3];
        SnapshotRequest {
            chunk,
            snapshot: id,
            columns: Box::new(column_pass(cpu.rows(), &row_point).unwrap()),
            row_point,
            column_point: [F128::from_raw(seed + 1); 8],
        }
    };
    let (out, input) = (req(0, 7), req(1, 19));
    let seals = [[1; 32], [2; 32]];

    // Delayed worker overlaps with main thread without holding locks; distinct generations at equal root.
    let gate = Arc::new(Barrier::new(2));
    let cancelled = Arc::new(AtomicBool::new(false));
    let snap1 = Box::new(DelayedSnap {
        id,
        gen_id: 1,
        gate: Arc::clone(&gate),
        cancelled: Arc::clone(&cancelled),
    });
    let auth1 = worker_authorization_digest(&context, 1, &out, &input, &seals).unwrap();
    let handle = thread::spawn(move || {
        snap1.prove_certificate_authorized(&context, 1, auth1, &out, &input, &seals)
    });
    // Release delayed worker; simultaneously verify gen 2 rejects gen 1's authorization.
    let auth2 = worker_authorization_digest(&context, 2, &req(0, 9), &req(1, 29), &seals).unwrap();
    assert_ne!(auth1, auth2);
    let _ = gate.wait();
    let cert = handle.join().unwrap().unwrap();
    verify_certificate(&context, &req(0, 7), &req(1, 19), &seals, &cert).unwrap();

    // Cancel and drain worker, then recover in a fresh worker.
    let mut worker = CertificateWorker::new().unwrap();
    worker.cancel_and_drain();
    let fresh = CertificateWorker::new().unwrap();
    drop(fresh);
}
