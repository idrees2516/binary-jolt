//! The IVC round trips of both lanes: honest chains verify, determinism
//! holds, tampering is rejected, and the lanes refuse each other's
//! verifiers.

#![expect(
    clippy::unwrap_used,
    reason = "a test fails by panicking"
)]

use binary_jolt_guan::codec::{decode_artifact, encode_artifact};
use binary_jolt_guan::{StepSource as _, canary_from_seed, verify_deterministic,
    verify_streaming, DeterministicIvc, HostLeakGuard, ProveError, SeededDigestSource,
    StreamingInput, StreamingIvc, VerifierError, DIGEST_BYTES,
};

/// A deterministic u64 generator, for the streaming witnesses.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 ^ self.0 >> 31
    }
}

/// One streaming input for step `step`: a statement from the seeded
/// source and a witness of `witness_bytes` pseudo-random bytes.
fn stream_input(source: &SeededDigestSource, step: u64, witness_bytes: usize, seed: u64) -> StreamingInput {
    let mut rng = Rng(seed | 1);
    let mut witness = Vec::with_capacity(witness_bytes);
    for _ in 0..witness_bytes {
        witness.push(rng.next() as u8);
    }
    StreamingInput {
        statement: source.statement_at(step),
        witness,
    }
}

#[test]
fn the_deterministic_lane_round_trips_forest_and_root() {
    let source = SeededDigestSource::new([21u8; DIGEST_BYTES]);
    let mut chain = DeterministicIvc::new(b"round-trip", source.seed(), canary_from_seed(1));
    for _ in 0..25 {
        let _ = chain.push(&source).unwrap();
    }
    // 25 = 0b11001: three open segments, the deepest at height 3.
    assert_eq!(chain.frontier().len(), 3);
    let artifact = chain.finish().unwrap();
    let digest = verify_deterministic(&artifact, &source).unwrap();
    assert_eq!(digest, artifact.public_digest);

    let mut rooted = DeterministicIvc::new(b"round-trip", source.seed(), canary_from_seed(1));
    for _ in 0..25 {
        let _ = rooted.push(&source).unwrap();
    }
    let rooted_artifact = rooted.finish_rooted().unwrap();
    assert_eq!(rooted_artifact.material.frontier.len(), 1);
    assert_eq!(
        rooted_artifact.material.frontier[0].segment.end,
        rooted_artifact.material.covered_end()
    );
    let rooted_digest = verify_deterministic(&rooted_artifact, &source).unwrap();
    assert_eq!(rooted_digest, rooted_artifact.public_digest);
}

#[test]
fn the_streaming_lane_round_trips() {
    let source = SeededDigestSource::new([33u8; DIGEST_BYTES]);
    let mut chain = StreamingIvc::new(b"stream", canary_from_seed(2), None);
    for step in 0..18 {
        let _ = chain
            .push(stream_input(&source, step, 48, 0x5eed + step))
            .unwrap();
    }
    let artifact = chain.finish_rooted().unwrap();
    let digest = verify_streaming(&artifact).unwrap();
    assert_eq!(digest, artifact.public_digest);
    // The streaming verifier takes no source; the deterministic verifier
    // refuses the streaming artifact outright.
    assert_eq!(
        verify_deterministic(&artifact, &source).err(),
        Some(VerifierError::LaneMismatch)
    );
}

#[test]
fn the_witness_budget_rejects_rather_than_drops() {
    let source = SeededDigestSource::new([44u8; DIGEST_BYTES]);
    let cap = 192;
    let mut chain = StreamingIvc::new(b"budget", canary_from_seed(3), Some(cap));
    let mut pushed = 0;
    for step in 0..40 {
        let input = stream_input(&source, step, 32, 0x100 + step);
        match chain.push(input) {
            Ok(_) => pushed += 1,
            Err(ProveError::WitnessBudget) => break,
            Err(other) => {
                assert_eq!(other, ProveError::WitnessBudget, "unexpected error");
                break;
            }
        }
    }
    // Eager merging retains at most the one dangling step's witness
    // between folds — the pair-fold releases each step with the first
    // fold covering it — so forty 32-byte witnesses never trip a
    // 192-byte cap.
    assert_eq!(pushed, 40);
    assert!(chain.retained_bytes() <= 32);
    // A single oversized witness is refused: the retained byte plus the
    // arriving witness cross the cap.
    let rejection = chain
        .push(stream_input(&source, 40, 256, 0x5eed))
        .err();
    assert_eq!(rejection, Some(ProveError::WitnessBudget));
    // Retention falls to zero each time a power-of-two interval closes.
    let mut releasing = StreamingIvc::new(b"release", canary_from_seed(4), None);
    for step in 0..4 {
        let _ = releasing
            .push(stream_input(&source, step, 32, 0x200 + step))
            .unwrap();
    }
    assert_eq!(releasing.retained_bytes(), 0);
    for step in 4..5 {
        let _ = releasing
            .push(stream_input(&source, step, 32, 0x300 + step))
            .unwrap();
    }
    assert_eq!(releasing.retained_bytes(), 32);
}

#[test]
fn identical_chains_produce_identical_artifacts_and_bytes() {
    let source = SeededDigestSource::new([55u8; DIGEST_BYTES]);
    let run = || {
        let mut chain = DeterministicIvc::new(b"determinism", source.seed(), canary_from_seed(5));
        for _ in 0..12 {
            let _ = chain.push(&source).unwrap();
        }
        chain.finish_rooted().unwrap()
    };
    let one = run();
    let two = run();
    assert_eq!(one.public_digest, two.public_digest);
    let guard = HostLeakGuard::new(canary_from_seed(5));
    let bytes_one = encode_artifact(&one, &guard).unwrap();
    let bytes_two = encode_artifact(&two, &guard).unwrap();
    assert_eq!(bytes_one, bytes_two);
}

#[test]
fn tampered_artifacts_are_rejected() {
    let source = SeededDigestSource::new([77u8; DIGEST_BYTES]);
    let mut chain = DeterministicIvc::new(b"tamper", source.seed(), canary_from_seed(6));
    for _ in 0..13 {
        let _ = chain.push(&source).unwrap();
    }
    let artifact = chain.finish_rooted().unwrap();
    assert!(verify_deterministic(&artifact, &source).is_ok());

    // A leaf the verifier recomputes differently.
    let mut bad_leaf = artifact.clone();
    bad_leaf.material.leaves[3].io_digest[0] ^= 0x40;
    assert_eq!(
        verify_deterministic(&bad_leaf, &source).err(),
        Some(VerifierError::LeafMismatch)
    );

    // A receipt whose parent claim is not the one the fold gives.
    let mut bad_receipt = artifact.clone();
    bad_receipt.material.receipts[0].parent_claim[1] ^= 1;
    assert_eq!(
        verify_deterministic(&bad_receipt, &source).err(),
        Some(VerifierError::ReceiptParent)
    );

    // A receipt with the wrong lane's basis annotation.
    let mut bad_basis = artifact.clone();
    bad_basis.material.receipts[0].basis = binary_jolt_guan::SecurityBasis::ExactBookkeeping;
    assert_eq!(
        verify_deterministic(&bad_basis, &source).err(),
        Some(VerifierError::BasisMismatch)
    );

    // The public digest itself.
    let mut bad_digest = artifact.clone();
    bad_digest.public_digest[0] ^= 1;
    assert_eq!(
        verify_deterministic(&bad_digest, &source).err(),
        Some(VerifierError::DigestMismatch)
    );

    // The frontier's claim.
    let mut bad_frontier = artifact.clone();
    bad_frontier.material.frontier[0].claim[0] ^= 1;
    assert_eq!(
        verify_deterministic(&bad_frontier, &source).err(),
        Some(VerifierError::FrontierMismatch)
    );

    // A source that disagrees with the chain's seed.
    let other_source = SeededDigestSource::new([88u8; DIGEST_BYTES]);
    assert_eq!(
        verify_deterministic(&artifact, &other_source).err(),
        Some(VerifierError::LeafMismatch)
    );
}

#[test]
fn the_codec_round_trips_and_the_leak_scan_passes() {
    let source = SeededDigestSource::new([99u8; DIGEST_BYTES]);
    let mut chain = StreamingIvc::new(b"codec", canary_from_seed(7), None);
    for step in 0..9 {
        let _ = chain
            .push(stream_input(&source, step, 64, 0x400 + step))
            .unwrap();
    }
    let artifact = chain.finish_rooted().unwrap();
    let guard = HostLeakGuard::new(canary_from_seed(7));
    let bytes = encode_artifact(&artifact, &guard).unwrap();
    // The honest artifact carries no host material: the canary scan
    // passes, and the bytes decode back to the same artifact.
    assert!(guard.scan(&bytes).is_ok());
    let decoded = decode_artifact(&bytes).unwrap();
    assert_eq!(decoded, artifact);
    assert!(verify_streaming(&decoded).is_ok());
}
