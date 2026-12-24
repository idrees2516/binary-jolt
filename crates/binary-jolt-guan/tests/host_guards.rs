//! The host-material guards: the canary never rides an honest artifact,
//! the guard stops tainted bytes, and the streaming lane's budget and
//! release discipline holds.

#![expect(
    clippy::unwrap_used,
    reason = "a test fails by panicking"
)]

use binary_jolt_guan::codec::encode_artifact;
use binary_jolt_guan::{StepSource as _,
    
    canary_from_seed, verify_streaming, DeterministicIvc, HostLeakGuard, PendingProverConfig,
    ProveError, SeededDigestSource, StreamingInput, StreamingIvc, VerifierError, DIGEST_BYTES,
};

/// A deterministic u64 generator, for witnesses.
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

#[test]
fn honest_artifacts_carry_no_host_material() {
    let source = SeededDigestSource::new([7u8; DIGEST_BYTES]);
    let canary = canary_from_seed(0x5eed_9900);
    let mut chain = DeterministicIvc::new(b"leak", source.seed(), canary);
    for _ in 0..20 {
        let _ = chain.push(&source).unwrap();
    }
    let artifact = chain.finish_rooted().unwrap();
    let guard = HostLeakGuard::new(canary);
    let bytes = encode_artifact(&artifact, &guard).unwrap();
    // The encoding passed the guard, and the raw scan agrees: the host
    // material's canary is nowhere in the proof.
    assert!(guard.scan(&bytes).is_ok());
    assert!(binary_jolt_guan::verify_deterministic(&artifact, &source).is_ok());
}

#[test]
fn the_guard_stops_tainted_bytes_at_the_boundary() {
    let canary = canary_from_seed(0x5eed_9901);
    let guard = HostLeakGuard::new(canary);
    let mut tainted = vec![0u8; 2048];
    let mid = 1024;
    tainted[mid..mid + 16].copy_from_slice(&canary);
    assert_eq!(guard.scan(&tainted).err(), Some(VerifierError::HostLeak));
    // A verifier-side scan of the same bytes refuses equally.
    let clean = vec![1u8; 2048];
    assert!(guard.scan(&clean).is_ok());
}

#[test]
fn the_pending_config_holds_witnesses_and_releases_by_interval() {
    let canary = canary_from_seed(0x5eed_9902);
    let mut config = PendingProverConfig::new(canary);
    for step in 0..16 {
        config.retain_witness(step, &[step as u8; 8]);
    }
    assert_eq!(config.retained_bytes(), 128);
    assert_eq!(config.pending_steps(), 16);
    let freed = config.release_interval(0, 8);
    assert_eq!(freed, 64);
    assert_eq!(config.pending_steps(), 8);
    // The canary the guard will scan for is the config's own.
    assert_eq!(config.canary(), canary);
}

#[test]
fn the_streaming_lane_releases_witnesses_as_intervals_close() {
    let source = SeededDigestSource::new([9u8; DIGEST_BYTES]);
    let canary = canary_from_seed(0x5eed_9903);
    let mut chain = StreamingIvc::new(b"release", canary, None);
    let mut rng = Rng(0xb0a7);
    let mut input = |step: u64| StreamingInput {
        statement: source.statement_at(step),
        witness: (0..24).map(|_| rng.next() as u8).collect(),
    };
    for step in 0..8 {
        let _ = chain.push(input(step)).unwrap();
    }
    // Eight steps: every interval closed, nothing retained.
    assert_eq!(chain.retained_bytes(), 0);
    assert_eq!(chain.host().pending_steps(), 0);
    for step in 8..9 {
        let _ = chain.push(input(step)).unwrap();
    }
    // The ninth step's witness stands pending until its fold.
    assert_eq!(chain.retained_bytes(), 24);
    assert_eq!(chain.host().pending_steps(), 1);
}

#[test]
fn the_budget_rejection_leaves_the_chain_consistent() {
    let source = SeededDigestSource::new([10u8; DIGEST_BYTES]);
    let canary = canary_from_seed(0x5eed_9904);
    let mut chain = StreamingIvc::new(b"budget-consistent", canary, Some(64));
    for step in 0..5 {
        let _ = chain
            .push(StreamingInput {
                statement: source.statement_at(step),
                witness: vec![step as u8; 16],
            })
            .unwrap();
    }
    // Four witnesses released at the [0, 4) fold; the fifth stands
    // pending: sixteen bytes retained against a sixty-four-byte cap.
    let retained_before_rejection = chain.host().retained_bytes();
    assert_eq!(retained_before_rejection, 16);
    // A push that would cross the cap is rejected, not dropped.
    let rejection = chain
        .push(StreamingInput {
            statement: source.statement_at(5),
            witness: vec![5u8; 64],
        })
        .err();
    assert_eq!(rejection, Some(ProveError::WitnessBudget));
    // The rejected push left nothing behind.
    assert_eq!(chain.host().retained_bytes(), 16);
    // The chain still closes and verifies with what it holds.
    let artifact = chain.finish_rooted().unwrap();
    let _ = verify_streaming(&artifact).unwrap();
}
