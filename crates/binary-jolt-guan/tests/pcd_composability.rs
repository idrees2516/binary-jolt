//! The proof-carrying-data composition: frontier messages verify
//! standalone, one chain adopts another's completed segment and continues
//! behind it, and tampering anywhere the composition carries is caught.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_guan::{
    canary_from_seed, fold_challenge, fold_claim, leaf_claim, verify_deterministic, verify_message,
    verify_streaming, DeterministicIvc, FoldReceipt, FrontierEntry, MergePolicy, PcdMessage,
    ProveError, SecurityBasis, SeededDigestSource, Segment, StepSource as _, StepStatement,
    StreamingInput, StreamingIvc, DIGEST_BYTES,
};

/// A hand-built message of `count` leaves starting at step `start`: the
/// material a chain's frontier would carry, assembled directly from the
/// fold algebra so the adoption tests need no donor chain.
fn hand_message(source: &SeededDigestSource, start: u64, count: u64) -> PcdMessage {
    let lane = binary_jolt_guan::WitnessLane::Deterministic;
    let mut frontier: Vec<FrontierEntry> = Vec::new();
    let mut receipts = Vec::new();
    let mut scheduler = binary_jolt_guan::IntervalScheduler::resume(start);
    for covered in start..start + count {
        let statement = source.statement_at(covered);
        let claim = leaf_claim(lane, &statement);
        frontier.push(FrontierEntry {
            segment: Segment {
                start: covered,
                end: covered + 1,
                height: 0,
            },
            claim,
        });
        for event in scheduler.push_leaf() {
            let right = frontier.pop().unwrap();
            let left = frontier.pop().unwrap();
            let challenge = fold_challenge(&event.left, &left.claim, &event.right, &right.claim);
            let parent_claim = fold_claim(&left.claim, &right.claim, &challenge);
            receipts.push(FoldReceipt {
                height: event.parent.height,
                left_start: event.left.start,
                left_end: event.left.end,
                left_claim: left.claim,
                right_start: event.right.start,
                right_end: event.right.end,
                right_claim: right.claim,
                challenge,
                parent_claim,
                basis: SecurityBasis::FiatShamirRom,
            });
            frontier.push(FrontierEntry {
                segment: event.parent,
                claim: parent_claim,
            });
        }
    }
    assert_eq!(frontier.len(), 1, "a power-of-two count folds to one root");
    PcdMessage {
        lane,
        policy: MergePolicy::Eager,
        origin: start,
        leaves: (start..start + count)
            .map(|step| source.statement_at(step))
            .collect(),
        receipts,
        admissions: Vec::new(),
        frontier,
    }
}

#[test]
fn a_frontier_message_verifies_standalone() {
    let source = SeededDigestSource::new([12u8; DIGEST_BYTES]);
    let mut chain = DeterministicIvc::new(b"pcd", source.seed(), canary_from_seed(8));
    for _ in 0..6 {
        let _ = chain.push(&source).unwrap();
    }
    // 6 = 0b110: the frontier holds [0, 4) and [4, 6).
    assert_eq!(chain.frontier().len(), 2);
    let message = chain.message_of(0).unwrap();
    assert_eq!(message.frontier[0].segment.start, 0);
    assert_eq!(message.frontier[0].segment.end, 4);
    let claim = verify_message(&message, Some(&source)).unwrap();
    assert_eq!(claim, chain.frontier()[0].claim);
    // A wrong source does not verify the message's statements.
    let other = SeededDigestSource::new([13u8; DIGEST_BYTES]);
    assert_eq!(
        verify_message(&message, Some(&other)).err(),
        Some(binary_jolt_guan::VerifierError::LeafMismatch)
    );
}

#[test]
fn a_fresh_chain_adopts_and_continues_behind_the_message() {
    let source = SeededDigestSource::new([14u8; DIGEST_BYTES]);
    // Chain A computes the first four steps and exports its completed
    // segment.
    let mut a = DeterministicIvc::new(b"chain-a", source.seed(), canary_from_seed(9));
    for _ in 0..4 {
        let _ = a.push(&source).unwrap();
    }
    let message = a.message_of(0).unwrap();

    // Chain B adopts the message as its prefix and continues.
    let mut b = DeterministicIvc::new(b"chain-b", source.seed(), canary_from_seed(10));
    let _ = b.adopt(&message).unwrap();
    assert_eq!(b.steps(), 4);
    for _ in 4..10 {
        let _ = b.push(&source).unwrap();
    }
    let artifact = b.finish_rooted().unwrap();
    assert_eq!(artifact.material.frontier[0].segment.end, 10);
    // The artifact carries the admission, and the whole chain verifies
    // against the global source: the embedded statements recompute.
    assert_eq!(artifact.material.admissions.len(), 1);
    let _ = verify_deterministic(&artifact, &source).unwrap();
}

#[test]
fn adoption_rejects_gaps_lanes_and_unverified_messages() {
    let source = SeededDigestSource::new([15u8; DIGEST_BYTES]);
    let mut chain = DeterministicIvc::new(b"adopt-guards", source.seed(), canary_from_seed(11));

    // A message that does not continue the chain: a gap.
    let gap = hand_message(&source, 3, 2);
    assert_eq!(chain.adopt(&gap).err(), Some(ProveError::BadAdmission));

    // A message of the other lane.
    let mut stray_lane = hand_message(&source, 0, 2);
    stray_lane.lane = binary_jolt_guan::WitnessLane::Streaming;
    assert_eq!(
        chain.adopt(&stray_lane).err(),
        Some(ProveError::LaneMismatch)
    );

    // A message whose receipts do not verify.
    let mut tampered = hand_message(&source, 0, 2);
    tampered.receipts[0].parent_claim[0] ^= 1;
    assert_eq!(chain.adopt(&tampered).err(), Some(ProveError::BadAdmission));

    // The chain is untouched by the refusals.
    assert_eq!(chain.steps(), 0);
}

#[test]
fn a_mid_chain_export_renumbers_its_admissions() {
    let source = SeededDigestSource::new([16u8; DIGEST_BYTES]);
    // One own leaf, then an adopted segment [1, 3), then two own leaves
    // that fold the adopted side into [1, 5): the export of that entry
    // carries an admission mid-stream.
    let mut chain = DeterministicIvc::new(b"mid-chain", source.seed(), canary_from_seed(12));
    let _ = chain.push(&source).unwrap();
    let message = hand_message(&source, 1, 2);
    let _ = chain.adopt(&message).unwrap();
    let _ = chain.push(&source).unwrap();
    let _ = chain.push(&source).unwrap();
    // Frontier: [0, 1) beside [1, 5).
    assert_eq!(chain.frontier().len(), 2);
    assert_eq!(chain.frontier()[1].segment.end, 5);
    let export = chain.message_of(1).unwrap();
    // The exported message's own leaves are the last two steps, and the
    // admission stands first in the message's frame.
    assert_eq!(export.leaves.len(), 2);
    assert_eq!(export.leaves[0].step, 3);
    assert_eq!(export.admissions.len(), 1);
    assert_eq!(export.admissions[0].preceding_leaves, 0);
    let claim = verify_message(&export, Some(&source)).unwrap();
    assert_eq!(claim, chain.frontier()[1].claim);
}

#[test]
fn adoption_nests_three_chains_deep() {
    let source = SeededDigestSource::new([17u8; DIGEST_BYTES]);
    // A computes [0, 4); B adopts it and continues to [0, 8); C adopts
    // B's result and continues to [0, 12): the artifact nests two
    // admissions deep.
    let mut a = DeterministicIvc::new(b"nest-a", source.seed(), canary_from_seed(13));
    for _ in 0..4 {
        let _ = a.push(&source).unwrap();
    }
    let from_a = a.message_of(0).unwrap();

    let mut b = DeterministicIvc::new(b"nest-b", source.seed(), canary_from_seed(14));
    let _ = b.adopt(&from_a).unwrap();
    for _ in 4..8 {
        let _ = b.push(&source).unwrap();
    }
    let from_b = b.message_of(0).unwrap();
    assert_eq!(from_b.admissions.len(), 1);

    let mut c = DeterministicIvc::new(b"nest-c", source.seed(), canary_from_seed(15));
    let _ = c.adopt(&from_b).unwrap();
    for _ in 8..12 {
        let _ = c.push(&source).unwrap();
    }
    let artifact = c.finish_rooted().unwrap();
    assert_eq!(artifact.material.admissions.len(), 1);
    assert_eq!(artifact.material.admissions[0].material.admissions.len(), 1);
    let _ = verify_deterministic(&artifact, &source).unwrap();

    // Tampering the innermost embedded leaf is caught by the recompute.
    let mut tampered = artifact.clone();
    tampered.material.admissions[0].material.leaves[1].io_digest[0] ^= 0x20;
    assert_eq!(
        verify_deterministic(&tampered, &source).err(),
        Some(binary_jolt_guan::VerifierError::LeafMismatch)
    );
}

#[test]
fn the_streaming_lane_composes_too() {
    let source = SeededDigestSource::new([18u8; DIGEST_BYTES]);
    let statement = |step: u64| StepStatement {
        step,
        io_digest: source.statement_at(step).io_digest,
    };
    // A's message of two steps, hand-built on the streaming lane.
    let lane = binary_jolt_guan::WitnessLane::Streaming;
    let leaves = vec![statement(0), statement(1)];
    let left_claim = leaf_claim(lane, &leaves[0]);
    let right_claim = leaf_claim(lane, &leaves[1]);
    let left_seg = Segment {
        start: 0,
        end: 1,
        height: 0,
    };
    let right_seg = Segment {
        start: 1,
        end: 2,
        height: 0,
    };
    let challenge = fold_challenge(&left_seg, &left_claim, &right_seg, &right_claim);
    let parent_claim = fold_claim(&left_claim, &right_claim, &challenge);
    let message = PcdMessage {
        lane,
        policy: MergePolicy::Eager,
        origin: 0,
        leaves,
        receipts: vec![FoldReceipt {
            height: 1,
            left_start: left_seg.start,
            left_end: left_seg.end,
            left_claim,
            right_start: right_seg.start,
            right_end: right_seg.end,
            right_claim,
            challenge,
            parent_claim,
            basis: SecurityBasis::FiatShamirRom,
        }],
        admissions: Vec::new(),
        frontier: vec![FrontierEntry {
            segment: Segment {
                start: 0,
                end: 2,
                height: 1,
            },
            claim: parent_claim,
        }],
    };
    let mut chain = StreamingIvc::new(b"stream-compose", canary_from_seed(16), None);
    let _ = chain.adopt(&message).unwrap();
    for step in 2..5 {
        let _ = chain
            .push(StreamingInput {
                statement: statement(step),
                witness: vec![step as u8; 16],
            })
            .unwrap();
    }
    let artifact = chain.finish_rooted().unwrap();
    let _ = verify_streaming(&artifact).unwrap();
}
