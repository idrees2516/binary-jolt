// keep: (c) The schedule's planning arithmetic against the peak model.
// keep: (c) The scheduled queue round trip, single family and mixed.
// keep: (e) A schedule receipt another plan does not verify.
#![cfg(feature = "stream-sumcheck")]
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_flock::queue::{Family, PortCall, PortCallQueue};
use binary_jolt_flock::stream::{
    peak_model, plan_batches, prove_scheduled, verify_scheduled, BatchBudget,
};
use binary_jolt_flock::TestChallenger;

/// A tiny deterministic generator.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 ^ self.0 >> 31
    }

    fn words(&mut self, count: usize) -> Vec<u32> {
        (0..count).map(|_| self.next() as u32).collect()
    }
}

fn queue_of(family: Family, count: usize) -> PortCallQueue {
    let mut rng = Rng(0x5eed_1eaf);
    let mut queue = PortCallQueue::new();
    for _ in 0..count {
        queue.push(match family {
            Family::Sha256Compression => PortCall::Sha256 {
                cv: rng.words(8).try_into().unwrap(),
                block: rng.words(16).try_into().unwrap(),
            },
            Family::KeccakF1600 => PortCall::KeccakF1600 {
                state: std::array::from_fn(|_| rng.next()),
            },
            Family::MerkleStep => PortCall::MerkleStep {
                left: rng.words(8).try_into().unwrap(),
                right: rng.words(8).try_into().unwrap(),
            },
        });
    }
    queue
}

// keep: (a) The peak model is monotone in the batch dimension and the
// planner caps batches inside the budget.
#[test]
fn the_plan_respects_the_budget() {
    for family in Family::ALL {
        let net = family.netlist();
        let budget = BatchBudget::new(peak_model(net, 2));
        let cap = budget.max_log_for(net);
        assert_eq!(cap, 2, "{family:?}'s budget admits log 2 exactly");
        assert!(peak_model(net, cap + 1) > budget.bytes);

        // Five calls under a log-2 cap: one full batch and one ragged batch.
        let batches = plan_batches(net, 5, &budget);
        assert_eq!(
            batches,
            vec![
                binary_jolt_flock::stream::ScheduledBatch { log: 2, calls: 4 },
                binary_jolt_flock::stream::ScheduledBatch { log: 0, calls: 1 },
            ],
            "{family:?}'s five calls split four and one"
        );

        // Nine calls under a log-2 cap: two full batches and one ragged.
        let batches = plan_batches(net, 9, &budget);
        assert_eq!(batches.iter().map(|batch| batch.calls).sum::<usize>(), 9);
        assert!(batches
            .iter()
            .all(|batch| peak_model(net, batch.log) <= budget.bytes));

        // The model is monotone in the batch dimension.
        for log in 1..5 {
            assert!(peak_model(net, log + 1) > peak_model(net, log));
        }
    }
}

// keep: (a) A scheduled queue round trips: every batch verifies and the
// batches cover the calls.
#[test]
fn scheduled_queue_round_trips() {
    for family in Family::ALL {
        let queue = queue_of(family, 5);
        let net = family.netlist();
        let budget = BatchBudget::new(peak_model(net, 1));
        let mut prover = TestChallenger::new();
        let receipt = prove_scheduled(&mut prover, &queue, &budget).unwrap();
        assert_eq!(receipt.families.len(), 1);
        assert_eq!(
            receipt.families[0]
                .batches
                .iter()
                .map(|batch| batch.calls)
                .sum::<usize>(),
            5,
            "the batches cover {family:?}'s calls"
        );
        let mut verifier = TestChallenger::new();
        let openings = verify_scheduled(&mut verifier, &receipt).unwrap();
        assert_eq!(openings.len(), receipt.families[0].batches.len());
    }
}

// keep: (a) A mixed scheduled queue: every family's batches verify.
#[test]
fn mixed_scheduled_queue_round_trips() {
    let mut queue = queue_of(Family::Sha256Compression, 3);
    let keccak = queue_of(Family::KeccakF1600, 2);
    for call in keccak.keccak_calls() {
        queue.push(PortCall::KeccakF1600 { state: call.state });
    }
    let merkle = queue_of(Family::MerkleStep, 2);
    for call in merkle.merkle_calls() {
        queue.push(PortCall::MerkleStep {
            left: call.left,
            right: call.right,
        });
    }
    // A budget every family's fixed material fits: the Keccak family's own
    // is the binding one, and a budget without it schedules nothing.
    let budget = BatchBudget::new(peak_model(Family::KeccakF1600.netlist(), 1));
    let mut prover = TestChallenger::new();
    let receipt = prove_scheduled(&mut prover, &queue, &budget).unwrap();
    assert_eq!(receipt.families.len(), 3);
    let mut verifier = TestChallenger::new();
    let openings = verify_scheduled(&mut verifier, &receipt).unwrap();
    assert_eq!(
        openings.len(),
        receipt
            .families
            .iter()
            .map(|segment| segment.batches.len())
            .sum::<usize>()
    );
}

// keep: (e) A budget that admits no batch is an error, not a degradation:
// the Keccak family's fixed claims material exceeds a tight budget at any
// batch dimension.
#[test]
fn infeasible_budgets_are_errors() {
    let queue = queue_of(Family::KeccakF1600, 2);
    let net = Family::KeccakF1600.netlist();
    assert!(peak_model(net, 0) > 32 * 1024 * 1024);
    assert_eq!(
        plan_batches(net, 2, &BatchBudget::new(32 * 1024 * 1024)),
        Vec::new()
    );
    let mut prover = TestChallenger::new();
    assert!(matches!(
        prove_scheduled(&mut prover, &queue, &BatchBudget::new(32 * 1024 * 1024)),
        Err(binary_jolt_flock::ProveError::Budget)
    ));

    // The SHA-256 family's own fixed material fits, so a tight budget only
    // shrinks its batches.
    let sha_queue = queue_of(Family::Sha256Compression, 3);
    let sha_net = Family::Sha256Compression.netlist();
    let tight = BatchBudget::new(peak_model(sha_net, 1));
    let batches = plan_batches(sha_net, 3, &tight);
    assert_eq!(batches.len(), 2, "log-1 cap: two and one");
    let mut other = TestChallenger::new();
    let _receipt = prove_scheduled(&mut other, &sha_queue, &tight).unwrap();
}

// keep: (e) A receipt's batches do not verify in another order.
#[test]
fn receipts_do_not_verify_reordered() {
    let queue = queue_of(Family::Sha256Compression, 5);
    let net = Family::Sha256Compression.netlist();
    let budget = BatchBudget::new(peak_model(net, 1));
    let mut prover = TestChallenger::new();
    let receipt = prove_scheduled(&mut prover, &queue, &budget).unwrap();

    // Reorder the batches: the transcript's challenges no longer match.
    let mut reordered = receipt.clone();
    let mut segment = reordered.families[0].clone();
    segment.batches.reverse();
    segment.proofs.reverse();
    reordered.families[0] = segment;
    let mut verifier = TestChallenger::new();
    assert!(verify_scheduled(&mut verifier, &reordered).is_err());

    // Drop a batch from both lists: the schedule is one sequential
    // transcript — every batch's challenges are conditioned on the batches
    // before it, so a truncated receipt cannot verify either, the same
    // property that makes reordering fail. Standalone batch verification is
    // the IVC lane's localized-challenge discipline, not this schedule's.
    let mut short = receipt;
    let mut segment = short.families.pop().unwrap();
    let _ = segment.proofs.pop();
    let _ = segment.batches.pop();
    short.families.push(segment);
    let mut other_verifier = TestChallenger::new();
    assert!(verify_scheduled(&mut other_verifier, &short).is_err());
}
