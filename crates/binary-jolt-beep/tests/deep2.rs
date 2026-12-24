// keep: (a) The honest ladder round trip in the pinned order: the folded
// keep: claim matches the final word's weighted value, and the verifier
// keep: accepts.
// keep: (c) The transcript economy: the ladder draws only the stages'
// keep: points, one boundary squeeze per stage and one fold challenge per
// keep: round — and the prover sends `m (r + 1)` DEEP values per stage,
// keep: the count the BEEP update states.
// keep: (e) Tampered round polynomials, round answers and initial answers
// keep: rejected by the verifier's chains.
// keep: (c) The link's zero-coordinate branch through the honest path: a
// keep: zeroing challenger round trip.
// keep: (e) The plan's shape checks, and the profile-driven ladder.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_beep::deep2::{deep_evals, Deep2Ladder};
use binary_jolt_beep::evader::{eq_table, mle_at, vertex_weight};
use binary_jolt_beep::profiles::{Deep2Profile, Eta, EvaderChain, Regime, StagePlan};
use binary_jolt_beep::round::Challenger;
use binary_jolt_beep::F128;
use binary_jolt_sha256_gkr::sumcheck::test_challenger::TestChallenger;

/// A tiny deterministic generator for the table.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 ^ self.0 >> 31
    }

    fn word(&mut self) -> F128 {
        let low = self.next();
        let high = self.next();
        F128::from_raw(u128::from(high) << 64 | u128::from(low))
    }

    fn point(&mut self, vars: usize) -> Vec<F128> {
        (0..vars).map(|_| self.word()).collect()
    }

    fn table(&mut self, log_words: usize) -> Vec<F128> {
        (0..1 << log_words).map(|_| self.word()).collect()
    }
}

/// A challenger that logs every challenge it draws.
struct Recorder {
    inner: TestChallenger,
    log: Vec<F128>,
}

impl Recorder {
    fn new() -> Self {
        Self {
            inner: TestChallenger::new(),
            log: Vec::new(),
        }
    }
}

impl Challenger for Recorder {
    fn observe(&mut self, value: &F128) {
        self.inner.observe(value);
    }

    fn observe_bytes(&mut self, bytes: &[u8]) {
        self.inner.observe_bytes(bytes);
    }

    fn challenge(&mut self) -> F128 {
        let c = self.inner.challenge();
        self.log.push(c);
        c
    }
}

/// A challenger that zeroes every `every`-th draw: it forces the link's
/// zero-coordinate branch — the prover sending the second half's answer,
/// the verifier taking the first from the previous value — through the
/// honest path.
struct Zeroing {
    inner: TestChallenger,
    count: usize,
    every: usize,
}

impl Zeroing {
    fn new(every: usize) -> Self {
        Self {
            inner: TestChallenger::new(),
            count: 0,
            every,
        }
    }
}

impl Challenger for Zeroing {
    fn observe(&mut self, value: &F128) {
        self.inner.observe(value);
    }

    fn observe_bytes(&mut self, bytes: &[u8]) {
        self.inner.observe_bytes(bytes);
    }

    fn challenge(&mut self) -> F128 {
        self.count += 1;
        let c = self.inner.challenge();
        if self.count % self.every == 0 {
            F128::from_raw(0)
        } else {
            c
        }
    }
}

/// One stage's draws: the pinned points, the boundary squeeze and the
/// fold challenges, in the protocol's order.
struct StageDraws {
    points: Vec<Vec<F128>>,
    gammas: Option<Vec<F128>>,
    alphas: Vec<F128>,
}

/// The draws of every stage of a ladder, read from a challenge log in the
/// pinned order — which is itself the assertion that the ladder draws
/// nothing else.
fn draw_stages(log: &[F128], log_words: usize, plan: &[StagePlan]) -> Vec<StageDraws> {
    let mut cursor = 0;
    let mut draws = Vec::with_capacity(plan.len());
    let mut vars = log_words;
    let mut previous_samples: Option<usize> = None;
    for stage in plan {
        let points: Vec<Vec<F128>> = (0..stage.samples)
            .map(|_| {
                (0..vars)
                    .map(|_| {
                        let c = log[cursor];
                        cursor += 1;
                        c
                    })
                    .collect()
            })
            .collect();
        let gammas = previous_samples.map(|m| {
            (0..=m)
                .map(|_| {
                    let c = log[cursor];
                    cursor += 1;
                    c
                })
                .collect::<Vec<F128>>()
        });
        let alphas: Vec<F128> = (0..stage.folds)
            .map(|_| {
                let c = log[cursor];
                cursor += 1;
                c
            })
            .collect();
        previous_samples = Some(stage.samples);
        vars -= stage.folds;
        draws.push(StageDraws {
            points,
            gammas,
            alphas,
        });
    }
    assert_eq!(
        cursor,
        log.len(),
        "the log is exactly the ladder's challenges"
    );
    draws
}

/// The final weight of the ladder, replayed from the drawn stages: the
/// weight's own folds, with the boundary batchings absorbing the previous
/// stages' DEEP claims — `W' = gamma_0 W + sum_i gamma_i eq(z_i^(r))`.
fn replay_final_weight(
    point: &[F128],
    log_words: usize,
    plan: &[StagePlan],
    draws: &[StageDraws],
) -> F128 {
    let mut weight = eq_table(point, log_words);
    let mut previous: Option<(Vec<Vec<F128>>, usize)> = None;
    for (stage_draws, stage) in draws.iter().zip(plan) {
        if let Some((points, folds)) = previous.take() {
            let gammas = stage_draws.gammas.as_ref().unwrap();
            let tails: Vec<Vec<F128>> = points.iter().map(|p| p[folds..].to_vec()).collect();
            weight = (0..weight.len())
                .map(|q| {
                    let mut w = gammas[0] * weight[q];
                    for (i, tail) in tails.iter().enumerate() {
                        w += gammas[i + 1] * vertex_weight(tail, q);
                    }
                    w
                })
                .collect();
        }
        for alpha in &stage_draws.alphas {
            let half = weight.len() / 2;
            weight = (0..half)
                .map(|q| {
                    let w0 = weight[2 * q];
                    let w1 = weight[2 * q + 1];
                    w0 + *alpha * (w0 + w1)
                })
                .collect();
        }
        previous = Some((stage_draws.points.clone(), stage.folds));
    }
    weight[0]
}

/// A small two-stage plan: arity eight then arity eight, two points each.
fn plan() -> Vec<StagePlan> {
    vec![
        StagePlan {
            folds: 3,
            samples: 2,
        },
        StagePlan {
            folds: 3,
            samples: 2,
        },
    ]
}

#[test]
fn honest_round_trip_in_the_pinned_order() {
    let log_words = 6;
    let mut rng = Rng(0xc_0f_f_e_e);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let plan = plan();

    // A recorder proves, so the stages' draws can be replayed.
    let mut recorder = Recorder::new();
    let proof = Deep2Ladder::prove(&mut recorder, &table, &point, value, &plan).unwrap();

    // The verifier folds the claim chain, derives the links and accepts.
    let mut verifier = TestChallenger::new();
    let final_word = Deep2Ladder::verify(&mut verifier, &point, value, &proof, &plan).unwrap();

    // The final soundness check: the folded word under the replayed
    // weight, the boundary batchings included.
    let draws = draw_stages(&recorder.log, log_words, &plan);
    let weight = replay_final_weight(&point, log_words, &plan, &draws);
    assert_eq!(final_word.claim, final_word.word * weight);

    // The pinned points serve every round of a stage: the same point,
    // drawn once, answers the stage's sample round and all its folds.
    for stage_draws in &draws {
        assert!(stage_draws.points.len() == 2);
        assert_eq!(stage_draws.alphas.len(), 3);
    }
    // The boundary squeeze: one tuple of gammas per stage but the first.
    assert!(draws[0].gammas.is_none());
    assert!(draws[1].gammas.is_some());
}

#[test]
fn the_prover_sends_the_update_stated_count() {
    let log_words = 6;
    let mut rng = Rng(0x1_2_3_4_5_6);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let mut challenger = TestChallenger::new();
    let proof = Deep2Ladder::prove(&mut challenger, &table, &point, value, &plan()).unwrap();
    // `m (r + 1)` per stage: two points, three folds, two stages — 16.
    assert_eq!(deep_evals(&plan()), 16);
    let sent: usize = proof
        .stages
        .iter()
        .map(|s| s.initial.len() + s.rounds.iter().map(|r| r.answer.len()).sum::<usize>())
        .sum();
    assert_eq!(sent, 16);
    // A single arity-64 stage with one point: `m (log k + 1) = 7`.
    let once = vec![StagePlan {
        folds: 6,
        samples: 1,
    }];
    let mut challenger = TestChallenger::new();
    let proof = Deep2Ladder::prove(&mut challenger, &table, &point, value, &once).unwrap();
    assert_eq!(deep_evals(&once), 7);
    let sent: usize = proof
        .stages
        .iter()
        .map(|s| s.initial.len() + s.rounds.iter().map(|r| r.answer.len()).sum::<usize>())
        .sum();
    assert_eq!(sent, 7);
    let mut verifier = TestChallenger::new();
    assert!(Deep2Ladder::verify(&mut verifier, &point, value, &proof, &once).is_ok());
}

#[test]
fn tampered_round_message_rejected() {
    let log_words = 6;
    let mut rng = Rng(0xd_e_a_d_2);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let plan = plan();
    let mut challenger = TestChallenger::new();
    let mut proof = Deep2Ladder::prove(&mut challenger, &table, &point, value, &plan).unwrap();
    proof.stages[1].rounds[2].message[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(Deep2Ladder::verify(&mut verifier, &point, value, &proof, &plan).is_err());
}

#[test]
fn tampered_round_answer_rejected() {
    let log_words = 6;
    let mut rng = Rng(0xd_e_a_d_3);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let plan = plan();
    // A wrong half of the first stage's first round: the derived link
    // chain carries it into the second stage's boundary batching, and the
    // verifier's folded claim no longer matches the prover's.
    let mut challenger = TestChallenger::new();
    let mut proof = Deep2Ladder::prove(&mut challenger, &table, &point, value, &plan).unwrap();
    proof.stages[0].rounds[0].answer[1] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    let err = Deep2Ladder::verify(&mut verifier, &point, value, &proof, &plan).unwrap_err();
    assert!(
        err.contains("final claim"),
        "the tampering surfaces at the boundary-batched claim: {err}"
    );
    // The same wrong half in the last stage's last round: no boundary
    // follows it, so the final answers no longer match the folded rounds
    // or the word.
    let mut challenger = TestChallenger::new();
    let mut proof = Deep2Ladder::prove(&mut challenger, &table, &point, value, &plan).unwrap();
    proof.stages[1].rounds[2].answer[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    let err = Deep2Ladder::verify(&mut verifier, &point, value, &proof, &plan).unwrap_err();
    assert!(
        err.contains("final answers") || err.contains("final DEEP answer"),
        "the tampering surfaces at the final answers: {err}"
    );
}

#[test]
fn tampered_initial_answer_rejected() {
    let log_words = 6;
    let mut rng = Rng(0xd_e_a_d_4);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let plan = plan();
    let mut challenger = TestChallenger::new();
    let mut proof = Deep2Ladder::prove(&mut challenger, &table, &point, value, &plan).unwrap();
    // A wrong answer to a pinned point: the whole chain of the stage
    // shifts, and the final answers no longer equal the word.
    proof.stages[1].initial[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(Deep2Ladder::verify(&mut verifier, &point, value, &proof, &plan).is_err());
}

#[test]
fn zero_coordinates_take_the_second_halfs_answer() {
    let log_words = 6;
    let mut rng = Rng(0x2_e_0_a0);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let plan = plan();
    // Every third draw is zero: some consumed coordinates are zero, the
    // prover sends the second half's answers for them, and both sides
    // derive the same chains.
    let mut prover = Zeroing::new(3);
    let proof = Deep2Ladder::prove(&mut prover, &table, &point, value, &plan).unwrap();
    let mut verifier = Zeroing::new(3);
    let final_word = Deep2Ladder::verify(&mut verifier, &point, value, &proof, &plan).unwrap();
    // The honest invariant holds under the zeroing draws too.
    assert_eq!(final_word.answers.len(), 2);
    assert!(final_word.answers.iter().all(|a| *a == final_word.word));
}

#[test]
fn malformed_plans_are_rejected() {
    let log_words = 6;
    let mut rng = Rng(0xb_a_d_5);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let mut challenger = TestChallenger::new();
    // The folds do not cover the table.
    let short = vec![StagePlan {
        folds: 2,
        samples: 1,
    }];
    assert!(Deep2Ladder::prove(&mut challenger, &table, &point, value, &short).is_err());
    // A stage without points.
    let empty = vec![StagePlan {
        folds: 6,
        samples: 0,
    }];
    assert!(Deep2Ladder::prove(&mut challenger, &table, &point, value, &empty).is_err());
}

#[test]
fn the_profile_drives_the_ladder() {
    // The profile's stage plan runs the ladder end to end: the Johnson
    // regime's best split of a six-word ladder at the reference code.
    let log_words = 6;
    let regime = Regime::Johnson {
        eta: Eta::new("0.05").unwrap(),
    };
    let profile = Deep2Profile::select(
        &regime,
        EvaderChain::Multilinear,
        log_words,
        0,
        20,
        1,
        128.0,
    )
    .unwrap();
    assert_eq!(
        profile.stages.iter().map(|s| s.folds).sum::<usize>(),
        log_words
    );
    let mut rng = Rng(0x7_e_11);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let mut challenger = TestChallenger::new();
    let proof =
        Deep2Ladder::prove(&mut challenger, &table, &point, value, &profile.stages).unwrap();
    let mut verifier = TestChallenger::new();
    assert!(
        Deep2Ladder::verify(&mut verifier, &point, value, &proof, &profile.stages).is_ok(),
        "the selected plan proves and verifies"
    );
    assert_eq!(profile.evals, deep_evals(&profile.stages));
}
