// keep: (c) The eq tensor and the multilinear evader against direct evaluation.
// keep: (a) The honest ladder round trip: the folded claim matches the final
// keep: word's weighted value, and the verifier accepts.
// keep: (e) Tampered round messages rejected by the verifier's claim chain.
// keep: (e) A pretender's tampered answers detected at the final word check.
// keep: (c) The budget: the paper's reference `m` — five samples at
// keep: `M = |F|`, two with a known MCA error — and the grinding targets.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_beep::budget::{
    deep_error_bits, grinding_target, least_deep_samples, level_list_bound, LadderBudget,
    LevelParams,
};
use binary_jolt_beep::evader::{eq_table, mle_at};
use binary_jolt_beep::round::{folded_answer, round_value, BeepLevel, Challenger};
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

/// The ladder budget the tests use, at the reference slack and target.
fn budget(log_words: usize) -> LadderBudget {
    LadderBudget::new(log_words, 1, 0.001, 128.0).expect("reference budget")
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

/// One round's challenges: the DEEP points, the fold challenge and the
/// batching coefficients, read from a challenge log in protocol order.
struct RoundDraws {
    points: Vec<Vec<F128>>,
    r: F128,
    zetas: Vec<F128>,
}

/// The draws of every round of a ladder, from the prover's logged
/// challenges.
fn draw_rounds(log: &[F128], log_words: usize, budget: &LadderBudget) -> Vec<RoundDraws> {
    let mut cursor = 0;
    let mut rounds = Vec::with_capacity(log_words);
    for j in 0..log_words {
        let remaining = log_words - j;
        let m = budget.samples_for(remaining);
        let mut points = Vec::with_capacity(m);
        for _ in 0..m {
            let mut point = Vec::with_capacity(remaining - 1);
            for _ in 0..remaining - 1 {
                point.push(log[cursor]);
                cursor += 1;
            }
            points.push(point);
        }
        let r = log[cursor];
        cursor += 1;
        let zetas: Vec<F128> = (0..m)
            .map(|_| {
                let z = log[cursor];
                cursor += 1;
                z
            })
            .collect();
        rounds.push(RoundDraws { points, r, zetas });
    }
    assert_eq!(
        cursor,
        log.len(),
        "the log is exactly the ladder's challenges"
    );
    rounds
}

/// `eq(z)[q]` for the point's coordinates.
fn eq_at(z: &[F128], q: usize) -> F128 {
    let mut weight = F128::from_raw(1);
    for (j, &z) in z.iter().enumerate() {
        weight *= if (q >> j) & 1 == 1 {
            z
        } else {
            F128::from_raw(1) + z
        };
    }
    weight
}

/// The final weight of the ladder, replayed from the drawn rounds: the
/// weight's own folds with the DEEP weights absorbed, the prover's
/// `W' = W_0 + r (W_0 + W_1) + sum_i zeta_i eq(z_i)` chain.
fn replay_final_weight(point: &[F128], weight: &[F128], draws: &[RoundDraws]) -> F128 {
    let mut w = weight.to_vec();
    for draw in draws {
        let half = w.len() / 2;
        for q in 0..half {
            let w0 = w[2 * q];
            let w1 = w[2 * q + 1];
            let mut folded = w0 + draw.r * (w0 + w1);
            for (i, z) in draw.points.iter().enumerate() {
                folded += draw.zetas[i] * eq_at(z, q);
            }
            w[q] = folded;
        }
        w.truncate(half);
    }
    w[0]
}

#[test]
fn eq_tensor_matches_vertex_weights() {
    let mut rng = Rng(0xb_ee_b);
    let point = rng.point(5);
    let table = eq_table(&point, 5);
    for q in 0..32 {
        assert_eq!(table[q], eq_at(&point, q));
    }
    let table_words = rng.table(5);
    let claim = mle_at(&table_words, &point);
    let direct: F128 = (0..32)
        .map(|q| table[q] * table_words[q])
        .fold(F128::from_raw(0), |a, b| a + b);
    assert_eq!(claim, direct);
}

#[test]
fn honest_ladder_round_trip() {
    let log_words = 8;
    let mut rng = Rng(0xc_0f_ee);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let budget = budget(log_words);

    // A recorder proves, so the rounds' draws can be replayed.
    let mut recorder = Recorder::new();
    let proof =
        BeepLevel::prove(&mut recorder, &table, &point, value, &budget).expect("honest prove");

    // The DEEP answers of the first round are the halves' true extensions.
    let draws = draw_rounds(&recorder.log, log_words, &budget);
    let half = table.len() / 2;
    let even: Vec<F128> = (0..half).map(|q| table[2 * q]).collect();
    let odd: Vec<F128> = (0..half).map(|q| table[2 * q + 1]).collect();
    for (i, point) in draws[0].points.iter().enumerate() {
        assert_eq!(mle_at(&even, point), proof.rounds[0].answers[2 * i]);
        assert_eq!(mle_at(&odd, point), proof.rounds[0].answers[2 * i + 1]);
    }

    // The verifier folds the claim chain and accepts.
    let mut verifier = TestChallenger::new();
    let final_word =
        BeepLevel::verify(&mut verifier, &point, value, &proof, &budget).expect("verify");

    // The final soundness check: the folded word under the replayed weight.
    let initial_weight = eq_table(&point, log_words);
    let weight = replay_final_weight(&point, &initial_weight, &draws);
    assert_eq!(final_word.claim, final_word.word * weight);
}

#[test]
fn tampered_round_message_rejected() {
    let log_words = 6;
    let mut rng = Rng(0xd_ea_d);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let budget = budget(log_words);
    let mut challenger = TestChallenger::new();
    let mut proof =
        BeepLevel::prove(&mut challenger, &table, &point, value, &budget).expect("honest prove");
    proof.rounds[2].message[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(BeepLevel::verify(&mut verifier, &point, value, &proof, &budget).is_err());
}

#[test]
fn pretender_answers_detected_at_the_final_word() {
    let log_words = 6;
    let mut rng = Rng(0xf_ee_d);
    let table = rng.table(log_words);
    let point = rng.point(log_words);
    let value = mle_at(&table, &point);
    let budget = budget(log_words);
    let mut recorder = Recorder::new();
    let mut proof =
        BeepLevel::prove(&mut recorder, &table, &point, value, &budget).expect("honest prove");
    let draws = draw_rounds(&recorder.log, log_words, &budget);

    // A pretender: one DEEP answer of the third round is wrong, and the
    // final claim is recomputed so the verifier's chain still folds — the
    // tampering can only surface at the final word check, exactly the
    // scenario Theorem 3.4 bounds.
    proof.rounds[2].answers[0] += F128::from_raw(1);
    let mut claim = value;
    for (j, draw) in draws.iter().enumerate() {
        let h = round_value(claim, proof.rounds[j].message, draw.r);
        let folded: F128 = draw
            .zetas
            .iter()
            .zip(proof.rounds[j].answers.chunks(2))
            .map(|(&zeta, pair)| zeta * folded_answer(pair[0], pair[1], draw.r))
            .fold(F128::from_raw(0), |acc, term| acc + term);
        claim = h + folded;
    }
    proof.final_word.claim = claim;

    // The verifier's chain folds — the tampered answer carries through.
    let mut verifier = TestChallenger::new();
    let final_word =
        BeepLevel::verify(&mut verifier, &point, value, &proof, &budget).expect("verify");

    // But the final word check catches the pretender: the folded word does
    // not satisfy the claim under the true weight.
    let initial_weight = eq_table(&point, log_words);
    let weight = replay_final_weight(&point, &initial_weight, &draws);
    assert_ne!(final_word.claim, final_word.word * weight);
}

#[test]
fn budget_matches_the_paper_reference() {
    // The paper's reference parameters: `2^20` words at rate `1/2`, slack
    // `eta = 0.001`, `M = |F|`, target 128 bits over `GF(2^128)`.
    let params = LevelParams {
        log_words: 20,
        inv_log_rate: 1,
    };
    let bound = level_list_bound(params, 0.001);
    // The list size at the Johnson radius with slack `0.001` of a rate-`1/2`
    // code is `floor(1/(2 eta sqrt(rho))) = 707`.
    assert_eq!(bound.list, 707);
    let m = least_deep_samples(params, 0.001, 128.0, 128.0, 8).expect("reachable within the cap");
    assert_eq!(m, 5, "the paper's reference m is 4-5 when M = |F|");
    let t = bound.pretenders + 1;
    // At the least threshold the fifth sample clears 128 bits and the
    // fourth does not: the reference's own numbers under its packed
    // domain are 232.8 and 109.1, the plain table's are these.
    let five = deep_error_bits(&bound, 128.0, 19, 5, t);
    let four = deep_error_bits(&bound, 128.0, 19, 4, t);
    assert!(five <= -128.0, "five samples leave {five} bits");
    assert!(four > -128.0, "four samples leave {four} bits");
    assert!((five - four).abs() < 124.0);

    // With an MCA error known — the paper's `M = epsilon_MCA |F|`, at the
    // DKT-style error's magnitude — two samples suffice.
    let m_mca = least_deep_samples(params, 0.001, 20.0, 128.0, 8).expect("reachable");
    assert_eq!(
        m_mca, 2,
        "the paper's reference m is 2 with a known MCA error"
    );
}

#[test]
fn grinding_targets_cover_their_numerators() {
    for numerator in [2usize, 34, 741, 707, 100_000, 1 << 20] {
        let target = grinding_target(numerator);
        assert!(numerator as u64 * target as u64 <= u64::MAX);
        // The threshold's pass probability times the error stays below
        // `2^-128`: `target / 2^64 * numerator / |F| <= 2^-128` over the
        // 128-bit field.
        let bits = (numerator as f64).log2() + (target as f64).log2() - 64.0 - 128.0;
        assert!(bits <= 0.0, "numerator {numerator} leaks {bits} bits");
    }
}

#[test]
fn ladder_budget_keeps_every_level_at_target() {
    let budget = LadderBudget::new(20, 1, 0.001, 128.0).expect("budget");
    assert_eq!(budget.levels.len(), 19);
    for (params, bound, selection) in &budget.levels {
        let bits = deep_error_bits(
            bound,
            128.0,
            params.message_variables(),
            selection.samples,
            selection.threshold,
        );
        assert!(
            bits <= -128.0,
            "level of {} words at m = {} has {bits} bits",
            params.words(),
            selection.samples
        );
        assert!(selection.threshold >= bound.pretenders + 1);
    }
    // The coarsest level reaches the target at the least threshold, and the
    // selection stays within the reference's grinding cap.
    let (_, bound, selection) = budget.levels[0];
    assert!(selection.threshold >= bound.pretenders + 1);
    assert!(selection.grinding <= 40);
    assert!(selection.samples >= 2 && selection.samples <= 5);
    // Every level's grind numerators have thresholds that cover them.
    for numerators in budget.grind_numerators(45) {
        for numerator in numerators {
            let target = grinding_target(numerator);
            assert!(numerator as u64 * target as u64 <= u64::MAX);
        }
    }
}
