// keep: (a) The BEEP v2 lane's benchmark: the pinned-order ladder at the
// keep: paper's regimes, measured on the four numbers per change — the
// keep: prover's and the verifier's time, the proof's size and the peak
// keep: RSS — at fixed table sizes, the plans the profiles select.
// keep: (c) The DEEP-evaluation counts the BEEP update states, printed
// keep: beside the timings: `m (log k + 1)` per stage.

#![expect(clippy::unwrap_used, reason = "a bench fails by panicking")]

use std::time::Instant;

use binary_jolt_beep::deep2::{deep_evals, Deep2Ladder, Deep2Proof};
use binary_jolt_beep::evader::mle_at;
use binary_jolt_beep::profiles::{Deep2Profile, Eta, EvaderChain, Regime, StagePlan};
use binary_jolt_beep::F128;
use binary_jolt_sha256_gkr::sumcheck::test_challenger::TestChallenger;

/// A tiny deterministic generator, the same one as the tests'.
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
}

/// The peak resident set of this process, in KiB.
fn peak_rss_kib() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| {
            status
                .lines()
                .find(|line| line.starts_with("VmHWM:"))
                .and_then(|line| line.split_whitespace().nth(1).and_then(|kb| kb.parse().ok()))
        })
        .unwrap_or(0)
}

/// One measured sample: the four numbers of the lane's contract.
struct Sample {
    label: String,
    log_words: usize,
    evals: usize,
    points: usize,
    prove_ms: f64,
    verify_ms: f64,
    proof_bytes: usize,
    peak_rss_kib: u64,
}

impl Sample {
    fn print(&self) {
        println!(
            "{:44} 2^{:2}  evals {:5}  points {:4}  prove {:8.1} ms  verify {:6.2} ms  proof {:7} B  peak {:5} MiB",
            self.label,
            self.log_words,
            self.evals,
            self.points,
            self.prove_ms,
            self.verify_ms,
            self.proof_bytes,
            self.peak_rss_kib / 1024
        );
    }

    fn json(&self) -> String {
        format!(
            "{{\"label\": {:?}, \"log_words\": {}, \"deep_evals\": {}, \"points\": {}, \
             \"prove_ms\": {:.3}, \"verify_ms\": {:.3}, \"proof_bytes\": {}, \
             \"peak_rss_kib\": {}}}",
            self.label,
            self.log_words,
            self.evals,
            self.points,
            self.prove_ms,
            self.verify_ms,
            self.proof_bytes,
            self.peak_rss_kib
        )
    }
}

/// The ladder's proof size: the records' vectors plus the message pair per
/// round and the final word's fields — the wire form's byte count.
fn proof_size(proof: &Deep2Proof) -> usize {
    let mut bytes = 0;
    for stage in &proof.stages {
        bytes += stage.initial.len() * 16;
        for round in &stage.rounds {
            bytes += round.answer.len() * 16 + 2 * 16;
        }
    }
    bytes + 2 * 16 + proof.final_word.answers.len() * 16
}

/// One sample: prove and verify the ladder over a random table at the
/// plan, and take the four numbers.
fn run(label: String, log_words: usize, plan: Vec<StagePlan>, warm: usize) -> Sample {
    let mut rng = Rng(0xbe_e_0d_2);
    let table: Vec<F128> = (0..1usize << log_words.min(24))
        .map(|_| rng.word())
        .collect();
    let point: Vec<F128> = (0..log_words).map(|_| rng.word()).collect();
    let value = mle_at(&table, &point);

    // Warm the honest path once, then time the measured run.
    for _ in 0..warm {
        let mut challenger = TestChallenger::new();
        let proof = Deep2Ladder::prove(&mut challenger, &table, &point, value, &plan).unwrap();
        let mut verifier = TestChallenger::new();
        assert!(Deep2Ladder::verify(&mut verifier, &point, value, &proof, &plan).is_ok());
    }

    let before_rss = peak_rss_kib();
    let start = Instant::now();
    let mut challenger = TestChallenger::new();
    let proof = Deep2Ladder::prove(&mut challenger, &table, &point, value, &plan).unwrap();
    let prove_ms = start.elapsed().as_secs_f64() * 1e3;
    let start = Instant::now();
    let mut verifier = TestChallenger::new();
    let final_word = Deep2Ladder::verify(&mut verifier, &point, value, &proof, &plan).unwrap();
    let verify_ms = start.elapsed().as_secs_f64() * 1e3;
    let peak = peak_rss_kib().max(before_rss);

    // The final soundness check the caller runs: over a single word the
    // chain's answers equal it.
    assert_eq!(final_word.answers.len(), plan.last().unwrap().samples);
    assert!(final_word.answers.iter().all(|a| *a == final_word.word));

    Sample {
        label,
        log_words,
        evals: deep_evals(&plan),
        points: plan.iter().map(|s| s.samples).sum(),
        prove_ms,
        verify_ms,
        proof_bytes: proof_size(&proof),
        peak_rss_kib: peak,
    }
}

fn main() {
    let sizes: Vec<usize> = std::env::args()
        .nth(1)
        .map(|arg| {
            arg.split(',')
                .filter_map(|piece| piece.parse().ok())
                .collect()
        })
        .unwrap_or_else(|| vec![12, 16, 18, 20]);

    let regimes: Vec<(&str, Regime, EvaderChain)> = vec![
        (
            "johnson/multilinear",
            Regime::Johnson {
                eta: Eta::new("0.05").unwrap(),
            },
            EvaderChain::Multilinear,
        ),
        (
            "johnson-mca/univariate",
            Regime::JohnsonMca {
                eta: Eta::new("0.05").unwrap(),
            },
            EvaderChain::Univariate,
        ),
        (
            "capacity/univariate",
            Regime::CapacityList {
                eta: Eta::new("0.05").unwrap(),
                log_list: 1000,
            },
            EvaderChain::Univariate,
        ),
        (
            "ligerito-strict/multilinear",
            Regime::UniqueStrict {
                eta: Eta::new("0.05").unwrap(),
            },
            EvaderChain::Multilinear,
        ),
    ];

    let mut samples = Vec::new();
    for log_words in &sizes {
        for (name, regime, chain) in &regimes {
            let profile = Deep2Profile::select(
                regime,
                *chain,
                *log_words,
                0,
                (*log_words).min(20),
                1,
                128.0,
            );
            let profile = match profile {
                Ok(profile) => profile,
                Err(reason) => {
                    println!(
                        "{:44} 2^{:2}  — the regime selects no plan at this size: {reason}",
                        name, log_words
                    );
                    continue;
                }
            };
            let label = format!(
                "{name} [{}]",
                profile
                    .stages
                    .iter()
                    .map(|s| format!("{}x{}", s.folds, s.samples))
                    .collect::<Vec<String>>()
                    .join("+")
            );
            let sample = run(label, *log_words, profile.stages, 1);
            sample.print();
            samples.push(sample);
        }
    }

    if let Ok(json_path) = std::env::var("BENCH_JSON") {
        let body = samples.iter().map(Sample::json).collect::<Vec<String>>().join(",\n");
        std::fs::write(
            &json_path,
            format!("{{\"samples\": [\n{body}\n], \"sizes\": {sizes:?}}}\n"),
        )
        .unwrap();
        println!("wrote {json_path}");
    }
}
