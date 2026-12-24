//! The queue backend's throughput and the memory-bounded schedule's residency.
//!
//! Two sections. First, the batch-Boolean backend behind the port-call
//! queues: one flat reduction per family — SHA-256 compressions,
//! Keccak-f[1600] permutations, Merkle steps — over a batch sweep, so the
//! per-call cost's amortization is the measurement: the calls per
//! prove-second rise as the batch dimension grows because the protocol's
//! per-run costs — the layer zero-checks' weight tables and the one final
//! sum-check — spread over the queue. Second, the memory-bounded schedule:
//! a queue far larger than one batch proves under a byte budget, its
//! residency measured beside the model's prediction, against the monolithic
//! run's own peak.
//!
//! Every timing is the median of an adaptive run count (a warmup, then
//! repetitions within a time budget, at least the minimum), with the
//! interquartile range, minimum and maximum beside it. The residency
//! readings are `VmHWM` from `/proc/self/status`, reset through
//! `/proc/self/clear_refs` before each repetition where the kernel allows;
//! the JSON carries whether the reset took. `--json PATH` writes the same
//! numbers machine-readably; `--quick` shrinks both sections for smoke
//! runs. The sweep's default stops where this host's memory sets the cap.
#![expect(clippy::print_stdout, reason = "an example reports its measurements")]
#![expect(clippy::too_many_lines, reason = "a benchmark harness reads long")]
#![expect(clippy::unwrap_used, reason = "a benchmark harness fails by panicking")]
#![expect(clippy::expect_used, reason = "a benchmark harness fails by panicking")]

use binary_jolt_flock::queue::{
    generate_queue_witness, prove_queue, verify_queue, Family, PortCall, PortCallQueue, QueueProof,
    QueueWitness,
};
use binary_jolt_flock::stream::{
    peak_model, plan_batches, prove_scheduled, verify_scheduled, BatchBudget, ScheduleReceipt,
};
use binary_jolt_flock::TestChallenger;
use std::fmt::Write as _;
use std::time::Instant;

/// Warmup runs before a timing measurement.
const WARMUP: usize = 1;
/// Fewest repetitions of a timing measurement.
const MIN_REPS: usize = 5;
/// Most repetitions of a timing measurement.
const MAX_REPS: usize = 25;
/// The time budget of one timing measurement, in seconds.
const BUDGET: f64 = 15.0;
/// Fewest repetitions of a streaming-section measurement, whose runs are the
/// long ones.
const MIN_STREAM_REPS: usize = 2;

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

    fn calls(&mut self, family: Family, count: usize) -> Vec<PortCall> {
        (0..count)
            .map(|_| match family {
                Family::Sha256Compression => PortCall::Sha256 {
                    cv: self.words(8).try_into().unwrap(),
                    block: self.words(16).try_into().unwrap(),
                },
                Family::KeccakF1600 => PortCall::KeccakF1600 {
                    state: std::array::from_fn(|_| self.next()),
                },
                Family::MerkleStep => PortCall::MerkleStep {
                    left: self.words(8).try_into().unwrap(),
                    right: self.words(8).try_into().unwrap(),
                },
            })
            .collect()
    }
}

/// The statistics of one timing measurement, in the unit of its samples.
struct Stats {
    reps: usize,
    median: f64,
    p25: f64,
    p75: f64,
    min: f64,
    max: f64,
}

fn stats(mut samples: Vec<f64>) -> Stats {
    samples.sort_by(|a, b| a.total_cmp(b));
    let at = |q: f64| {
        let n = samples.len();
        samples[((n - 1) as f64 * q).round() as usize]
    };
    Stats {
        reps: samples.len(),
        median: samples[samples.len() / 2],
        p25: at(0.25),
        p75: at(0.75),
        min: samples[0],
        max: samples[samples.len() - 1],
    }
}

fn reps_for(estimate_s: f64, budget: f64, min: usize) -> usize {
    if estimate_s <= 0.0 {
        return MAX_REPS;
    }
    let reps = (budget / estimate_s).ceil() as usize;
    reps.clamp(min, MAX_REPS)
}

fn measure<F>(warmup: usize, budget: f64, min_reps: usize, mut run: F) -> Stats
where
    F: FnMut() -> f64,
{
    for _ in 0..warmup {
        let _ = run();
    }
    let estimate = run();
    let reps = reps_for(estimate, budget, min_reps);
    let mut samples = Vec::with_capacity(reps + 1);
    samples.push(estimate);
    for _ in 1..reps {
        samples.push(run());
    }
    stats(samples)
}

fn line(unit: &str, s: &Stats) -> String {
    format!(
        "median {:.3} {unit} (IQR {:.3}-{:.3}, min {:.3}, max {:.3}, {} reps after warmup)",
        s.median, s.p25, s.p75, s.min, s.max, s.reps
    )
}

fn host_info() -> (String, usize, u64) {
    let cpu = std::fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|text| {
            text.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split(':').nth(1).map(|s| s.trim().to_owned()))
        })
        .unwrap_or_else(|| "unknown".to_owned());
    let procs = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mem_kib = std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|text| {
            text.lines()
                .find(|l| l.starts_with("MemTotal"))
                .and_then(|l| {
                    l.split_whitespace()
                        .nth(1)
                        .and_then(|v| v.parse::<u64>().ok())
                })
        })
        .unwrap_or(0);
    (cpu, procs, mem_kib)
}

/// The process's peak resident set, `VmHWM` in KiB, if the kernel reports it.
fn peak_rss_kib() -> Option<u64> {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|text| {
            text.lines()
                .find(|l| l.starts_with("VmHWM"))
                .and_then(|l| l.split_whitespace().nth(1))
                .and_then(|v| v.parse::<u64>().ok())
        })
}

/// Reset the peak resident set through `/proc/self/clear_refs`, if the kernel
/// allows it; the reset makes each repetition's peak its own reading.
fn reset_peak_rss() -> bool {
    std::fs::write("/proc/self/clear_refs", b"5").is_ok()
}

/// One family's proof size in field elements.
fn family_proof_elements(proof: &binary_jolt_flock::Proof) -> u64 {
    let layers: u64 = proof
        .layers
        .iter()
        .map(|layer| layer.messages.len() as u64 * 4 + 3)
        .sum();
    layers + proof.final_check.messages.len() as u64 * 3 + 1
}

/// A queue proof's size in field elements.
fn queue_proof_elements(proof: &QueueProof) -> u64 {
    proof
        .families
        .iter()
        .map(|segment| family_proof_elements(&segment.proof))
        .sum()
}

/// A schedule receipt's size in field elements.
fn schedule_proof_elements(receipt: &ScheduleReceipt) -> u64 {
    receipt
        .families
        .iter()
        .map(|segment| {
            segment
                .proofs
                .iter()
                .map(family_proof_elements)
                .sum::<u64>()
        })
        .sum()
}

/// A minimal JSON writer: objects, arrays, strings, numbers and booleans.
struct Jw {
    out: String,
    kinds: Vec<u8>,
    has: Vec<bool>,
    pending_value: bool,
}

impl Jw {
    fn new() -> Self {
        Self {
            out: String::from("{"),
            kinds: vec![b'{'],
            has: vec![false],
            pending_value: false,
        }
    }

    fn comma(&mut self) {
        if self.pending_value {
            self.pending_value = false;
            return;
        }
        if *self.has.last().unwrap_or(&false) {
            self.out.push(',');
        }
        if let Some(last) = self.has.last_mut() {
            *last = true;
        }
    }

    fn key(&mut self, k: &str) {
        self.comma();
        self.out.push('"');
        self.escape(k);
        self.out.push_str("\":");
        self.pending_value = true;
    }

    fn escape(&mut self, s: &str) {
        for ch in s.chars() {
            match ch {
                '"' => self.out.push_str("\\\""),
                '\\' => self.out.push_str("\\\\"),
                '\n' => self.out.push_str("\\n"),
                '\t' => self.out.push_str("\\t"),
                c if u32::from(c) < 0x20 => {
                    let _ = write!(self.out, "\\u{:04x}", u32::from(c));
                }
                c => self.out.push(c),
            }
        }
    }

    fn obj(&mut self) {
        self.comma();
        self.out.push('{');
        self.kinds.push(b'{');
        self.has.push(false);
    }

    fn arr(&mut self) {
        self.comma();
        self.out.push('[');
        self.kinds.push(b'[');
        self.has.push(false);
    }

    fn uint(&mut self, v: u64) {
        self.comma();
        let _ = write!(self.out, "{v}");
    }

    fn num(&mut self, v: f64) {
        self.comma();
        if v.is_finite() {
            let _ = write!(self.out, "{v}");
        } else {
            self.out.push_str("null");
        }
    }

    fn boolean(&mut self, v: bool) {
        self.comma();
        self.out.push_str(if v { "true" } else { "false" });
    }

    fn string(&mut self, v: &str) {
        self.comma();
        self.out.push('"');
        self.escape(v);
        self.out.push('"');
    }

    fn close(&mut self) {
        match self.kinds.pop() {
            Some(b'{') => self.out.push('}'),
            Some(b'[') => self.out.push(']'),
            _ => {}
        }
        let _ = self.has.pop();
        if self.kinds.is_empty() {
            self.out.push('\n');
        }
    }
}

fn family_name(family: Family) -> &'static str {
    match family {
        Family::Sha256Compression => "sha256-compression",
        Family::KeccakF1600 => "keccak-f1600",
        Family::MerkleStep => "merkle-step",
    }
}

/// One streaming measurement: the run's time and its peak residency.
struct StreamStats {
    time: Stats,
    rss_kib: Stats,
}

fn measure_stream<F>(mut run: F) -> StreamStats
where
    F: FnMut() -> f64,
{
    for _ in 0..WARMUP {
        let _ = run();
    }
    let _ = reset_peak_rss();
    let estimate = run();
    let reps = reps_for(estimate, BUDGET, MIN_STREAM_REPS);
    let mut times = Vec::with_capacity(reps + 1);
    let mut rss = Vec::with_capacity(reps + 1);
    times.push(estimate);
    rss.push(peak_rss_kib().unwrap_or(0) as f64);
    for _ in 1..reps {
        if !reset_peak_rss() {
            break;
        }
        times.push(run());
        rss.push(peak_rss_kib().unwrap_or(0) as f64);
    }
    StreamStats {
        time: stats(times),
        rss_kib: stats(rss),
    }
}

fn main() {
    let mut json_path: Option<String> = None;
    let mut quick = false;
    for arg in std::env::args().skip(1) {
        if let Some(path) = arg.strip_prefix("--json=") {
            json_path = Some(path.to_owned());
        } else if arg == "--json" {
            json_path = Some("queue-throughput.json".to_owned());
        } else if arg == "--quick" {
            quick = true;
        }
    }
    let min_reps = if quick { 3 } else { MIN_REPS };
    let budget_s = if quick { 5.0 } else { BUDGET };

    let (cpu, procs, mem_kib) = host_info();
    println!("== The queue backend's throughput and the schedule's residency ==");
    println!("Host: {cpu}, {procs} logical, {mem_kib} KiB memory");
    let profile = if cfg!(debug_assertions) {
        "debug (unoptimized)"
    } else {
        "release (optimized)"
    };
    println!("Profile: {profile}");
    let resets = reset_peak_rss();
    println!(
        "Peak residency readings: VmHWM{}",
        if resets {
            ", reset per repetition"
        } else {
            ", no kernel reset — monotone upper bounds"
        }
    );

    let mut json = Jw::new();
    json.key("schema_version");
    json.uint(2);
    json.key("kind");
    json.string("flock-queue-throughput");
    json.key("host");
    json.obj();
    json.key("cpu");
    json.string(&cpu);
    json.key("logical_cpus");
    json.uint(procs as u64);
    json.key("memory_kib");
    json.uint(mem_kib);
    json.key("profile");
    json.string(profile);
    json.key("peak_rss_reset");
    json.boolean(resets);
    json.close();
    json.key("features");
    json.string("stream-sumcheck");

    // The resident netlists first, so the baseline covers them: the
    // streaming section's readings ride a process whose own material is
    // settled before the first measurement.
    let sha256_net = Family::Sha256Compression.netlist();
    let baseline_kib = peak_rss_kib().unwrap_or(0);
    println!("Baseline: {baseline_kib} KiB, the SHA-256 family's netlist resident");
    json.key("baseline_rss_kib");
    json.uint(baseline_kib);
    let _ = sha256_net;
    // Section B: the memory-bounded schedule.
    println!();
    println!("-- The memory-bounded schedule:");
    // The budgets the schedule runs under. The mixed queue rides the first:
    // the Keccak family's fixed material — the pooled claims' decompositions,
    // `3 × 24` vectors of the flat table's width — alone needs the wider
    // one, and a budget that admits no batch for a family is an error the
    // schedule states, not a mode it degrades into.
    let (stream_calls, budgets_mib, mixed_counts) = if quick {
        (
            1usize << 6,
            vec![96],
            (1usize << 4, 1usize << 2, 1usize << 4),
        )
    } else {
        (
            1usize << 10,
            vec![192, 64],
            (1usize << 8, 1usize << 6, 1usize << 7),
        )
    };

    json.key("streaming");
    json.arr();
    let mut rng = Rng(0x5eed_c0de_cafe_1eaf);

    // The monolithic row: one batch over the whole queue.
    {
        let mut queue = PortCallQueue::new();
        for call in rng.calls(Family::Sha256Compression, stream_calls) {
            queue.push(call);
        }
        let witness = generate_queue_witness(&queue, stream_calls.ilog2() as usize).unwrap();
        let net = Family::Sha256Compression.netlist();
        let model_kib = peak_model(net, stream_calls.ilog2() as usize) as f64 / 1024.0;
        let proved = measure_stream(|| {
            let start = Instant::now();
            let mut prover = TestChallenger::new();
            let _ =
                prove_queue(&mut prover, &queue, stream_calls.ilog2() as usize, &witness).unwrap();
            start.elapsed().as_secs_f64()
        });
        let proof = {
            let mut prover = TestChallenger::new();
            prove_queue(&mut prover, &queue, stream_calls.ilog2() as usize, &witness).unwrap()
        };
        let verified = measure(WARMUP, budget_s, MIN_STREAM_REPS, || {
            let start = Instant::now();
            let mut verifier = TestChallenger::new();
            let _ =
                verify_queue(&mut verifier, &queue, stream_calls.ilog2() as usize, &proof).unwrap();
            start.elapsed().as_secs_f64()
        });
        let elements = queue_proof_elements(&proof);

        println!(
            "  monolithic {stream_calls} calls, one batch: prove {}, verify {}",
            line("s", &proved.time),
            line("s", &verified)
        );
        println!(
            "    peak RSS : {} KiB (median), model {:.0} KiB, {} field elements",
            proved.rss_kib.median, model_kib, elements
        );

        json.obj();
        json.key("queue");
        json.string("sha256-compression");
        json.key("calls");
        json.uint(stream_calls as u64);
        json.key("policy");
        json.string("monolithic");
        json.key("log_instances");
        json.uint(stream_calls.ilog2() as u64);
        json.key("prove_s");
        json.num(proved.time.median);
        json.key("prove_iqr_s");
        json.num(proved.time.p75 - proved.time.p25);
        json.key("prove_reps");
        json.uint(proved.time.reps as u64);
        json.key("verify_s");
        json.num(verified.median);
        json.key("proof_elements");
        json.uint(elements);
        json.key("peak_rss_kib");
        json.num(proved.rss_kib.median);
        json.key("model_peak_kib");
        json.num(model_kib);
        json.key("rss_iqr_kib");
        json.num(proved.rss_kib.p75 - proved.rss_kib.p25);
        json.close();
    }

    // The scheduled rows: one budget per row.
    for budget_mib in &budgets_mib {
        let budget = BatchBudget::new(budget_mib * 1024 * 1024);
        let mut queue = PortCallQueue::new();
        for call in rng.calls(Family::Sha256Compression, stream_calls) {
            queue.push(call);
        }
        let net = Family::Sha256Compression.netlist();
        let batches = plan_batches(net, stream_calls, &budget);
        let cap = budget.max_log_for(net);
        let model_kib = peak_model(net, cap) as f64 / 1024.0;
        let proved = measure_stream(|| {
            let start = Instant::now();
            let mut prover = TestChallenger::new();
            let _ = prove_scheduled(&mut prover, &queue, &budget).unwrap();
            start.elapsed().as_secs_f64()
        });
        let receipt = {
            let mut prover = TestChallenger::new();
            prove_scheduled(&mut prover, &queue, &budget).unwrap()
        };
        let verified = measure(WARMUP, budget_s, MIN_STREAM_REPS, || {
            let start = Instant::now();
            let mut verifier = TestChallenger::new();
            let _ = verify_scheduled(&mut verifier, &receipt).unwrap();
            start.elapsed().as_secs_f64()
        });
        let elements = schedule_proof_elements(&receipt);

        println!(
            "  budget {budget_mib} MiB: {} batches (cap 2^{cap}), prove {}, verify {}",
            batches.len(),
            line("s", &proved.time),
            line("s", &verified)
        );
        println!(
            "    peak RSS : {} KiB (median), model {:.0} KiB per batch, {} field elements",
            proved.rss_kib.median, model_kib, elements
        );

        json.obj();
        json.key("queue");
        json.string("sha256-compression");
        json.key("calls");
        json.uint(stream_calls as u64);
        json.key("policy");
        json.string(&format!("scheduled-{budget_mib}MiB"));
        json.key("budget_bytes");
        json.uint(budget.bytes as u64);
        json.key("batch_cap_log");
        json.uint(cap as u64);
        json.key("batches");
        json.arr();
        for batch in &batches {
            json.obj();
            json.key("log");
            json.uint(batch.log as u64);
            json.key("calls");
            json.uint(batch.calls as u64);
            json.close();
        }
        json.close();
        json.key("prove_s");
        json.num(proved.time.median);
        json.key("prove_iqr_s");
        json.num(proved.time.p75 - proved.time.p25);
        json.key("prove_reps");
        json.uint(proved.time.reps as u64);
        json.key("verify_s");
        json.num(verified.median);
        json.key("proof_elements");
        json.uint(elements);
        json.key("peak_rss_kib");
        json.num(proved.rss_kib.median);
        json.key("model_peak_kib");
        json.num(model_kib);
        json.key("rss_iqr_kib");
        json.num(proved.rss_kib.p75 - proved.rss_kib.p25);
        json.close();
    }

    // The mixed queue row: every family's queue under one budget.
    {
        let budget_mib = budgets_mib.first().copied().unwrap_or(192);
        let budget = BatchBudget::new(budget_mib * 1024 * 1024);
        let mut queue = PortCallQueue::new();
        let family_counts = [
            (Family::Sha256Compression, mixed_counts.0),
            (Family::KeccakF1600, mixed_counts.1),
            (Family::MerkleStep, mixed_counts.2),
        ];
        for (family, count) in family_counts {
            for call in rng.calls(family, count) {
                queue.push(call);
            }
        }
        let proved = measure_stream(|| {
            let start = Instant::now();
            let mut prover = TestChallenger::new();
            let _ = prove_scheduled(&mut prover, &queue, &budget).unwrap();
            start.elapsed().as_secs_f64()
        });
        let receipt = {
            let mut prover = TestChallenger::new();
            prove_scheduled(&mut prover, &queue, &budget).unwrap()
        };
        let verified = measure(WARMUP, budget_s, MIN_STREAM_REPS, || {
            let start = Instant::now();
            let mut verifier = TestChallenger::new();
            let _ = verify_scheduled(&mut verifier, &receipt).unwrap();
            start.elapsed().as_secs_f64()
        });
        let elements = schedule_proof_elements(&receipt);
        let total = queue.total();

        println!(
            "  mixed queue {total} calls, budget {budget_mib} MiB: prove {}, verify {}",
            line("s", &proved.time),
            line("s", &verified)
        );
        println!(
            "    peak RSS : {} KiB (median), {} field elements",
            proved.rss_kib.median, elements
        );

        json.obj();
        json.key("queue");
        json.string("mixed");
        json.key("calls");
        json.uint(total as u64);
        json.key("policy");
        json.string(&format!("scheduled-{budget_mib}MiB"));
        json.key("budget_bytes");
        json.uint(budget.bytes as u64);
        json.key("prove_s");
        json.num(proved.time.median);
        json.key("prove_iqr_s");
        json.num(proved.time.p75 - proved.time.p25);
        json.key("prove_reps");
        json.uint(proved.time.reps as u64);
        json.key("verify_s");
        json.num(verified.median);
        json.key("proof_elements");
        json.uint(elements);
        json.key("peak_rss_kib");
        json.num(proved.rss_kib.median);
        json.key("rss_iqr_kib");
        json.num(proved.rss_kib.p75 - proved.rss_kib.p25);
        json.close();
    }
    json.close();

    // Section A: the queue backend's amortization sweep.
    let sweeps: [(Family, &[usize]); 3] = [
        (Family::Sha256Compression, &[2, 3, 4, 5, 6, 7, 8]),
        (Family::KeccakF1600, &[2, 3, 4, 5, 6]),
        (Family::MerkleStep, &[2, 3, 4, 5, 6, 7]),
    ];
    let sweeps: Vec<(Family, Vec<usize>)> = if quick {
        vec![
            (Family::Sha256Compression, vec![2, 3]),
            (Family::KeccakF1600, vec![2, 3]),
            (Family::MerkleStep, vec![2, 3]),
        ]
    } else {
        sweeps
            .iter()
            .map(|(family, logs)| (*family, logs.to_vec()))
            .collect()
    };

    json.key("queue");
    json.arr();
    for (family, logs) in sweeps {
        println!();
        println!(
            "-- The {} queue, {}:",
            family_name(family),
            if quick { "smoke sweep" } else { "batch sweep" }
        );
        json.obj();
        json.key("family");
        json.string(family_name(family));
        json.key("rows");
        json.arr();
        let mut rng = Rng(0x1eaf_5eed_f10c_ba5e);
        for log in logs {
            let n = 1usize << log;
            let mut queue = PortCallQueue::new();
            for call in rng.calls(family, n) {
                queue.push(call);
            }
            let start = Instant::now();
            let witness: QueueWitness = generate_queue_witness(&queue, log).unwrap();
            let witness_s = start.elapsed().as_secs_f64();

            let prove_t = measure(WARMUP, budget_s, min_reps, || {
                let start = Instant::now();
                let mut prover = TestChallenger::new();
                let _ = prove_queue(&mut prover, &queue, log, &witness).unwrap();
                start.elapsed().as_secs_f64()
            });
            let proof = {
                let mut prover = TestChallenger::new();
                prove_queue(&mut prover, &queue, log, &witness).unwrap()
            };
            let verify_t = measure(WARMUP, budget_s, min_reps, || {
                let start = Instant::now();
                let mut verifier = TestChallenger::new();
                let _ = verify_queue(&mut verifier, &queue, log, &proof).unwrap();
                start.elapsed().as_secs_f64()
            });
            let elements = queue_proof_elements(&proof);

            println!("  2^{log} instances ({n} calls):");
            println!("    witness  : {witness_s:.3} s (generation, once)");
            println!("    prove    : {}", line("s", &prove_t));
            println!("    verify   : {}", line("s", &verify_t));
            println!(
                "    rate     : {:.1} calls per prove-second",
                n as f64 / prove_t.median
            );
            println!("    proof    : {elements} field elements");

            json.obj();
            json.key("log_instances");
            json.uint(log as u64);
            json.key("instances");
            json.uint(n as u64);
            json.key("witness_s");
            json.num(witness_s);
            json.key("prove_s");
            json.num(prove_t.median);
            json.key("prove_iqr_s");
            json.num(prove_t.p75 - prove_t.p25);
            json.key("prove_reps");
            json.uint(prove_t.reps as u64);
            json.key("verify_s");
            json.num(verify_t.median);
            json.key("verify_iqr_s");
            json.num(verify_t.p75 - verify_t.p25);
            json.key("verify_reps");
            json.uint(verify_t.reps as u64);
            json.key("calls_per_prove_second");
            json.num(n as f64 / prove_t.median);
            json.key("proof_elements");
            json.uint(elements);
            json.close();
        }
        json.close();
        json.close();
    }
    json.close();

    json.close();
    if let Some(path) = json_path {
        std::fs::write(&path, json.out.as_bytes()).expect("the JSON path is writable");
        println!("JSON: {path}");
    }
}
