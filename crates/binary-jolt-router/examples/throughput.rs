//! The BinaryRouter's routing-check throughput.
//!
//! Two sections: the environment, and the routing check of one σ rotation
//! over word cubes of growing width — prove and verify, with the increment
//! check of a store timeline at the widest memory. Every timing is the
//! median of an adaptive run count (a warmup, then repetitions within a
//! time budget, at least five), with the interquartile range beside it. `--json PATH` writes the same numbers
//! machine-readably; `--quick` shrinks the sweep.
#![expect(clippy::print_stdout, reason = "an example reports its measurements")]
#![expect(clippy::too_many_lines, reason = "a benchmark harness reads long")]

use binary_jolt_router::routing::{prove_inc, prove_routing, verify_inc, verify_routing};
use binary_jolt_router::tensor::{IncTimeline, RoutingTable, ShiftKind};
use binary_jolt_router::TestChallenger;
use std::time::Instant;

/// Warmup runs before a timing measurement.
const WARMUP: usize = 1;
/// Fewest repetitions of a timing measurement.
const MIN_REPS: usize = 5;
/// Most repetitions of a timing measurement.
const MAX_REPS: usize = 25;
/// The time budget of one timing measurement, in seconds.
const BUDGET: f64 = 15.0;
/// The word-cube widths of the sweep, in words of thirty-two bits.
const WORDS: [usize; 3] = [1 << 4, 1 << 8, 1 << 12];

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

    fn bits(&mut self, len: usize) -> Vec<bool> {
        (0..len).map(|_| self.next() & 1 == 1).collect()
    }
}

/// The statistics of one timing measurement, in the unit of its samples.
struct Stats {
    reps: usize,
    median: f64,
    p25: f64,
    p75: f64,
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
    }
}

fn reps_for(estimate_s: f64, budget: f64) -> usize {
    if estimate_s <= 0.0 {
        return MAX_REPS;
    }
    let reps = (budget / estimate_s).ceil() as usize;
    reps.clamp(MIN_REPS, MAX_REPS)
}

fn measure<F>(warmup: usize, budget: f64, mut run: F) -> Stats
where
    F: FnMut() -> f64,
{
    for _ in 0..warmup {
        let _ = run();
    }
    let estimate = run();
    let reps = reps_for(estimate, budget);
    let mut samples = Vec::with_capacity(reps + 1);
    samples.push(estimate);
    for _ in 1..reps {
        samples.push(run());
    }
    stats(samples)
}

fn elapsed(start: Instant) -> f64 {
    Instant::now().duration_since(start).as_secs_f64()
}

/// A minimal JSON writer.
struct Jw {
    out: String,
}

impl Jw {
    fn new() -> Self {
        Self {
            out: String::new(),
        }
    }

    fn needs_separator(&self) -> bool {
        !self.out.is_empty()
            && !self.out.ends_with('{')
            && !self.out.ends_with('[')
            && !self.out.ends_with(':')
    }

    fn key(&mut self, key: &str) {
        if self.needs_separator() {
            self.out.push(',');
        }
        self.out.push('"');
        self.out.push_str(key);
        self.out.push_str("\":");
    }

    fn str(&mut self, value: &str) {
        self.out.push('"');
        for c in value.chars() {
            match c {
                '"' => self.out.push_str("\\\""),
                '\\' => self.out.push_str("\\\\"),
                '\n' => self.out.push_str("\\n"),
                '\t' => self.out.push_str("\\t"),
                _ => self.out.push(c),
            }
        }
        self.out.push('"');
    }

    fn num(&mut self, value: f64) {
        if value.fract() == 0.0 && value.abs() < 1e15 {
            let _ = write!(self.out, "{value:.0}");
        } else {
            let _ = write!(self.out, "{value:.6}");
        }
    }

    fn uint(&mut self, value: u64) {
        let _ = write!(self.out, "{value}");
    }

    fn obj(&mut self) {
        if self.needs_separator() {
            self.out.push(',');
        }
        self.out.push('{');
    }

    fn arr(&mut self) {
        if self.needs_separator() {
            self.out.push(',');
        }
        self.out.push('[');
    }

    fn end_obj(&mut self) {
        self.out.push('}');
    }

    fn end_arr(&mut self) {
        self.out.push(']');
    }

    fn finish(self) -> String {
        self.out
    }
}

use std::fmt::Write as _;

fn main() {
    let mut json_path: Option<String> = None;
    let mut quick = false;
    for arg in std::env::args().skip(1) {
        if let Some(path) = arg.strip_prefix("--json=") {
            json_path = Some(path.to_owned());
        } else if arg == "--json" {
            json_path = Some("router-throughput.json".to_owned());
        } else if arg == "--quick" {
            quick = true;
        }
    }
    let words_sweep: Vec<usize> = if quick {
        vec![WORDS[0], WORDS[1]]
    } else {
        WORDS.to_vec()
    };
    let budget = if quick { 5.0 } else { BUDGET };
    let cpus = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let memory_kib = sysinfo_kib();
    let mut report = String::new();
    let _ = writeln!(
        report,
        "binary-jolt-router routing-check throughput on {} cpus, {} MiB",
        cpus,
        memory_kib / 1024
    );
    let _ = writeln!(report, "");

    let mut json = Jw::new();
    json.obj();
    json.key("schema_version");
    json.uint(2);
    json.key("kind");
    json.str("router-throughput");
    json.key("host");
    json.obj();
    json.key("logical_cpus");
    json.uint(cpus as u64);
    json.key("memory_kib");
    json.uint(memory_kib);
    json.key("profile");
    json.str("release (optimized)");
    json.end_obj();
    json.key("routing");
    json.arr();

    for words in words_sweep {
        let routing = RoutingTable::shift(words, 32, 7, ShiftKind::RotateRight);
        let mut rng = Rng(0x5eed_77aa);
        let source: Vec<bool> = rng.bits(routing.sources());
        let target = routing.routed(&source);
        let targets = routing.targets();

        let prove_stats = measure(WARMUP, budget, || {
            let mut challenger = TestChallenger::new();
            let start = Instant::now();
            let _ = prove_routing(&mut challenger, &routing, &source, &target);
            elapsed(start)
        });
        let proof = {
            let mut challenger = TestChallenger::new();
            prove_routing(&mut challenger, &routing, &source, &target).unwrap()
        };
        let verify_stats = measure(WARMUP, budget, || {
            let mut verifier = TestChallenger::new();
            let start = Instant::now();
            let _ = verify_routing(&routing, &proof, &mut verifier);
            elapsed(start)
        });

        let _ = writeln!(
            report,
            "routing check of {targets} target bits (rotr 7): prove {} s (IQR {}, {} reps), verify {} s (IQR {}, {} reps)",
            prove_stats.median,
            prove_stats.p75 - prove_stats.p25,
            prove_stats.reps,
            verify_stats.median,
            verify_stats.p75 - verify_stats.p25,
            verify_stats.reps
        );

        json.obj();
        json.key("target_bits");
        json.uint(targets as u64);
        json.key("prove_s");
        json.num(prove_stats.median);
        json.key("prove_iqr_s");
        json.num(prove_stats.p75 - prove_stats.p25);
        json.key("prove_reps");
        json.uint(prove_stats.reps as u64);
        json.key("verify_s");
        json.num(verify_stats.median);
        json.key("verify_iqr_s");
        json.num(verify_stats.p75 - verify_stats.p25);
        json.key("verify_reps");
        json.uint(verify_stats.reps as u64);
        json.end_obj();
    }
    json.end_arr();

    // The increment check of one store timeline.
    let words = 1usize << 6;
    let mut timeline = IncTimeline::new(words);
    let mut rng = Rng(0x5eed_9931);
    for _ in 0..24 {
        timeline.push((rng.next() >> 8) as usize % words);
    }
    let step = timeline.stores.len() / 2;
    let prev = timeline.marks_bits(step);
    let next = timeline.marks_bits(step + 1);
    let inc_stats = measure(WARMUP, budget, || {
        let mut challenger = TestChallenger::new();
        let start = Instant::now();
        let _ = prove_inc(&mut challenger, &timeline, step, &prev, &next);
        elapsed(start)
    });
    let _ = writeln!(
        report,
        "increment check of {} words, {} stores: prove {} s (IQR {}, {} reps)",
        words,
        timeline.stores.len(),
        inc_stats.median,
        inc_stats.p75 - inc_stats.p25,
        inc_stats.reps
    );
    json.key("increment");
    json.obj();
    json.key("words");
    json.uint(words as u64);
    json.key("stores");
    json.uint(timeline.stores.len() as u64);
    json.key("prove_s");
    json.num(inc_stats.median);
    json.key("prove_iqr_s");
    json.num(inc_stats.p75 - inc_stats.p25);
    json.key("prove_reps");
    json.uint(inc_stats.reps as u64);
    json.end_obj();

    json.end_obj();
    println!("{report}");
    if let Some(path) = json_path {
        let _ = std::fs::write(path, json.finish());
    }
}

/// The host's memory, in KiB, best effort.
fn sysinfo_kib() -> u64 {
    std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|text| {
            text.lines().next().and_then(|line| {
                line.split_whitespace()
                    .nth(1)
                    .and_then(|value| value.parse::<u64>().ok())
            })
        })
        .unwrap_or(0)
}
