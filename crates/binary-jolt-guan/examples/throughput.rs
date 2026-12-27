//! The Guan IVC/PCD composition benchmarks.
//!
//! Two suites live here.
//!
//! The **reference suite** (the default) measures the composition layer
//! itself across a step-count sweep: push-plus-fold time per increment,
//! the root close (the flush folds), the whole-artifact verification
//! (the deterministic lane's recompute against the source, the
//! streaming lane's walk), the artifact's canonical bytes through the
//! leak-scanned codec, and the scheduler's frontier shape and merge
//! counts. One composability row joins the sweep: the export of a
//! completed segment, its standalone verification, and its adoption
//! into a fresh chain.
//!
//! The **paper replication suite** (`--paper`) replicates the Guan
//! paper's benchmark shape in this system: the workload is the paper's
//! iterated SHA-256 chain, the lane is the deterministic IVC-for-P
//! lane, and the sweep runs the fixed trace lengths 2^20, 2^22, 2^23
//! and 2^24 with the contract metrics — prover time, verifier time,
//! proof size, and peak RSS — beside the bare-workload baseline (the
//! SHA-256 chain alone), the eager and the deferred merge policy, and
//! the PCD relay row. A width whose artifact would not fit the host's
//! available memory is skipped and recorded as such, never estimated.
//!
//! Every timing is the median of an adaptive run count (a warmup, then
//! repetitions within a time budget, at least five), with the
//! interquartile range beside it. `--json PATH` writes the same numbers
//! machine-readably, after every row; `--quick` shrinks either sweep.
#![expect(clippy::print_stdout, reason = "an example reports its measurements")]
#![expect(clippy::too_many_lines, reason = "a benchmark harness reads long")]

use binary_jolt_guan::codec::{artifact_encoded_size, encode_artifact};
use binary_jolt_guan::{
    canary_from_seed, verify_deterministic, verify_message, verify_relay, verify_streaming,
    DeterministicIvc, HostLeakGuard, MergePolicy, PcdRelay, SeededDigestSource, Sha256ChainSource,
    StepSource as _, StreamingInput, StreamingIvc, DIGEST_BYTES,
};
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
/// The reference suite's step-count sweep, in steps.
const SWEEP: [u64; 4] = [1_024, 4_096, 16_384, 65_536];
/// The paper replication suite's fixed trace lengths, in steps:
/// 2^20, 2^22, 2^23, 2^24.
const PAPER_SWEEP: [u64; 4] = [1 << 20, 1 << 22, 1 << 23, 1 << 24];
/// The bytes one step holds in the driver's artifact material: a
/// receipt (~176 B) plus a leaf statement (40 B), the working slack
/// ignored — the memory guard's estimate.
const PAPER_BYTES_PER_STEP: u64 = 216;
/// The deferred row's frontier cap.
const PAPER_DEFERRED_CAP: usize = 8;

/// A deterministic u64 generator.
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
        Self { out: String::new() }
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

/// The process's peak resident set, in KiB, from the kernel's own
/// high-water mark.
fn peak_rss_kib() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| {
            status.lines().find_map(|line| {
                let mut fields = line.split_whitespace();
                match (fields.next(), fields.next()) {
                    (Some("VmHWM:"), Some(value)) => value.parse::<u64>().ok(),
                    _ => None,
                }
            })
        })
        .unwrap_or(0)
}

/// The host's available memory, in KiB, best effort.
fn mem_available_kib() -> u64 {
    std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|text| {
            text.lines().find_map(|line| {
                let mut fields = line.split_whitespace();
                match (fields.next(), fields.next()) {
                    (Some("MemAvailable:"), Some(value)) => value.parse::<u64>().ok(),
                    _ => None,
                }
            })
        })
        .unwrap_or(0)
}

/// Write the paper suite's JSON document, valid at every row.
fn write_paper_json(path: &str, host_json: &str, rows: &[String]) {
    let mut doc = String::from("{\"schema_version\":2,\"kind\":\"guan-paper-replication\",");
    doc.push_str("\"workload\":\"iterated-sha256\",\"host\":");
    doc.push_str(host_json);
    doc.push_str(",\"rows\":[");
    doc.push_str(&rows.join(","));
    doc.push_str("]}");
    let _ = std::fs::write(path, doc);
}

fn main() {
    let mut json_path: Option<String> = None;
    let mut quick = false;
    let mut paper = false;
    for arg in std::env::args().skip(1) {
        if let Some(path) = arg.strip_prefix("--json=") {
            json_path = Some(path.to_owned());
        } else if arg == "--json" {
            json_path = Some("guan-ivc-pcd-throughput.json".to_owned());
        } else if arg == "--quick" {
            quick = true;
        } else if arg == "--paper" {
            paper = true;
        }
    }
    let budget = if quick { 5.0 } else { BUDGET };
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let memory_kib = sysinfo_kib();
    let mut report = String::new();
    let _ = writeln!(
        report,
        "binary-jolt-guan IVC/PCD throughput on {} cpus, {} MiB",
        cpus,
        memory_kib / 1024
    );
    let _ = writeln!(report);

    let mut json = Jw::new();
    json.obj();
    json.key("schema_version");
    json.uint(2);
    json.key("kind");
    json.str("guan-ivc-pcd-throughput");
    json.key("host");
    json.obj();
    json.key("logical_cpus");
    json.uint(cpus as u64);
    json.key("memory_kib");
    json.uint(memory_kib);
    json.key("profile");
    json.str("release (optimized)");
    json.end_obj();
    json.key("lanes");
    json.arr();

    if paper {
        let path = json_path.unwrap_or_else(|| "guan-paper-replication.json".to_owned());
        run_paper_suite(&mut report, budget, quick, cpus, memory_kib, &path);
        println!("{report}");
        return;
    }

    let sweep: Vec<u64> = if quick {
        vec![SWEEP[0]]
    } else {
        SWEEP.to_vec()
    };

    for &steps in &sweep {
        let seed = [0xed; DIGEST_BYTES];
        let source = SeededDigestSource::new(seed);
        let canary = canary_from_seed(0x5eed_6a60);

        // The deterministic lane: push plus folds, the root close, the
        // recompute-against-source verification.
        let push_stats = measure(WARMUP, budget, || {
            let mut chain = DeterministicIvc::new(b"guan-bench", source.seed(), canary);
            let start = Instant::now();
            for _ in 0..steps {
                let _ = chain.push(&source);
            }
            elapsed(start)
        });
        let artifact = {
            let mut chain = DeterministicIvc::new(b"guan-bench", source.seed(), canary);
            for _ in 0..steps {
                let _ = chain.push(&source);
            }
            chain.finish_rooted().ok()
        };
        let frontier_entries = artifact
            .as_ref()
            .map_or(0, |artifact| artifact.material.frontier.len() as u64);
        let receipts = artifact
            .as_ref()
            .map_or(0, |artifact| artifact.material.receipts.len() as u64);
        let close_stats = measure(WARMUP, budget, || {
            let mut chain = DeterministicIvc::new(b"guan-bench", source.seed(), canary);
            for _ in 0..steps {
                let _ = chain.push(&source);
            }
            let start = Instant::now();
            let _ = chain.finish_rooted();
            elapsed(start)
        });
        let verify_stats = measure(WARMUP, budget, || {
            let Some(artifact) = artifact.as_ref() else {
                return f64::NAN;
            };
            let start = Instant::now();
            let _ = verify_deterministic(artifact, &source);
            elapsed(start)
        });
        let guard = HostLeakGuard::new(canary);
        let artifact_bytes = artifact
            .as_ref()
            .and_then(|artifact| encode_artifact(artifact, &guard).ok())
            .map_or(0, |bytes| bytes.len() as u64);
        let steps_per_push_second = steps as f64 / push_stats.median;

        let _ = writeln!(
            report,
            "{steps} steps, deterministic: push {} s (IQR {}), close {} s, verify {} s (IQR {}), {} receipts, {} artifact bytes",
            push_stats.median,
            push_stats.p75 - push_stats.p25,
            close_stats.median,
            verify_stats.median,
            verify_stats.p75 - verify_stats.p25,
            receipts,
            artifact_bytes,
        );

        json.obj();
        json.key("steps");
        json.uint(steps);
        json.key("lane");
        json.str("deterministic-ivc-for-p");
        json.key("push_s");
        json.num(push_stats.median);
        json.key("push_iqr_s");
        json.num(push_stats.p75 - push_stats.p25);
        json.key("push_reps");
        json.uint(push_stats.reps as u64);
        json.key("steps_per_push_second");
        json.num(steps_per_push_second);
        json.key("close_s");
        json.num(close_stats.median);
        json.key("verify_s");
        json.num(verify_stats.median);
        json.key("verify_iqr_s");
        json.num(verify_stats.p75 - verify_stats.p25);
        json.key("verify_reps");
        json.uint(verify_stats.reps as u64);
        json.key("receipts");
        json.uint(receipts);
        json.key("frontier_entries");
        json.uint(frontier_entries);
        json.key("artifact_bytes");
        json.uint(artifact_bytes);
        json.end_obj();

        // The streaming lane: the same sweep with 32-byte witnesses.
        let stream_push_stats = measure(WARMUP, budget, || {
            let mut chain = StreamingIvc::new(b"guan-bench", canary, None);
            let mut rng = Rng(0x5eed_0000 | steps);
            let start = Instant::now();
            for step in 0..steps {
                let witness: Vec<u8> = (0..32).map(|_| rng.next() as u8).collect();
                let _ = chain.push(StreamingInput {
                    statement: source.statement_at(step),
                    witness,
                });
            }
            elapsed(start)
        });
        let stream_verify_stats = measure(WARMUP, budget, || {
            let mut chain = StreamingIvc::new(b"guan-bench", canary, None);
            for step in 0..steps {
                let witness: Vec<u8> = (0..32).map(|_| 0u8).collect();
                let _ = chain.push(StreamingInput {
                    statement: source.statement_at(step),
                    witness,
                });
            }
            let artifact = match chain.finish_rooted() {
                Ok(artifact) => artifact,
                Err(_) => return f64::NAN,
            };
            let start = Instant::now();
            let _ = verify_streaming(&artifact);
            elapsed(start)
        });
        let _ = writeln!(
            report,
            "{steps} steps, streaming:   push {} s (IQR {}), verify {} s (IQR {})",
            stream_push_stats.median,
            stream_push_stats.p75 - stream_push_stats.p25,
            stream_verify_stats.median,
            stream_verify_stats.p75 - stream_verify_stats.p25,
        );

        json.obj();
        json.key("steps");
        json.uint(steps);
        json.key("lane");
        json.str("streaming-np");
        json.key("push_s");
        json.num(stream_push_stats.median);
        json.key("push_iqr_s");
        json.num(stream_push_stats.p75 - stream_push_stats.p25);
        json.key("push_reps");
        json.uint(stream_push_stats.reps as u64);
        json.key("verify_s");
        json.num(stream_verify_stats.median);
        json.key("verify_iqr_s");
        json.num(stream_verify_stats.p75 - stream_verify_stats.p25);
        json.key("verify_reps");
        json.uint(stream_verify_stats.reps as u64);
        json.end_obj();
    }

    // The composability row: export, standalone verify, adoption, close.
    let steps = *sweep.last().unwrap_or(&SWEEP[0]);
    let seed = [0xed; DIGEST_BYTES];
    let source = SeededDigestSource::new(seed);
    let canary = canary_from_seed(0x5eed_6a60);
    let compose_stats = measure(WARMUP, budget, || {
        let start = Instant::now();
        let mut donor = DeterministicIvc::new(b"guan-bench", source.seed(), canary);
        for _ in 0..steps / 2 {
            let _ = donor.push(&source);
        }
        let message = match donor.message_of(0) {
            Some(message) => message,
            None => return f64::NAN,
        };
        let _ = verify_message(&message, Some(&source));
        let mut heir = DeterministicIvc::new(b"guan-bench", source.seed(), canary);
        let _ = heir.adopt(&message);
        for _ in steps / 2..steps {
            let _ = heir.push(&source);
        }
        let _ = heir.finish_rooted();
        elapsed(start)
    });
    let _ = writeln!(
        report,
        "composability at {steps} steps: export, standalone verify, adopt, close {} s (IQR {})",
        compose_stats.median,
        compose_stats.p75 - compose_stats.p25,
    );

    json.obj();
    json.key("steps");
    json.uint(steps);
    json.key("lane");
    json.str("pcd-composability");
    json.key("compose_s");
    json.num(compose_stats.median);
    json.key("compose_iqr_s");
    json.num(compose_stats.p75 - compose_stats.p25);
    json.key("compose_reps");
    json.uint(compose_stats.reps as u64);
    json.end_obj();
    json.end_arr();

    json.end_obj();
    println!("{report}");
    if let Some(path) = json_path {
        let _ = std::fs::write(path, json.finish());
    }
}

/// The paper replication suite: the Guan paper's benchmark shape —
/// iterated SHA-256 on the deterministic IVC-for-P lane — at the fixed
/// trace lengths, with the contract metrics.
fn run_paper_suite(
    report: &mut String,
    budget: f64,
    quick: bool,
    cpus: usize,
    memory_kib: u64,
    json_path: &str,
) {
    let sweep: Vec<u64> = if quick {
        vec![1 << 10, 1 << 12]
    } else {
        PAPER_SWEEP.to_vec()
    };
    let _ = writeln!(
        report,
        "guan paper replication: iterated SHA-256, deterministic IVC-for-P lane"
    );
    let _ = writeln!(report);

    // The host object for the paper JSON document.
    let mut host = Jw::new();
    host.obj();
    host.key("logical_cpus");
    host.uint(cpus as u64);
    host.key("memory_kib");
    host.uint(memory_kib);
    host.key("memory_available_kib");
    host.uint(mem_available_kib());
    host.key("profile");
    host.str("release (optimized)");
    host.key("cgroup_limit_kib");
    host.uint(cgroup_limit_kib());
    host.end_obj();
    let host_json = host.finish();

    let mut rows: Vec<String> = Vec::new();
    let seed = [0x9d; DIGEST_BYTES];
    let canary = canary_from_seed(0x5eed_6a61);
    let domain = b"guan-paper";

    for &steps in &sweep {
        // The memory guard: a row whose artifact would not fit the
        // host's available memory is skipped and recorded, never
        // estimated.
        let need_kib = steps * PAPER_BYTES_PER_STEP / 1024;
        let available_kib = mem_available_kib();
        if steps > 0 && available_kib > 0 && need_kib * 2 > available_kib {
            let _ = writeln!(
                report,
                "{steps} steps: skipped — the artifact's ~{} MiB holding estimate exceeds the {} MiB available",
                need_kib / 1024,
                available_kib / 1024
            );
            let mut row = Jw::new();
            row.obj();
            row.key("steps");
            row.uint(steps);
            row.key("status");
            row.str("skipped-insufficient-memory");
            row.key("holding_estimate_kib");
            row.uint(need_kib);
            row.key("memory_available_kib");
            row.uint(available_kib);
            row.end_obj();
            rows.push(row.finish());
            write_paper_json(json_path, &host_json, &rows);
            continue;
        }

        // The bare workload baseline: the SHA-256 chain alone.
        let bare_stats = measure(WARMUP, budget, || {
            let source = Sha256ChainSource::new(seed);
            let start = Instant::now();
            let _ = source.state_from_scratch(steps);
            elapsed(start)
        });

        // The eager row: push, close, verify, proof size, peak RSS.
        let push_stats = measure(WARMUP, budget, || {
            let source = Sha256ChainSource::new(seed);
            let mut chain = DeterministicIvc::new(domain, source.seed(), canary);
            let start = Instant::now();
            for _ in 0..steps {
                let _ = chain.push(&source);
            }
            elapsed(start)
        });
        let artifact = {
            let source = Sha256ChainSource::new(seed);
            let mut chain = DeterministicIvc::new(domain, source.seed(), canary);
            for _ in 0..steps {
                let _ = chain.push(&source);
            }
            chain.finish_rooted().ok()
        };
        let receipts = artifact
            .as_ref()
            .map_or(0, |artifact| artifact.material.receipts.len() as u64);
        let close_stats = measure(WARMUP, budget, || {
            let source = Sha256ChainSource::new(seed);
            let mut chain = DeterministicIvc::new(domain, source.seed(), canary);
            for _ in 0..steps {
                let _ = chain.push(&source);
            }
            let start = Instant::now();
            let _ = chain.finish_rooted();
            elapsed(start)
        });
        let verify_stats = measure(WARMUP, budget, || {
            let Some(artifact) = artifact.as_ref() else {
                return f64::NAN;
            };
            let verifier_source = Sha256ChainSource::new(seed);
            let start = Instant::now();
            let _ = verify_deterministic(artifact, &verifier_source);
            elapsed(start)
        });
        let artifact_bytes = artifact
            .as_ref()
            .and_then(|artifact| artifact_encoded_size(artifact).ok())
            .unwrap_or(0);
        let peak_after_row = peak_rss_kib();
        let steps_per_push_second = steps as f64 / push_stats.median;
        let _ = writeln!(
            report,
            "{steps} steps, eager: sha256 alone {} s, push {} s (IQR {}, {} reps, {} steps/s), close {} s, verify {} s (IQR {}, {} reps), {} receipts, {} proof bytes, peak RSS {} MiB",
            bare_stats.median,
            push_stats.median,
            push_stats.p75 - push_stats.p25,
            push_stats.reps,
            steps_per_push_second,
            close_stats.median,
            verify_stats.median,
            verify_stats.p75 - verify_stats.p25,
            verify_stats.reps,
            receipts,
            artifact_bytes,
            peak_after_row / 1024,
        );

        let mut row = Jw::new();
        row.obj();
        row.key("steps");
        row.uint(steps);
        row.key("status");
        row.str("measured");
        row.key("policy");
        row.str("eager");
        row.key("sha256_alone_s");
        row.num(bare_stats.median);
        row.key("push_s");
        row.num(push_stats.median);
        row.key("push_iqr_s");
        row.num(push_stats.p75 - push_stats.p25);
        row.key("push_reps");
        row.uint(push_stats.reps as u64);
        row.key("steps_per_push_second");
        row.num(steps_per_push_second);
        row.key("close_s");
        row.num(close_stats.median);
        row.key("verify_s");
        row.num(verify_stats.median);
        row.key("verify_iqr_s");
        row.num(verify_stats.p75 - verify_stats.p25);
        row.key("verify_reps");
        row.uint(verify_stats.reps as u64);
        row.key("receipts");
        row.uint(receipts);
        row.key("proof_bytes");
        row.uint(artifact_bytes);
        row.key("peak_rss_kib");
        row.uint(peak_after_row);
        row.end_obj();
        rows.push(row.finish());
        write_paper_json(json_path, &host_json, &rows);

        // The deferred row: the same width under the deferred policy —
        // the retention-versus-depth trade at the paper's widths.
        let deferred_push_stats = measure(WARMUP, budget, || {
            let source = Sha256ChainSource::new(seed);
            let mut chain = DeterministicIvc::new(domain, source.seed(), canary).with_policy(
                MergePolicy::Deferred {
                    max_open: PAPER_DEFERRED_CAP,
                },
            );
            let start = Instant::now();
            for _ in 0..steps {
                let _ = chain.push(&source);
            }
            elapsed(start)
        });
        let deferred_close_stats = measure(WARMUP, budget, || {
            let source = Sha256ChainSource::new(seed);
            let mut chain = DeterministicIvc::new(domain, source.seed(), canary).with_policy(
                MergePolicy::Deferred {
                    max_open: PAPER_DEFERRED_CAP,
                },
            );
            for _ in 0..steps {
                let _ = chain.push(&source);
            }
            let start = Instant::now();
            let _ = chain.finish_rooted();
            elapsed(start)
        });
        let deferred_peak = peak_rss_kib();
        let _ = writeln!(
            report,
            "{steps} steps, deferred (cap {}): push {} s (IQR {}), close {} s, peak RSS {} MiB",
            PAPER_DEFERRED_CAP,
            deferred_push_stats.median,
            deferred_push_stats.p75 - deferred_push_stats.p25,
            deferred_close_stats.median,
            deferred_peak / 1024,
        );

        let mut row = Jw::new();
        row.obj();
        row.key("steps");
        row.uint(steps);
        row.key("status");
        row.str("measured");
        row.key("policy");
        row.str("deferred-8");
        row.key("push_s");
        row.num(deferred_push_stats.median);
        row.key("push_iqr_s");
        row.num(deferred_push_stats.p75 - deferred_push_stats.p25);
        row.key("push_reps");
        row.uint(deferred_push_stats.reps as u64);
        row.key("close_s");
        row.num(deferred_close_stats.median);
        row.key("peak_rss_kib");
        row.uint(deferred_peak);
        row.end_obj();
        rows.push(row.finish());
        write_paper_json(json_path, &host_json, &rows);
    }

    // The relay row at the largest measured width: the PCD property at
    // the paper's scale — half the steps pushed, a half-chain message
    // adopted, the relay closed flat and verified end to end.
    let measured: Vec<u64> = sweep
        .iter()
        .copied()
        .filter(|&steps| {
            let need_kib = steps * PAPER_BYTES_PER_STEP / 1024;
            let available_kib = mem_available_kib();
            steps == 0 || available_kib == 0 || need_kib * 2 <= available_kib
        })
        .collect();
    if let Some(&steps) = measured.last() {
        let relay_stats = measure(WARMUP, budget, || {
            let source = Sha256ChainSource::new(seed);
            let donor_source = Sha256ChainSource::new(seed);
            let mut donor = DeterministicIvc::new(domain, donor_source.seed(), canary);
            for _ in 0..steps / 2 {
                let _ = donor.push(&donor_source);
            }
            let message = match donor.finish_rooted() {
                Ok(artifact) => artifact.material,
                Err(_) => return f64::NAN,
            };
            let start = Instant::now();
            let mut relay = PcdRelay::new(domain, source.seed(), canary);
            let _ = relay.adopt(&message);
            for _ in steps / 2..steps {
                let _ = relay.push(&source);
            }
            match relay.finish() {
                Ok(_) => (),
                Err(_) => return f64::NAN,
            }
            elapsed(start)
        });
        let relay_verify_stats = measure(WARMUP, budget, || {
            let source = Sha256ChainSource::new(seed);
            let donor_source = Sha256ChainSource::new(seed);
            let mut donor = DeterministicIvc::new(domain, donor_source.seed(), canary);
            for _ in 0..steps / 2 {
                let _ = donor.push(&donor_source);
            }
            let message = match donor.finish_rooted() {
                Ok(artifact) => artifact.material,
                Err(_) => return f64::NAN,
            };
            let mut relay = PcdRelay::new(domain, source.seed(), canary);
            let _ = relay.adopt(&message);
            for _ in steps / 2..steps {
                let _ = relay.push(&source);
            }
            let artifact = match relay.finish() {
                Ok(artifact) => artifact,
                Err(_) => return f64::NAN,
            };
            let verifier_source = Sha256ChainSource::new(seed);
            let start = Instant::now();
            let _ = verify_relay(&artifact, 0, &verifier_source);
            elapsed(start)
        });
        let _ = writeln!(
            report,
            "relay at {steps} steps: adopt a half-chain, push the half, close flat {} s (IQR {}), relay verify {} s (IQR {})",
            relay_stats.median,
            relay_stats.p75 - relay_stats.p25,
            relay_verify_stats.median,
            relay_verify_stats.p75 - relay_verify_stats.p25,
        );
        let mut row = Jw::new();
        row.obj();
        row.key("steps");
        row.uint(steps);
        row.key("status");
        row.str("measured");
        row.key("policy");
        row.str("pcd-relay");
        row.key("relay_s");
        row.num(relay_stats.median);
        row.key("relay_iqr_s");
        row.num(relay_stats.p75 - relay_stats.p25);
        row.key("relay_reps");
        row.uint(relay_stats.reps as u64);
        row.key("relay_verify_s");
        row.num(relay_verify_stats.median);
        row.key("relay_verify_iqr_s");
        row.num(relay_verify_stats.p75 - relay_verify_stats.p25);
        row.key("relay_verify_reps");
        row.uint(relay_verify_stats.reps as u64);
        row.end_obj();
        rows.push(row.finish());
        write_paper_json(json_path, &host_json, &rows);
    }

    let _ = std::fs::write(json_path, {
        let mut doc = String::from("{\"schema_version\":2,\"kind\":\"guan-paper-replication\",");
        doc.push_str("\"workload\":\"iterated-sha256\",\"host\":");
        doc.push_str(&host_json);
        doc.push_str(",\"rows\":[");
        doc.push_str(&rows.join(","));
        doc.push_str("]}");
        doc
    });
}

/// The cgroup's memory limit, in KiB, best effort.
fn cgroup_limit_kib() -> u64 {
    std::fs::read_to_string("/sys/fs/cgroup/memory.max")
        .ok()
        .and_then(|text| text.trim().parse::<u64>().ok())
        .map_or(0, |bytes| bytes / 1024)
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
