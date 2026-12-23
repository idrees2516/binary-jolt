//! The Virtual Spartan reduction's throughput on the fixed netlist.
//!
//! Two sections, in order: the environment (host, build, the dual R1CS's row
//! and coordinate counts), and the end-to-end reduction over a batch sweep
//! with per-phase attribution. Every timing is the median of an adaptive run
//! count (a warmup, then repetitions within a time budget, at least five),
//! with the interquartile range, minimum and maximum beside it; the field
//! multiplication counts, with the `mul-count` feature, are exact and
//! single-run. The sweep runs the padded batch of at least one segment, and
//! its default stops at `2^8` instances: the flat witness table is about four
//! times the layered GKR's boundary table, so this host's memory sets the
//! cap. `--json PATH` writes the same numbers machine-readably; `--quick`
//! shrinks the sweep for smoke runs.
#![expect(clippy::print_stdout, reason = "an example reports its measurements")]
#![expect(clippy::too_many_lines, reason = "a benchmark harness reads long")]

use binary_jolt_magnetar::r1cs::DualR1cs;
use binary_jolt_magnetar::virtual_spartan::{prove, prove_timed, verify};
use binary_jolt_magnetar::{generate_honest, CompressInput, TestChallenger};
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
/// The batch sweep, in powers of two; every batch pads to at least one segment.
const SWEEP: [usize; 5] = [4, 5, 6, 7, 8];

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

    fn compress_input(&mut self) -> CompressInput {
        CompressInput {
            cv: {
                let words = self.next();
                let mut cv = [0u32; 8];
                for (i, word) in cv.iter_mut().enumerate() {
                    *word = (words >> (4 * i)) as u32 | self.next() as u32;
                }
                cv
            },
            block: std::array::from_fn(|i| (self.next() as u32).wrapping_add(i as u32)),
        }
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

/// The process-wide field multiplication count of one closure, with `mul-count`.
#[cfg(feature = "mul-count")]
fn mul_count<F>(mut run: F) -> u64
where
    F: FnMut(),
{
    use binary_jolt_magnetar::F128;
    let _ = F128::take_multiplication_counts();
    run();
    let counts = F128::take_multiplication_counts();
    counts[0] + counts[1] + counts[2] + counts[3]
}

/// One proof's field element count.
fn proof_elements(proof: &binary_jolt_magnetar::Proof) -> usize {
    proof.outer.messages.len() * 4 + 3 + proof.inner.messages.len() * 3 + 1
}

/// One line of a `Stats` as text: the median with its spread.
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

    fn end(&mut self) {
        let kind = self.kinds.pop().unwrap_or(b'{');
        self.out.push(if kind == b'{' { '}' } else { ']' });
        let _ = self.has.pop();
    }

    fn str(&mut self, s: &str) {
        self.comma();
        self.out.push('"');
        self.escape(s);
        self.out.push('"');
    }

    fn num(&mut self, v: f64) {
        self.comma();
        if v.is_finite() {
            let _ = write!(self.out, "{v:.6}");
        } else {
            self.out.push_str("null");
        }
    }

    fn uint(&mut self, v: u64) {
        self.comma();
        self.out.push_str(&v.to_string());
    }

    fn finish(mut self) -> String {
        self.end();
        self.out
    }
}

fn main() {
    let mut json_path: Option<String> = None;
    let mut quick = false;
    for arg in std::env::args().skip(1) {
        if let Some(path) = arg.strip_prefix("--json=") {
            json_path = Some(path.to_owned());
        } else if arg == "--json" {
            json_path = Some("throughput.json".to_owned());
        } else if arg == "--quick" {
            quick = true;
        }
    }
    let sweep: Vec<usize> = if quick { vec![4, 5] } else { SWEEP.to_vec() };
    let budget = if quick { 5.0 } else { BUDGET };
    let mut rng = Rng(2026);

    let (cpu, procs, mem_kib) = host_info();
    let rcs = DualR1cs::new();
    println!("binary-jolt-magnetar throughput");
    println!(
        "  host     : {cpu}, {procs} logical CPUs, {} MiB",
        mem_kib / 1024
    );
    println!(
        "  build    : profile {}{}, one thread",
        profile_name(),
        features_name()
    );
    println!(
        "  dual r1cs: {} rows ({} ANDs), {} boundary bits, {} wire bits, {} coordinates, segments of {}",
        rcs.rows(),
        rcs.netlist().and_count(),
        rcs.boundary_bits(),
        rcs.wires_total(),
        rcs.coords(),
        binary_jolt_magnetar::SEGMENT
    );
    println!(
        "  method   : warmup then adaptive repetitions within {budget:.0} s (at least {MIN_REPS}, at most {MAX_REPS}), medians with IQR, min and max; multiplication counts exact"
    );
    if cfg!(not(feature = "mul-count")) {
        println!("  counts   : mul-count feature off; rebuild with --features mul-count for exact counts");
    }
    println!(
        "  note     : the sweep caps at 2^{} instances; the flat witness table is about four times the layered GKR's boundary table, and this host's memory sets the cap",
        SWEEP[SWEEP.len() - 1]
    );

    let mut json = Jw::new();
    json.key("schema_version");
    json.uint(2);
    json.key("kind");
    json.str("virtual-spartan-throughput");
    json.key("host");
    json.obj();
    json.key("cpu");
    json.str(&cpu);
    json.key("logical_cpus");
    json.uint(procs as u64);
    json.key("memory_kib");
    json.uint(mem_kib);
    json.key("profile");
    json.str(profile_name().trim());
    json.key("features");
    json.str(features_name().trim());
    json.key("threaded");
    json.uint(1);
    json.end();
    json.key("dual_r1cs");
    json.obj();
    json.key("rows");
    json.uint(rcs.rows() as u64);
    json.key("and_gates");
    json.uint(rcs.netlist().and_count() as u64);
    json.key("boundary_bits");
    json.uint(rcs.boundary_bits() as u64);
    json.key("wire_bits");
    json.uint(rcs.wires_total() as u64);
    json.key("coordinates");
    json.uint(rcs.coords() as u64);
    json.key("segment");
    json.uint(binary_jolt_magnetar::SEGMENT as u64);
    json.end();

    println!("\nthe Virtual Spartan reduction end to end (prove and verify):");
    json.key("reduction");
    json.arr();
    for log_instances in sweep {
        let log_padded = log_instances.max(4);
        let n = 1usize << log_padded;
        let inputs: Vec<CompressInput> = (0..(1usize << log_instances))
            .map(|_| rng.compress_input())
            .collect();
        let start = Instant::now();
        let witness = match generate_honest(log_instances, &inputs) {
            Ok(witness) => witness,
            Err(error) => {
                println!("  witness generation failed: {error:?}");
                std::process::exit(1);
            }
        };
        let witness_s = elapsed(start);

        let prove_t = measure(WARMUP, budget, || {
            let mut prover = TestChallenger::new();
            let start = Instant::now();
            match prove(&mut prover, log_instances, &witness) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let mut verifier = TestChallenger::new();
        let proof = match prove(&mut verifier, log_instances, &witness) {
            Ok(proof) => proof,
            Err(_) => std::process::exit(1),
        };
        let verify_t = measure(WARMUP, budget, || {
            let mut verifier = TestChallenger::new();
            let start = Instant::now();
            match verify(log_instances, &proof, &mut verifier) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });

        let elements = proof_elements(&proof);
        let opening_coords = 15 + log_padded;

        // One instrumented run for the phase attribution.
        let mut instrumented = TestChallenger::new();
        let (_, timings) = match prove_timed(&mut instrumented, log_instances, &witness) {
            Ok(pair) => pair,
            Err(_) => std::process::exit(1),
        };
        let total_ns: u128 = u128::from(timings.evaluate)
            + u128::from(timings.tables)
            + u128::from(timings.products)
            + u128::from(timings.outer)
            + u128::from(timings.decompose)
            + u128::from(timings.inner_tables)
            + u128::from(timings.inner);
        let pct = |ns: u64| 100.0 * ns as f64 / total_ns as f64;

        #[cfg(feature = "mul-count")]
        let (prove_muls, verify_muls) = {
            let p = mul_count(|| {
                let mut prover = TestChallenger::new();
                let _ = prove(&mut prover, log_instances, &witness);
            });
            let v = mul_count(|| {
                let mut verifier = TestChallenger::new();
                let _ = verify(log_instances, &proof, &mut verifier);
            });
            (p, v)
        };
        #[cfg(not(feature = "mul-count"))]
        let (prove_muls, verify_muls) = (0u64, 0u64);

        println!("  2^{log_instances} instances ({n} padded):",);
        println!("    witness  : {witness_s:.3} s (generation, once)");
        println!("    prove    : {}", line("s", &prove_t));
        println!("    verify   : {}", line("s", &verify_t));
        println!(
            "    rate     : {:.1} padded compressions per prove-second",
            n as f64 / prove_t.median
        );
        println!("    proof    : {elements} field elements, opening {opening_coords} coordinates");
        println!(
            "    phases   : evaluate {:.1}%, tables {:.1}%, packed products {:.1}%, outer {:.1}%, decompose {:.1}%, inner tables {:.1}%, inner {:.1}%",
            pct(timings.evaluate),
            pct(timings.tables),
            pct(timings.products),
            pct(timings.outer),
            pct(timings.decompose),
            pct(timings.inner_tables),
            pct(timings.inner)
        );
        if cfg!(feature = "mul-count") {
            println!(
                "    muls     : prove {prove_muls}, verify {verify_muls} (exact, one run each)"
            );
        }

        json.obj();
        json.key("log_instances");
        json.uint(log_instances as u64);
        json.key("log_padded");
        json.uint(log_padded as u64);
        json.key("instances_padded");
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
        json.key("padded_compressions_per_prove_second");
        json.num(n as f64 / prove_t.median);
        json.key("proof_elements");
        json.uint(elements as u64);
        json.key("opening_coordinates");
        json.uint(opening_coords as u64);
        json.key("phases_ns");
        json.obj();
        json.key("evaluate");
        json.uint(timings.evaluate);
        json.key("tables");
        json.uint(timings.tables);
        json.key("products");
        json.uint(timings.products);
        json.key("outer");
        json.uint(timings.outer);
        json.key("decompose");
        json.uint(timings.decompose);
        json.key("inner_tables");
        json.uint(timings.inner_tables);
        json.key("inner");
        json.uint(timings.inner);
        json.end();
        json.key("prove_muls");
        json.uint(prove_muls);
        json.key("verify_muls");
        json.uint(verify_muls);
        json.end();
    }
    json.end();

    let text = json.finish();
    if let Some(path) = json_path {
        let written = std::fs::write(&path, text.as_bytes());
        match written {
            Ok(()) => println!("\njson     : {path}"),
            Err(error) => println!("\njson     : writing {path} failed: {error}"),
        }
    }
}

fn profile_name() -> &'static str {
    if cfg!(debug_assertions) {
        "debug"
    } else {
        "release (optimized)"
    }
}

fn features_name() -> &'static str {
    if cfg!(feature = "mul-count") {
        " + mul-count"
    } else {
        ""
    }
}
