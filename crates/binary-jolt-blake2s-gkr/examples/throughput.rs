// keep: (c) Throughput of the BLAKE2s compression netlist's layered GKR reduction.
//! The crate's proper throughput measurements.
//!
//! Two sections, in order: the environment (host, build, the netlist's layer
//! widths) and the end-to-end reduction over a batch sweep with per-phase
//! attribution. Every timing is the median of an adaptive run count (a warmup,
//! then repetitions within a time budget, at least five), with the interquartile
//! range, minimum and maximum beside it. `--json PATH` writes the same numbers
//! machine-readably; `--quick` shrinks the sweep for smoke runs. The packed RMFE
//! kernel's own measurements belong to the shared crate's report
//! (`docs/reports/sha256-netlist-throughput.md`); this harness measures the
//! BLAKE2s family's end-to-end reduction through the generalized entry points.
#![expect(clippy::print_stdout, reason = "an example reports its measurements")]
#![expect(clippy::too_many_lines, reason = "a benchmark harness reads long")]

use binary_jolt_blake2s_gkr::blake2s::{
    netlist as build_netlist, netlist_carry_hint as build_hint_netlist,
};
use binary_jolt_blake2s_gkr::blake3;
use binary_jolt_blake2s_gkr::chain::message_chain;
use binary_jolt_blake2s_gkr::{
    generate_honest, generate_honest_blake3_chunk, generate_honest_carry_hint,
    generate_honest_chain, generate_honest_wide, generate_honest_wide_carry_hint, prove,
    prove_blake3, prove_carry_hint, prove_timed, prove_wide, prove_wide_carry_hint, verify,
    verify_blake3, verify_carry_hint, verify_wide, verify_wide_carry_hint, CompressInput,
};
use binary_jolt_sha256_gkr::TestChallenger;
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
/// The batch sweep, in powers of two.
const SWEEP: [usize; 6] = [2, 3, 4, 6, 8, 10];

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

    fn compress_input(&mut self, last: bool) -> CompressInput {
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
            t: self.next(),
            last,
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

/// The repetition count that fits the budget at an estimated per-run time.
fn reps_for(estimate_s: f64, budget: f64) -> usize {
    if estimate_s <= 0.0 {
        return MAX_REPS;
    }
    let reps = (budget / estimate_s).ceil() as usize;
    reps.clamp(MIN_REPS, MAX_REPS)
}

/// Warm up, estimate, then time the repetitions of one closure.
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

/// One proof's field element count.
fn proof_elements(proof: &binary_jolt_blake2s_gkr::Proof) -> usize {
    proof
        .layers
        .iter()
        .map(|l| l.messages.len() * 4 + l.buses.len() + 3)
        .sum::<usize>()
        + proof.boundary.messages.len() * 3
        + 1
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

/// The process's high-water resident size, in KiB, or zero where the
/// platform has no procfs.
fn peak_rss_kib() -> u32 {
    #[cfg(target_os = "linux")]
    {
        let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                let kib: String = rest.chars().filter(|c| c.is_ascii_digit()).collect();
                if let Ok(kib) = kib.parse() {
                    return kib;
                }
            }
        }
    }
    0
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
    let sweep: Vec<usize> = if quick { vec![2, 3] } else { SWEEP.to_vec() };
    let budget = if quick { 5.0 } else { BUDGET };
    let mut rng = Rng(2027);

    let (cpu, procs, mem_kib) = host_info();
    let net = build_netlist();
    println!("binary-jolt-blake2s-gkr throughput");
    println!(
        "  host     : {cpu}, {procs} logical CPUs, {} MiB",
        mem_kib / 1024
    );
    println!(
        "  build    : profile {}, one thread, {}",
        if cfg!(debug_assertions) {
            "debug"
        } else {
            "release (optimized)"
        },
        std::env::args()
            .next()
            .unwrap_or_default()
            .rsplit('/')
            .next()
            .unwrap_or("throughput")
    );
    println!(
        "  netlist  : depth {}, {} ANDs, boundary {} words padding to the {}-word table ({} word coordinates), layers (gates/pad): {}",
        net.depth(),
        net.and_count(),
        net.boundary_words,
        net.boundary_pad(),
        net.boundary_log(),
        net.layers
            .iter()
            .map(|l| format!("{}/{}", l.gates.len(), l.gates.len().next_power_of_two()))
            .collect::<Vec<_>>()
            .join(", ")
    );
    println!(
        "  method   : warmup then adaptive repetitions within {budget:.0} s (at least {MIN_REPS}, at most {MAX_REPS}), medians with IQR, min and max"
    );

    let mut json = Jw::new();
    json.key("schema_version");
    json.uint(1);
    json.key("kind");
    json.str("blake2s-netlist-throughput");
    json.key("host");
    json.obj();
    json.key("cpu");
    json.str(&cpu);
    json.key("logical_cpus");
    json.uint(procs as u64);
    json.key("memory_kib");
    json.uint(mem_kib);
    json.end();
    json.key("netlist");
    json.obj();
    json.key("depth");
    json.uint(net.depth() as u64);
    json.key("and_gates");
    json.uint(net.and_count() as u64);
    json.key("boundary_words");
    json.uint(net.boundary_words as u64);
    json.key("boundary_pad_words");
    json.uint(net.boundary_pad() as u64);
    json.key("boundary_word_log");
    json.uint(net.boundary_log() as u64);
    json.key("layers");
    json.arr();
    for layer in &net.layers {
        json.obj();
        json.key("gates");
        json.uint(layer.gates.len() as u64);
        json.key("pad");
        json.uint(layer.gates.len().next_power_of_two() as u64);
        json.end();
    }
    json.end();
    json.end();

    // The reduction end to end.
    println!("\nthe reduction end to end (prove and verify):");
    json.key("reduction");
    json.arr();
    for &log_instances in &sweep {
        let n = 1usize << log_instances;
        let inputs: Vec<CompressInput> = (0..n).map(|i| rng.compress_input(i + 1 == n)).collect();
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
        let opening_coords = build_netlist().boundary_log() + log_instances;

        // One instrumented run for the phase attribution.
        let mut instrumented = TestChallenger::new();
        let (_, timings) = match prove_timed(&mut instrumented, log_instances, &witness) {
            Ok(pair) => pair,
            Err(_) => std::process::exit(1),
        };
        let total_ns: u128 = u128::from(timings.evaluate)
            + u128::from(timings.boundary)
            + timings
                .layers
                .iter()
                .map(|l| {
                    u128::from(l.weight)
                        + u128::from(l.forms)
                        + u128::from(l.products)
                        + u128::from(l.rounds)
                        + u128::from(l.buses)
                })
                .sum::<u128>();
        let pct = |ns: u64| 100.0 * ns as f64 / total_ns as f64;

        println!(
            "  2^{log_instances} instances ({n}), heaviest layer {:>9} cells:",
            n * net
                .layers
                .iter()
                .map(|l| l.gates.len().next_power_of_two())
                .max()
                .unwrap_or(0)
        );
        println!("    witness  : {witness_s:.3} s (generation, once)");
        println!("    prove    : {}", line("s", &prove_t));
        println!("    verify   : {}", line("s", &verify_t));
        println!(
            "    rate     : {:.1} compressions per prove-second",
            n as f64 / prove_t.median
        );
        println!("    proof    : {elements} field elements, opening {opening_coords} coordinates");
        println!(
            "    phases   : evaluate {:.1}%, boundary {:.1}%, layers:",
            pct(timings.evaluate),
            pct(timings.boundary)
        );
        for (top, l) in timings.layers.iter().enumerate() {
            println!(
                "      layer {}: weight {:.1}%, forms {:.1}%, packed products {:.1}%, rounds {:.1}%, buses {:.1}%",
                net.depth() - top,
                pct(l.weight),
                pct(l.forms),
                pct(l.products),
                pct(l.rounds),
                pct(l.buses)
            );
        }

        json.obj();
        json.key("log_instances");
        json.uint(log_instances as u64);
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
        json.key("compressions_per_prove_second");
        json.num(n as f64 / prove_t.median);
        json.key("proof_elements");
        json.uint(elements as u64);
        json.key("opening_coordinates");
        json.uint(opening_coords as u64);
        json.key("phases_ns");
        json.obj();
        json.key("evaluate");
        json.uint(timings.evaluate);
        json.key("boundary");
        json.uint(timings.boundary);
        json.key("layers");
        json.arr();
        for l in &timings.layers {
            json.obj();
            json.key("weight");
            json.uint(l.weight);
            json.key("forms");
            json.uint(l.forms);
            json.key("products");
            json.uint(l.products);
            json.key("rounds");
            json.uint(l.rounds);
            json.key("buses");
            json.uint(l.buses);
            json.end();
        }
        json.end();
        json.end();
        json.end();
    }
    json.end();

    // The carry-hint variant: the depth-1 netlist of the carry-hint zerocheck.
    println!("\nthe carry-hint variant, depth 1 (prove and verify):");
    let hint_net = build_hint_netlist();
    println!(
        "  netlist  : depth {}, {} ANDs, boundary {} words padding to the {}-word table ({} word coordinates)",
        hint_net.depth(),
        hint_net.and_count(),
        hint_net.boundary_words,
        hint_net.boundary_pad(),
        hint_net.boundary_log()
    );
    json.key("carry_hint");
    json.arr();
    for &log_instances in &sweep {
        let n = 1usize << log_instances;
        let inputs: Vec<CompressInput> = (0..n).map(|i| rng.compress_input(i + 1 == n)).collect();
        let witness = match generate_honest_carry_hint(log_instances, &inputs) {
            Ok(witness) => witness,
            Err(error) => {
                println!("  witness generation failed: {error:?}");
                std::process::exit(1);
            }
        };
        let prove_t = measure(WARMUP, budget, || {
            let mut prover = TestChallenger::new();
            let start = Instant::now();
            match prove_carry_hint(&mut prover, log_instances, &witness) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let mut verifier = TestChallenger::new();
        let proof = match prove_carry_hint(&mut verifier, log_instances, &witness) {
            Ok(proof) => proof,
            Err(_) => std::process::exit(1),
        };
        let verify_t = measure(WARMUP, budget, || {
            let mut verifier = TestChallenger::new();
            let start = Instant::now();
            match verify_carry_hint(log_instances, &proof, &mut verifier) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let elements = proof_elements(&proof);
        println!(
            "  2^{log_instances} instances ({n}): prove {}, verify {}, {:.1} compressions per prove-second, {elements} field elements",
            line("s", &prove_t),
            line("s", &verify_t),
            n as f64 / prove_t.median
        );
        json.obj();
        json.key("log_instances");
        json.uint(log_instances as u64);
        json.key("instances");
        json.uint(n as u64);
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
        json.key("compressions_per_prove_second");
        json.num(n as f64 / prove_t.median);
        json.key("proof_elements");
        json.uint(elements as u64);
        json.end();
    }
    json.end();

    // The BLAKE3 chunk family on the same template.
    println!("\nthe BLAKE3 chunk family (prove and verify):");
    let blake3_net = blake3::netlist();
    println!(
        "  netlist  : depth {}, {} ANDs, boundary {} words padding to the {}-word table ({} word coordinates)",
        blake3_net.depth(),
        blake3_net.and_count(),
        blake3_net.boundary_words,
        blake3_net.boundary_pad(),
        blake3_net.boundary_log()
    );
    json.key("blake3");
    json.arr();
    for &log_instances in sweep.iter().take(4) {
        let n = 1usize << log_instances;
        let inputs: Vec<blake3::CompressInput> = (0..n)
            .map(|i| {
                let mut cv = [0u32; 8];
                for (j, word) in cv.iter_mut().enumerate() {
                    *word = (rng.next() as u32).wrapping_add(j as u32);
                }
                blake3::CompressInput {
                    cv,
                    block: std::array::from_fn(|k| (rng.next() as u32).wrapping_add(k as u32)),
                    t: 0,
                    len: 64,
                    flags: if i + 1 == n {
                        blake3::CHUNK_START | blake3::CHUNK_END
                    } else {
                        0
                    },
                }
            })
            .collect();
        let witness = match generate_honest_blake3_chunk(log_instances, &inputs) {
            Ok(witness) => witness,
            Err(error) => {
                println!("  witness generation failed: {error:?}");
                std::process::exit(1);
            }
        };
        let prove_t = measure(WARMUP, budget, || {
            let mut prover = TestChallenger::new();
            let start = Instant::now();
            match prove_blake3(&mut prover, log_instances, &witness) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let mut verifier = TestChallenger::new();
        let proof = match prove_blake3(&mut verifier, log_instances, &witness) {
            Ok(proof) => proof,
            Err(_) => std::process::exit(1),
        };
        let verify_t = measure(WARMUP, budget, || {
            let mut verifier = TestChallenger::new();
            let start = Instant::now();
            match verify_blake3(log_instances, &proof, &mut verifier) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let elements = proof_elements(&proof);
        println!(
            "  2^{log_instances} instances ({n}): prove {}, verify {}, {:.1} compressions per prove-second, {elements} field elements",
            line("s", &prove_t),
            line("s", &verify_t),
            n as f64 / prove_t.median
        );
        json.obj();
        json.key("log_instances");
        json.uint(log_instances as u64);
        json.key("instances");
        json.uint(n as u64);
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
        json.key("compressions_per_prove_second");
        json.num(n as f64 / prove_t.median);
        json.key("proof_elements");
        json.uint(elements as u64);
        json.end();
    }
    json.end();

    // The chained multi-block ABI: one proof covering a sixteen-block chain.
    println!("\nthe chained multi-block ABI (one proof, a sixteen-block chain):");
    json.key("chain");
    json.obj();
    {
        let blocks = 16usize;
        let message: Vec<u8> = (0..blocks * 64).map(|b| (b % 251) as u8).collect();
        let mut h0 = binary_jolt_blake2s_gkr::blake2s::IV;
        h0[0] ^= 0x0101_0000 ^ 32;
        let chain = message_chain(h0, &message);
        let witness = match generate_honest_chain(4, std::slice::from_ref(&chain)) {
            Ok(witness) => witness,
            Err(error) => {
                println!("  witness generation failed: {error:?}");
                std::process::exit(1);
            }
        };
        let prove_t = measure(WARMUP, budget, || {
            let mut prover = TestChallenger::new();
            let start = Instant::now();
            match prove(&mut prover, 4, &witness) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let mut verifier = TestChallenger::new();
        let proof = match prove(&mut verifier, 4, &witness) {
            Ok(proof) => proof,
            Err(_) => std::process::exit(1),
        };
        let verify_t = measure(WARMUP, budget, || {
            let mut verifier = TestChallenger::new();
            let start = Instant::now();
            match verify(4, &proof, &mut verifier) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let elements = proof_elements(&proof);
        println!(
            "  {blocks} blocks, one proof: prove {}, verify {}, {:.1} blocks per prove-second, {elements} field elements",
            line("s", &prove_t),
            line("s", &verify_t),
            blocks as f64 / prove_t.median
        );
        json.key("blocks");
        json.uint(blocks as u64);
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
        json.key("blocks_per_prove_second");
        json.num(blocks as f64 / prove_t.median);
        json.key("proof_elements");
        json.uint(elements as u64);
    }
    json.end();

    // The u64 arm: BLAKE2b and EIP-152's BLAKE2F on the wide family —
    // the record netlist, then the depth-1 carry-hint netlist, the same
    // sweep and the same medians, the u64 half of the BitZ-versus-carry-hint
    // comparison the optimization-patterns report records.
    println!("\nthe u64 arm: BLAKE2b, record netlist (prove and verify):");
    let wide_net = binary_jolt_blake2s_gkr::wide::netlist();
    println!(
        "  netlist  : depth {}, {} ANDs, boundary {} table words (419 u64 words, paired) padding to the {}-word table ({} word coordinates)",
        wide_net.depth(),
        wide_net.and_count(),
        wide_net.boundary_words,
        wide_net.boundary_pad(),
        wide_net.boundary_log()
    );
    json.key("blake2b");
    json.arr();
    for &log_instances in sweep.iter().take(4) {
        let n = 1usize << log_instances;
        let inputs: Vec<binary_jolt_blake2s_gkr::wide::CompressInput> = (0..n)
            .map(|i| {
                binary_jolt_blake2s_gkr::wide::CompressInput {
                    cv: std::array::from_fn(|w| {
                        rng.next().wrapping_add(u64::try_from(w).unwrap_or(0))
                    }),
                    block: std::array::from_fn(|w| {
                        rng.next().wrapping_add(u64::try_from(w * 0x100 + i).unwrap_or(0))
                    }),
                    t: 128 * u128::try_from(i + 1).unwrap_or(0),
                    last: i + 1 == n,
                }
            })
            .collect();
        let witness = match generate_honest_wide(log_instances, &inputs) {
            Ok(witness) => witness,
            Err(error) => {
                println!("  witness generation failed: {error:?}");
                std::process::exit(1);
            }
        };
        let prove_t = measure(WARMUP, budget, || {
            let mut prover = TestChallenger::new();
            let start = Instant::now();
            match prove_wide(&mut prover, log_instances, &witness) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let mut verifier = TestChallenger::new();
        let proof = match prove_wide(&mut verifier, log_instances, &witness) {
            Ok(proof) => proof,
            Err(_) => std::process::exit(1),
        };
        let verify_t = measure(WARMUP, budget, || {
            let mut verifier = TestChallenger::new();
            let start = Instant::now();
            match verify_wide(log_instances, &proof, &mut verifier) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let elements = proof_elements(&proof);
        println!(
            "  2^{log_instances} instances ({n}): prove {}, verify {}, {:.1} compressions per prove-second, {elements} field elements",
            line("s", &prove_t),
            line("s", &verify_t),
            n as f64 / prove_t.median
        );
        json.obj();
        json.key("log_instances");
        json.uint(log_instances as u64);
        json.key("instances");
        json.uint(n as u64);
        json.key("prove_s");
        json.num(prove_t.median);
        json.key("prove_iqr_s");
        json.num(prove_t.p75 - prove_t.p25);
        json.key("verify_s");
        json.num(verify_t.median);
        json.key("verify_iqr_s");
        json.num(verify_t.p75 - verify_t.p25);
        json.key("compressions_per_prove_second");
        json.num(n as f64 / prove_t.median);
        json.key("proof_elements");
        json.uint(elements as u64);
        json.end();
    }
    json.end();

    println!("\nthe u64 arm: BLAKE2b, depth-1 carry-hint netlist (prove and verify):");
    let hint_net = binary_jolt_blake2s_gkr::wide::netlist_carry_hint();
    println!(
        "  netlist  : depth {}, {} ANDs, boundary {} table words (611 u64 words, paired) padding to the {}-word table ({} word coordinates)",
        hint_net.depth(),
        hint_net.and_count(),
        hint_net.boundary_words,
        hint_net.boundary_pad(),
        hint_net.boundary_log()
    );
    json.key("blake2b_carry_hint");
    json.arr();
    for &log_instances in sweep.iter().take(4) {
        let n = 1usize << log_instances;
        let inputs: Vec<binary_jolt_blake2s_gkr::wide::CompressInput> = (0..n)
            .map(|i| {
                binary_jolt_blake2s_gkr::wide::CompressInput {
                    cv: std::array::from_fn(|w| {
                        rng.next().wrapping_add(u64::try_from(w).unwrap_or(0))
                    }),
                    block: std::array::from_fn(|w| {
                        rng.next().wrapping_add(u64::try_from(w * 0x100 + i).unwrap_or(0))
                    }),
                    t: 128 * u128::try_from(i + 1).unwrap_or(0),
                    last: i + 1 == n,
                }
            })
            .collect();
        let witness = match generate_honest_wide_carry_hint(log_instances, &inputs) {
            Ok(witness) => witness,
            Err(error) => {
                println!("  witness generation failed: {error:?}");
                std::process::exit(1);
            }
        };
        let prove_t = measure(WARMUP, budget, || {
            let mut prover = TestChallenger::new();
            let start = Instant::now();
            match prove_wide_carry_hint(&mut prover, log_instances, &witness) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let mut verifier = TestChallenger::new();
        let proof = match prove_wide_carry_hint(&mut verifier, log_instances, &witness) {
            Ok(proof) => proof,
            Err(_) => std::process::exit(1),
        };
        let verify_t = measure(WARMUP, budget, || {
            let mut verifier = TestChallenger::new();
            let start = Instant::now();
            match verify_wide_carry_hint(log_instances, &proof, &mut verifier) {
                Ok(_) => elapsed(start),
                Err(_) => f64::NAN,
            }
        });
        let elements = proof_elements(&proof);
        println!(
            "  2^{log_instances} instances ({n}): prove {}, verify {}, {:.1} compressions per prove-second, {elements} field elements",
            line("s", &prove_t),
            line("s", &verify_t),
            n as f64 / prove_t.median
        );
        json.obj();
        json.key("log_instances");
        json.uint(log_instances as u64);
        json.key("instances");
        json.uint(n as u64);
        json.key("prove_s");
        json.num(prove_t.median);
        json.key("prove_iqr_s");
        json.num(prove_t.p75 - prove_t.p25);
        json.key("verify_s");
        json.num(verify_t.median);
        json.key("verify_iqr_s");
        json.num(verify_t.p75 - verify_t.p25);
        json.key("compressions_per_prove_second");
        json.num(n as f64 / prove_t.median);
        json.key("proof_elements");
        json.uint(elements as u64);
        json.end();
    }
    json.end();

    // The port call and the four numbers every change tracks: guest cycles
    // per call (the vectorized port's own invariant against the software
    // baseline it replaces), prover time per compression (the sweep's own
    // medians), peak prover RAM (the process's high-water RSS across the
    // sweeps), and proof size with verifier time (the sweep's). The first
    // and third are this section's own measurements; the second and fourth
    // are the tables above.
    println!("\nthe port call and the four numbers per change:");
    json.key("four_numbers");
    json.obj();
    {
        let blake2s_port = binary_jolt_blake2s_gkr::portcall::software_cycles(
            &binary_jolt_blake2s_gkr::blake2s::Family::BLAKE2S,
        );
        let blake2s_port_chain = binary_jolt_blake2s_gkr::portcall::software_cycles_chain(
            &binary_jolt_blake2s_gkr::blake2s::Family::BLAKE2S,
            16,
        );
        println!(
            "  guest cycles per compression : {} (port) against {} (software baseline), {:.0}x",
            binary_jolt_blake2s_gkr::portcall::PORT_CYCLES,
            blake2s_port,
            blake2s_port / binary_jolt_blake2s_gkr::portcall::PORT_CYCLES
        );
        println!(
            "  guest cycles per 16-block call: {} (port) against {} (software baseline), {:.0}x",
            binary_jolt_blake2s_gkr::portcall::PORT_CYCLES,
            blake2s_port_chain,
            blake2s_port_chain / binary_jolt_blake2s_gkr::portcall::PORT_CYCLES
        );
        let blake2b_port = binary_jolt_blake2s_gkr::wide::software_cycles(
            &binary_jolt_blake2s_gkr::wide::WideFamily::BLAKE2B,
        );
        println!(
            "  guest cycles per BLAKE2b compression: {} (port) against {} (software baseline), {:.0}x",
            binary_jolt_blake2s_gkr::wide::PORT_CYCLES,
            blake2b_port,
            blake2b_port / binary_jolt_blake2s_gkr::wide::PORT_CYCLES
        );
        json.key("wide_port_cycles_per_compression");
        json.uint(binary_jolt_blake2s_gkr::wide::PORT_CYCLES);
        json.key("wide_software_cycles_per_compression");
        json.uint(blake2b_port);
        let peak_rss_kib = peak_rss_kib();
        println!(
            "  peak prover RAM               : {} MiB (VmHWM across the sweeps)",
            peak_rss_kib / 1024
        );
        println!(
            "  proof size and verifier time  : the sweeps' own tables (field elements, verify medians)"
        );
        json.key("port_cycles_per_compression");
        json.uint(binary_jolt_blake2s_gkr::portcall::PORT_CYCLES);
        json.key("software_cycles_per_compression");
        json.uint(blake2s_port);
        json.key("port_cycles_per_sixteen_block_call");
        json.uint(binary_jolt_blake2s_gkr::portcall::PORT_CYCLES);
        json.key("software_cycles_per_sixteen_block_call");
        json.uint(blake2s_port_chain);
        json.key("peak_rss_kib");
        json.uint(u64::from(peak_rss_kib));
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
