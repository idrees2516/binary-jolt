// keep: (c) Throughput of the family's layered GKR reduction.
//! The crate's proper throughput measurements.
//!
//! Two sections, in order: the environment (host, build, each member's
//! netlist layer widths) and the end-to-end reduction over a batch sweep —
//! witness generation, prove and verify — for every family member:
//! BLAKE2s, BLAKE3 and a BLAKE2F round row. Every timing is the median of an
//! adaptive run count (a warmup, then repetitions within a time budget, at
//! least five), with the interquartile range, minimum and maximum beside it.
//! `--json PATH` writes the same numbers machine-readably; `--quick` shrinks
//! the sweep for smoke runs.
#![expect(clippy::print_stdout, reason = "an example reports its measurements")]
#![expect(clippy::too_many_lines, reason = "a benchmark harness reads long")]
#![expect(clippy::unwrap_used, reason = "the harness fails by panicking")]

use binary_jolt_blake_family_gkr::blake2b::RoundInput;
use binary_jolt_blake_family_gkr::blake2s::CompressInput;
use binary_jolt_blake_family_gkr::blake3::CompressInput as Blake3Input;
use binary_jolt_blake_family_gkr::build::{
    blake2f_round_netlist, blake2s_netlist, blake3_netlist,
};
use binary_jolt_blake_family_gkr::domains;
use binary_jolt_blake_family_gkr::witness::{
    blake2f_round_boundary, blake2s_boundary, blake3_boundary,
};
use binary_jolt_word_gkr::netlist::Netlist;
use binary_jolt_word_gkr::sumcheck::{prove, verify};
use binary_jolt_word_gkr::{Boundary, TestChallenger};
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

    fn words32(&mut self, count: usize) -> Vec<u32> {
        (0..count).map(|_| self.next() as u32).collect()
    }

    fn words64(&mut self, count: usize) -> Vec<u64> {
        (0..count).map(|_| self.next()).collect()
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
fn proof_elements(proof: &binary_jolt_word_gkr::sumcheck::Proof) -> usize {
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

/// A minimal JSON writer: objects, arrays, strings and numbers.
struct Jw {
    out: String,
    /// The open containers' kinds: `b'['` arrays, `b'{'` objects.
    kinds: Vec<u8>,
    /// Whether the innermost container already holds an element.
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

/// One member's netlist under measurement.
struct Member {
    name: &'static str,
    unit: &'static str,
    domain: &'static [u8],
    net: Netlist,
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
    let sweep: Vec<usize> = if quick { vec![2, 4] } else { SWEEP.to_vec() };
    let budget = if quick { 5.0 } else { BUDGET };
    let mut rng = Rng(2027);

    let members = [
        Member {
            name: "BLAKE2s",
            unit: "compressions",
            domain: domains::BLAKE2S,
            net: blake2s_netlist().0,
        },
        Member {
            name: "BLAKE3",
            unit: "compressions",
            domain: domains::BLAKE3,
            net: blake3_netlist().0,
        },
        Member {
            name: "BLAKE2F round 11",
            unit: "round rows",
            domain: domains::BLAKE2F_ROUND,
            net: blake2f_round_netlist(11).0,
        },
    ];

    let (cpu, procs, mem_kib) = host_info();
    println!("binary-jolt-blake-family-gkr throughput");
    println!(
        "  host     : {cpu}, {procs} logical CPUs, {} MiB",
        mem_kib / 1024
    );
    println!(
        "  build    : profile {}{}, one thread, {}",
        profile_name(),
        features_name(),
        std::env::args()
            .next()
            .unwrap_or_default()
            .rsplit('/')
            .next()
            .unwrap_or("throughput")
    );
    for member in &members {
        println!(
            "  netlist  : {} — depth {}, {} ANDs, layers (gates/pad): {}",
            member.name,
            member.net.depth(),
            member.net.and_count(),
            member.net
                .layers
                .iter()
                .map(|l| format!("{}/{}", l.gates.len(), l.gates.len().next_power_of_two()))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    println!(
        "  method   : warmup then adaptive repetitions within {budget:.0} s (at least {MIN_REPS}, at most {MAX_REPS}), medians with IQR, min and max"
    );

    let mut json = Jw::new();
    json.key("schema_version");
    json.uint(2);
    json.key("kind");
    json.str("blake-family-netlist-throughput");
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
    json.key("netlists");
    json.arr();
    for member in &members {
        json.obj();
        json.key("member");
        json.str(member.name);
        json.key("depth");
        json.uint(member.net.depth() as u64);
        json.key("and_gates");
        json.uint(member.net.and_count() as u64);
        json.key("layers");
        json.arr();
        for layer in &member.net.layers {
            json.obj();
            json.key("gates");
            json.uint(layer.gates.len() as u64);
            json.key("pad");
            json.uint(layer.gates.len().next_power_of_two() as u64);
            json.end();
        }
        json.end();
        json.end();
    }
    json.end();

    // The reduction end to end, every member over the batch sweep.
    println!("\nthe reduction end to end (prove and verify):");
    json.key("reduction");
    json.arr();
    for member in &members {
        println!("\n  {}", member.name);
        json.obj();
        json.key("member");
        json.str(member.name);
        json.key("sweep");
        json.arr();
        for log_instances in &sweep {
            let n = 1usize << log_instances;
            let witness: Boundary = match member.name {
                "BLAKE2s" => {
                    let inputs: Vec<CompressInput> = (0..n)
                        .map(|i| CompressInput {
                            cv: rng.words32(8).try_into().unwrap(),
                            block: rng.words32(16).try_into().unwrap(),
                            t: i as u64,
                            last: i % 2 == 1,
                        })
                        .collect();
                    blake2s_boundary(*log_instances, &inputs).unwrap()
                }
                "BLAKE3" => {
                    let inputs: Vec<Blake3Input> = (0..n)
                        .map(|i| Blake3Input {
                            cv: rng.words32(8).try_into().unwrap(),
                            block: rng.words32(16).try_into().unwrap(),
                            block_len: 64,
                            counter: i as u64,
                            flags: 0,
                        })
                        .collect();
                    blake3_boundary(*log_instances, &inputs).unwrap()
                }
                _ => {
                    let round = 11;
                    let inputs: Vec<RoundInput> = (0..n)
                        .map(|_| RoundInput {
                            v_in: rng.words64(16).try_into().unwrap(),
                            block: rng.words64(16).try_into().unwrap(),
                            round,
                        })
                        .collect();
                    blake2f_round_boundary(*log_instances, &inputs).unwrap()
                }
            };
            let start = Instant::now();
            let _ = &witness;
            let witness_s = elapsed(start);

            let prove_t = measure(WARMUP, budget, || {
                let mut prover = TestChallenger::new();
                let start = Instant::now();
                match prove(
                    &mut prover,
                    member.domain,
                    *log_instances,
                    &member.net,
                    &witness,
                ) {
                    Ok(_) => elapsed(start),
                    Err(_) => f64::NAN,
                }
            });
            let mut prover = TestChallenger::new();
            let proof = match prove(
                &mut prover,
                member.domain,
                *log_instances,
                &member.net,
                &witness,
            ) {
                Ok(proof) => proof,
                Err(_) => std::process::exit(1),
            };
            let verify_t = measure(WARMUP, budget, || {
                let mut verifier = TestChallenger::new();
                let start = Instant::now();
                match verify(member.domain, *log_instances, &member.net, &proof, &mut verifier) {
                    Ok(_) => elapsed(start),
                    Err(_) => f64::NAN,
                }
            });

            let elements = proof_elements(&proof);
            let opening_coords = *log_instances + member.net.word_bit_vars();

            println!(
                "    2^{log_instances} instances ({n}), heaviest layer {:>9} cells:",
                n * member
                    .net
                    .layers
                    .iter()
                    .map(|l| l.gates.len().next_power_of_two())
                    .max()
                    .unwrap_or(0)
            );
            println!("      witness  : {witness_s:.3} s (generation, once)");
            println!("      prove    : {}", line("s", &prove_t));
            println!("      verify   : {}", line("s", &verify_t));
            println!(
                "      rate     : {:.1} {} per prove-second",
                n as f64 / prove_t.median,
                member.unit
            );
            println!(
                "      proof    : {elements} field elements, opening {opening_coords} coordinates"
            );

            json.obj();
            json.key("log_instances");
            json.uint(*log_instances as u64);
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
            json.key("instances_per_prove_second");
            json.num(n as f64 / prove_t.median);
            json.key("proof_elements");
            json.uint(elements as u64);
            json.key("opening_coordinates");
            json.uint(opening_coords as u64);
            json.end();
        }
        json.end();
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
    ""
}
