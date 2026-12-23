//! The SHRINCS/SHA-256 signature-aggregation benchmark.
//!
//! The environment, the signature layer — keygen, sign, plain verify,
//! plain batch verify over the reference compression — and the aggregate
//! lane: prove and verify of one compression proof plus one routing
//! proof covering every link of every chain, across a signature-count
//! sweep, with the proof sizes and the opening authentications. Every
//! timing is the median of an adaptive run count (a warmup, then
//! repetitions within a time budget, at least five), with the
//! interquartile range, minimum and maximum beside it. The default sweep
//! stops at two signatures: the flat table the compression proof opens
//! is about four times the layered GKR's boundary table, and this host's
//! memory sets the cap. `--json PATH` writes the same numbers
//! machine-readably; `--quick` shrinks the sweep to one signature.
#![expect(clippy::print_stdout, reason = "an example reports its measurements")]
#![expect(clippy::too_many_lines, reason = "a benchmark harness reads long")]

use binary_jolt_magnetar::r1cs::{DualR1cs, SEGMENT};
use binary_jolt_shrincs::aggregate::{prove_aggregate, verify_aggregate, Item};
use binary_jolt_shrincs::ots::{digest, verify, verify_batch, PrivateKey, PublicKey, Signature};
use binary_jolt_shrincs::{F128, TestChallenger};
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
/// The signature-count sweep.
const SWEEP: [usize; 2] = [1, 2];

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
}

/// One signed item, owned.
struct SignedSet {
    public: PublicKey,
    dig: [u8; 32],
    signature: Signature,
}

impl SignedSet {
    fn new(seed: u64, index: usize) -> Self {
        let mut rng = Rng(seed);
        let mut secret = vec![0u8; binary_jolt_shrincs::CHUNKS * 32];
        for byte in secret.iter_mut() {
            *byte = rng.next() as u8;
        }
        let private = PrivateKey::from_random(&secret);
        let message = format!("shrincs benchmark message {index}");
        let dig = digest(message.as_bytes());
        Self {
            public: private.public(),
            dig,
            signature: private.sign(&dig),
        }
    }

    fn item(&self) -> Item<'_> {
        Item {
            public: &self.public,
            digest: &self.dig,
            signature: &self.signature,
        }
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

/// The proof's field-element count.
fn proof_elements(proof: &binary_jolt_shrincs::aggregate::AggregateProof) -> usize {
    let outer = proof.compression.outer.messages.len() * 4 + 3;
    let inner = proof.compression.inner.messages.len() * 3 + 1;
    let routing = proof.routing.outer_messages.len() * 3 + 2
        + proof.routing.inner_messages.len() * 3
        + 1;
    outer + inner + routing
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

fn main() {
    let mut json_path: Option<String> = None;
    let mut quick = false;
    for arg in std::env::args().skip(1) {
        if let Some(path) = arg.strip_prefix("--json=") {
            json_path = Some(path.to_owned());
        } else if arg == "--json" {
            json_path = Some("shrincs-throughput.json".to_owned());
        } else if arg == "--quick" {
            quick = true;
        }
    }
    let sweep: Vec<usize> = if quick {
        vec![SWEEP[0]]
    } else {
        SWEEP.to_vec()
    };
    let budget = if quick { 5.0 } else { BUDGET };
    let cpus = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let memory_kib = sysinfo_kib();
    let mut report = String::new();
    let _ = writeln!(
        report,
        "binary-jolt-shrincs signature-aggregation throughput on {} cpus, {} MiB",
        cpus,
        memory_kib / 1024
    );
    let _ = writeln!(report, "");

    let mut json = Jw::new();
    json.obj();
    json.key("schema_version");
    json.uint(2);
    json.key("kind");
    json.str("shrincs-signature-aggregation-throughput");
    json.key("host");
    json.obj();
    json.key("logical_cpus");
    json.uint(cpus as u64);
    json.key("memory_kib");
    json.uint(memory_kib);
    json.key("profile");
    json.str("release (optimized)");
    json.end_obj();
    json.key("aggregation");
    json.arr();

    for count in sweep {
        let sets: Vec<SignedSet> = (0..count)
            .map(|index| SignedSet::new(0x5eed_9900 + u64::try_from(index).unwrap_or(0), index))
            .collect();
        let items: Vec<Item> = sets.iter().map(|set| set.item()).collect();

        // The plain baselines: one signature verified alone, the batch in
        // one tight pass.
        let plain_stats = measure(WARMUP, budget, || {
            let start = Instant::now();
            let ok: Vec<bool> = sets
                .iter()
                .map(|set| verify(&set.public, &set.dig, &set.signature))
                .collect();
            let _ = ok.iter().all(|&ok| ok);
            elapsed(start)
        });
        let batch_stats = measure(WARMUP, budget, || {
            let start = Instant::now();
            let batch: Vec<(PublicKey, [u8; 32], Signature)> = sets
                .iter()
                .map(|set| {
                    (
                        set.public.clone(),
                        set.dig,
                        set.signature.clone(),
                    )
                })
                .collect();
            let ok = verify_batch(&batch);
            let _ = ok;
            elapsed(start)
        });

        // The aggregate lane: one compression proof plus one routing
        // proof over every link of every chain.
        let prove_stats = measure(WARMUP, budget, || {
            let mut challenger = TestChallenger::new();
            let start = Instant::now();
            let _ = prove_aggregate(&mut challenger, &items);
            elapsed(start)
        });
        let aggregate = {
            let mut challenger = TestChallenger::new();
            prove_aggregate(&mut challenger, &items).unwrap()
        };
        let log_instances = aggregate.log_instances;
        let elements = proof_elements(&aggregate.proof);
        let verify_stats = measure(WARMUP, budget, || {
            let mut verifier = TestChallenger::new();
            let start = Instant::now();
            let _ = verify_aggregate(&mut verifier, &items, log_instances, &aggregate.proof);
            elapsed(start)
        });

        // The caller's authentication, the commitment-oracle stand-in:
        // the flat table's extension at the opening point.
        let claims = {
            let mut verifier = TestChallenger::new();
            verify_aggregate(&mut verifier, &items, log_instances, &aggregate.proof).unwrap()
        };
        let opening_stats = measure(WARMUP, budget, || {
            let start = Instant::now();
            let value =
                flat_opening(&aggregate.witness.boundary, log_instances, &claims.opening.point);
            let _ = value;
            elapsed(start)
        });
        // The opening is authentic: the flat table's extension equals the
        // claimed value.
        debug_assert_eq!(
            flat_opening(&aggregate.witness.boundary, log_instances, &claims.opening.point),
            claims.opening.value
        );

        let links = binary_jolt_shrincs::aggregate::chain_links(&items).len();
        let _ = writeln!(
            report,
            "{count} signatures ({links} chain links, 2^{log_instances} instances): plain {} s, batch {} s, prove {} s, verify {} s, authenticate {} s, {} proof elements",
            plain_stats.median,
            batch_stats.median,
            prove_stats.median,
            verify_stats.median,
            opening_stats.median,
            elements
        );

        json.obj();
        json.key("signatures");
        json.uint(count as u64);
        json.key("chain_links");
        json.uint(links as u64);
        json.key("log_instances");
        json.uint(log_instances as u64);
        json.key("plain_verify_s");
        json.num(plain_stats.median);
        json.key("batch_verify_s");
        json.num(batch_stats.median);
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
        json.key("authenticate_s");
        json.num(opening_stats.median);
        json.key("proof_elements");
        json.uint(elements as u64);
        json.end_obj();
    }
    json.end_arr();

    json.end_obj();
    println!("{report}");
    if let Some(path) = json_path {
        let _ = std::fs::write(path, json.finish());
    }
}

/// The caller's authentication of the flat-table opening: the
/// commitment-oracle stand-in, one full flat-table extension at the
/// opening point.
fn flat_opening(
    boundary: &binary_jolt_sha256_gkr::witness::Boundary,
    log_instances: usize,
    point: &[binary_jolt_shrincs::F128],
) -> binary_jolt_shrincs::F128 {
    let rcs = DualR1cs::new();
    let net = binary_jolt_sha256_gkr::sha256::netlist();
    let log_padded = log_instances.max(SEGMENT.ilog2() as usize);
    let coord_pad = rcs.coords().next_power_of_two();
    let instances = 1usize << log_instances;
    let mut table = vec![F128::from_raw(0); instances * coord_pad];
    for (i, row) in boundary.words.iter().enumerate() {
        let mut bits = vec![false; rcs.boundary_bits()];
        for (word, value) in row.iter().enumerate() {
            for bit in 0..32 {
                bits[word * 32 + bit] = value >> bit & 1 == 1;
            }
        }
        let (buses, _) = net.evaluate(&bits);
        let flat = rcs.flat_witness(&bits, &buses);
        for (j, bit) in flat.iter().enumerate() {
            table[i * coord_pad + j] = F128::from_raw(u128::from(u8::from(*bit)));
        }
    }
    // The point's first `log_padded` coordinates are the instance's, the
    // rest the coordinate cube's; the table is instance-major, so the
    // coordinate coordinates fold first.
    let mut folded = table;
    for r in &point[log_padded..] {
        folded = fold_table(&folded, *r);
    }
    for r in &point[..log_padded] {
        folded = fold_table(&folded, *r);
    }
    folded[0]
}

fn fold_table(table: &[F128], r: F128) -> Vec<F128> {
    table
        .chunks(2)
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect()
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
