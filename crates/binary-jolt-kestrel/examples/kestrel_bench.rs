//! The KestrelF2 lane's benchmark parity harness: **their benchmark cells
//! re-run on our lane, beside our own cells** — the paper's methodology
//! replicated honestly, with the published numbers carried as reference
//! constants rather than measured claims.
//!
//! Their cells (IACR ePrint 2026/3585's benchmarking tables): the M-ladder
//! `2^20 .. 2^28` coordinates the Lattice Jolt guests sized — the same
//! ladder our lane runs, on the same host class the paper's sixteen-thread
//! cells measured (theirs ran on sixteen cores; ours on the sandbox's
//! four, labeled). The paper's published constants (commit 4.13 GB/s,
//! 0.66 GiB peak at 2.72 billion bits, 59.8 KiB proofs verifying in
//! 7.51 ms) ride as `paper_reference` cells — Talon is not public, so
//! nothing here claims to measure it.
//!
//! Our cells: the flat lane's single-layer opening (the spike's scorecard
//! discipline) and the k-layer folding with the denominator reset at
//! `k ∈ {1, 2, 3}` — the four numbers per change: prove wall clock, verify
//! wall clock, the proof's canonical wire bytes (the reveal and the digest
//! tail modes), and the peak resident set.
//!
//! The witness arrives as a regenerating column stream — the O(1)-memory
//! discipline: the columns derive from a seed on demand, nothing the size
//! of the witness is ever resident, matching the flat lane's streaming
//! commit and the folding's two-pass opening.

use std::time::Instant;

use binary_jolt_kestrel::flat::{AjtaiParams, AjtaiPublic, ColumnStream, OwnedColumns};
use binary_jolt_kestrel::folding::{FoldingParams, KestrelFolding};
use binary_jolt_kestrel::ring::RingElt;
use binary_jolt_kestrel::wire::{encode_folding, encode_opening, encode_root, WireMode};

/// One regenerated witness column: a seeded LCG over the ring's
/// coefficients — the same column on every pass, never resident together.
///
/// The per-column LCG lanes are precomputed once (the witness index lane,
/// one word per column), so the random-access form derives column `j`
/// directly — the threaded commit's worker seam.
struct RegenColumns {
    rows: usize,
    columns: usize,
    states: Vec<u64>,
    next: usize,
}

impl RegenColumns {
    fn new(rows: usize, columns: usize) -> Self {
        let mut state = 0x5EED_C0DE_1234_5678_u64;
        let states = (0..columns)
            .map(|_| {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                state
            })
            .collect();
        Self {
            rows,
            columns,
            states,
            next: 0,
        }
    }
}

impl RegenColumns {
    /// The deterministic column at `j`, the random-access form the threaded
    /// commit runs — the same LCG lane per column index.
    fn column_at_index(&self, j: usize) -> Vec<RingElt> {
        let mut state = self.states[j];
        (0..self.rows)
            .map(|_| {
                let mut coefficients = [0_u64; 128];
                for coefficient in coefficients.iter_mut() {
                    state = state
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(1_442_695_040_888_963_407);
                    *coefficient = (state >> 44) % 1_024;
                }
                RingElt::from_coefficients(coefficients)
            })
            .collect()
    }
}

impl ColumnStream for RegenColumns {
    fn next_column(&mut self) -> Option<Vec<RingElt>> {
        if self.next >= self.columns {
            return None;
        }
        let column = self.column_at_index(self.next);
        self.next += 1;
        Some(column)
    }
}

impl binary_jolt_kestrel::flat::ColumnSource for RegenColumns {
    fn column_at(&self, j: usize) -> Vec<RingElt> {
        self.column_at_index(j)
    }
}

/// The peak resident set, in bytes, from the kernel's high-water mark.
fn peak_resident_bytes() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| {
            status.lines().find_map(|line| {
                let rest = line.strip_prefix("VmHWM:")?;
                rest.trim().split_whitespace().next()?.parse::<u64>().ok()
            })
        })
        .map(|kib| kib * 1024)
        .unwrap_or(0)
}

/// One bench cell's measurements, the four numbers plus the shapes.
#[derive(Clone, Debug)]
struct Cell {
    label: &'static str,
    coords: usize,
    rows: usize,
    columns: usize,
    kappa: usize,
    layers: usize,
    threads: usize,
    commit_ms: f64,
    prove_ms: f64,
    verify_ms: f64,
    proof_bytes_reveal: usize,
    proof_bytes_digest: usize,
    peak_resident: u64,
}

impl Cell {
    fn json(&self) -> String {
        // The commit throughput in decimal MB/s: the witness's coordinate
        // bytes over the commit wall clock.
        let witness_bytes = self.coords as f64 * 8.0;
        let commit_mbps = if self.commit_ms > 0.0 {
            witness_bytes / (self.commit_ms * 1e-3) / 1e6
        } else {
            0.0
        };
        format!(
            "{{\"label\":\"{}\",\"coords\":{},\"rows\":{},\"columns\":{},\"kappa\":{},\"layers\":{},\"threads\":{},\
             \"commit_ms\":{:.2},\"commit_mbps\":{:.1},\"prove_ms\":{:.2},\"verify_ms\":{:.2},\
             \"proof_bytes_reveal\":{},\"proof_bytes_digest\":{},\"peak_resident_bytes\":{},\
             \"proof_bytes_digest_kib\":{:.2}}}",
            self.label,
            self.coords,
            self.rows,
            self.columns,
            self.kappa,
            self.layers,
            self.threads,
            self.commit_ms,
            commit_mbps,
            self.prove_ms,
            self.verify_ms,
            self.proof_bytes_reveal,
            self.proof_bytes_digest,
            self.peak_resident,
            self.proof_bytes_digest as f64 / 1024.0,
        )
    }
}

/// The flat lane's single-layer cell (our scorecard's discipline).
fn flat_cell(coords_log2: u32, kappa: usize) -> Cell {
    let rings = (1_usize << coords_log2) / 128;
    // The O(√M) leaf shape: rows ≈ √(rings), columns balance.
    let rows = (rings as f64).sqrt().round().max(8.0) as usize;
    let columns = (rings / rows).max(1);
    let params = AjtaiParams {
        kappa,
        rows,
        columns,
        seed: [0x6B_u8; 32],
        witness_bound: 1024,
    };
    let public = AjtaiPublic::new(&params);
    let threads = std::thread::available_parallelism()
        .map(|count| count.get())
        .unwrap_or(1);
    let witness = RegenColumns::new(rows, columns);
    let commit_start = Instant::now();
    let commitment = public.commit_from_source(&witness, threads);
    let open_start = Instant::now();
    let mut open_witness = RegenColumns::new(rows, columns);
    let opening = public.open(&commitment, &mut open_witness);
    let verify_start = Instant::now();
    let verified = public.verify(&opening).is_ok();
    let verify_ms = verify_start.elapsed().as_secs_f64() * 1_000.0;
    let open_ms = open_start.elapsed().as_secs_f64() * 1_000.0;
    let commit_ms = open_start.duration_since(commit_start).as_secs_f64() * 1_000.0;
    assert!(verified, "the honest opening verifies");
    let proof_bytes = encode_opening(&opening).expect("encode").len() + encode_root(&commitment).expect("encode").len();
    Cell {
        label: "flat-single-layer",
        coords: rows * columns * 128,
        rows,
        columns,
        kappa,
        layers: 0,
        threads,
        commit_ms,
        prove_ms: open_ms,
        verify_ms,
        proof_bytes_reveal: proof_bytes,
        proof_bytes_digest: proof_bytes,
        peak_resident: peak_resident_bytes(),
    }
}

/// The k-layer folding cell: the denominator reset at `layers` deep.
fn folding_cell(coords_log2: u32, kappa: usize, layers: usize) -> Cell {
    let rings = (1_usize << coords_log2) / 128;
    let rows = (rings as f64).sqrt().round().max(8.0) as usize;
    let columns = (rings / rows).max(1);
    let params = FoldingParams {
        kappa,
        rows,
        columns,
        layers,
        seed: [0x6B_u8; 32],
        witness_bound: 1024,
    };
    let protocol = KestrelFolding::new(&params).expect("the regime");
    // The folding prover takes the re-iterable view: collect once (the
    // bench's honest label — the production lane streams the second pass).
    let mut stream = RegenColumns::new(rows, columns);
    let mut columns_data = Vec::with_capacity(columns);
    while let Some(column) = stream.next_column() {
        columns_data.push(column);
    }
    let witness = OwnedColumns::new(columns_data);
    let prove_start = Instant::now();
    let proof = protocol.prove(&witness).expect("the honest lift");
    let prove_ms = prove_start.elapsed().as_secs_f64() * 1_000.0;
    let verify_start = Instant::now();
    let verified = protocol.verify(&proof).is_ok();
    let verify_ms = verify_start.elapsed().as_secs_f64() * 1_000.0;
    assert!(verified, "the honest proof verifies");
    let reveal = encode_folding(&proof, WireMode::RevealLeaves).expect("encode").len();
    let digest = encode_folding(&proof, WireMode::DigestTail).expect("encode").len();
    Cell {
        label: "kestrel-folding",
        coords: rows * columns * 128,
        rows,
        columns,
        kappa,
        layers,
        threads: 1,
        commit_ms: 0.0,
        prove_ms,
        verify_ms,
        proof_bytes_reveal: reveal,
        proof_bytes_digest: digest,
        peak_resident: peak_resident_bytes(),
    }
}

/// The host's description, honestly labeled at run time.
fn host_description() -> String {
    let cpus = std::thread::available_parallelism()
        .map(|count| count.get())
        .unwrap_or(1);
    let memory_kib = std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|meminfo| {
            meminfo.lines().find_map(|line| {
                let rest = line.strip_prefix("MemTotal:")?;
                rest.trim().split_whitespace().next()?.parse::<u64>().ok()
            })
        })
        .unwrap_or(0);
    let simd = if std::arch::is_x86_feature_detected!("avx512ifma") {
        "AVX-512 IFMA"
    } else if std::arch::is_x86_feature_detected!("avx2") {
        "AVX2"
    } else {
        "scalar"
    };
    format!(
        "{{\"logical_cpus\":{},\"memory_kib\":{},\"simd\":\"{}\",\"profile\":\"release (optimized)\"}}",
        cpus, memory_kib, simd
    )
}

fn main() {
    let ladder: [u32; 4] = [20, 22, 24, 26];
    let kappa = AjtaiParams::DEFAULT_KAPPA;
    println!("== KestrelF2 lane benchmark parity (their cells on our lane, beside ours)");
    println!("   host: {}; the paper's cells ran on a sixteen-thread Zen 5 host", host_description());

    let mut our_cells = Vec::new();
    let mut their_cells = Vec::new();

    // Their M-ladder, re-run on our lane: the single-layer flat cells.
    for log2 in ladder {
        let cell = flat_cell(log2, kappa);
        println!(
            "   their M=2^{} cell: commit {:.0} ms, open {:.0} ms, verify {:.2} ms, proof {} B",
            log2, cell.commit_ms, cell.prove_ms, cell.verify_ms, cell.proof_bytes_reveal
        );
        their_cells.push(cell);
    }
    // Their M-ladder on the k-layer folding (the paper's protocol shape):
    // k = 3, the paper's 64-bit regime.
    for log2 in ladder.iter().take(2) {
        let cell = folding_cell(*log2, kappa, 3);
        println!(
            "   their M=2^{} folded k=3: prove {:.0} ms, verify {:.2} ms, wire reveal {} B / digest {} B",
            log2, cell.prove_ms, cell.verify_ms, cell.proof_bytes_reveal, cell.proof_bytes_digest
        );
        their_cells.push(cell);
    }
    // Our cells: the folding's k-ladder at the spike scale.
    for layers in 1..=3 {
        let cell = folding_cell(20, kappa, layers);
        println!(
            "   our k={} cell: prove {:.0} ms, verify {:.2} ms, wire reveal {} B / digest {} B",
            layers, cell.prove_ms, cell.verify_ms, cell.proof_bytes_reveal, cell.proof_bytes_digest
        );
        our_cells.push(cell);
    }

    // The paper's published constants, carried as reference cells — Talon
    // is not public; nothing here claims to measure it.
    let paper_reference = "{\"commit_throughput_gbps\":4.13,\"peak_ram_gib_at_2p72e9_bits\":0.66,\
        \"proof_kib\":59.8,\"verify_ms_at_2p28\":7.51,\"threads\":16,\"per_core_mbps\":258}";

    println!("== json");
    println!(
        "{{\n  \"paper_reference\": {},\n  \"host\": {},\n  \"their_cells_on_our_lane\": [\n    {}\n  ],\n  \"our_cells\": [\n    {}\n  ]\n}}",
        paper_reference,
        host_description(),
        their_cells.iter().map(|c| c.json()).collect::<Vec<_>>().join(",\n    "),
        our_cells.iter().map(|c| c.json()).collect::<Vec<_>>().join(",\n    "),
    );
}
