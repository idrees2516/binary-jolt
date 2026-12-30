//! The Omelette lane's benchmark parity harness: the paper's headline
//! configuration re-run on this lane, with the paper's published numbers
//! carried as reference constants.
//!
//! The paper's headline (IACR ePrint 2026/1102, Section 6): 32,768 distinct
//! messages under eight-slot keys with a modified compression function —
//! aggregation reduced the signature payload from 185.63 MB to 7.57 MB
//! (a factor of 24.51), aggregation took 111.55 s, verifying the individual
//! signatures took 0.56 s and verifying the aggregate 4.15 s, on sixteen
//! cores. Those cells ride here as `paper_reference` constants — the
//! implementation they measured is not this one, so nothing here claims to
//! measure it. Our cells run the same ladder shape on this host (two cores,
//! AVX-512 with the carry-less multiply kernel): payload before and after,
//! aggregation and verification wall clock, the per-pair ceiling, and the
//! recursion's shrink factors.

use std::time::Instant;

use binary_jolt_omelette::field::F128;
use binary_jolt_omelette::hash::message_digest;
use binary_jolt_omelette::omelette::{aggregate, verify, Params};
use binary_jolt_omelette::signature::{keygen, sign, Policy, Signature};
use rayon::prelude::*;

/// The paper's published reference constants.
const PAPER: PaperReference = PaperReference {
    pairs: 32_768,
    raw_payload_mb: 185.63,
    aggregate_mb: 7.57,
    reduction_factor: 24.51,
    aggregation_s: 111.55,
    individual_verify_s: 0.56,
    aggregate_verify_s: 4.15,
    threads: 16,
    per_signature_b: 5_665,
    ceiling_per_pair_b: 25.83,
};

struct PaperReference {
    pairs: usize,
    raw_payload_mb: f64,
    aggregate_mb: f64,
    reduction_factor: f64,
    aggregation_s: f64,
    individual_verify_s: f64,
    aggregate_verify_s: f64,
    threads: usize,
    per_signature_b: usize,
    ceiling_per_pair_b: f64,
}

fn env_usize(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn env_u32(name: &str, default: u32) -> u32 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

/// One signed batch of `pairs` pairs under the benchmark policy.
fn signed_batch(pairs: usize, policy: Policy) -> (
    Vec<(F128, [u8; 32])>,
    Vec<usize>,
    Vec<Signature>,
    Vec<F128>,
    usize,
) {
    let keys = pairs.div_ceil(policy.slots);
    let messages: Vec<String> = (0..pairs)
        .into_par_iter()
        .map(|i| format!("omelette bench message {i}"))
        .collect();
    // The keys, signed in parallel across the pool.
    let per_key = policy.slots;
    let key_seeds: Vec<[u8; 32]> = (0..keys)
        .map(|k| {
            let mut seed = [0_u8; 32];
            seed[..8].copy_from_slice(&(k as u64).to_le_bytes());
            seed
        })
        .collect();
    let results: Vec<(usize, F128, usize, Vec<(String, Signature)>)> = key_seeds
        .into_par_iter()
        .enumerate()
        .map(|(k, seed)| {
            let (pk, mut sk) = keygen(seed, policy);
            let mut signed = Vec::with_capacity(per_key);
            let mut used = 0_usize;
            for i in 0..per_key {
                let global = k * per_key + i;
                if global >= pairs {
                    break;
                }
                let sig = sign(&mut sk, messages[global].as_bytes(), policy)
                    .expect("the budget covers the bench");
                signed.push((messages[global].clone(), sig));
                used += 1;
            }
            (k, pk, used, signed)
        })
        .collect();
    let mut list = Vec::with_capacity(pairs);
    let mut slots = Vec::with_capacity(pairs);
    let mut signatures = Vec::with_capacity(pairs);
    let mut public_keys = Vec::with_capacity(keys);
    for (k, pk, _, signed) in results.into_iter() {
        let _ = k;
        public_keys.push(pk);
        for (message, sig) in signed {
            list.push((pk, message_digest(message.as_bytes())));
            slots.push(sig.slot);
            signatures.push(sig);
        }
    }
    let raw_words = signatures
        .iter()
        .map(|sig| {
            sig.locations.len()
                + sig.slot_siblings.iter().map(|v| v.len()).sum::<usize>()
                + sig.pk_siblings.len()
                + 1
        })
        .sum::<usize>();
    (list, slots, signatures, public_keys, raw_words * 16)
}

/// The proof's wire size: every word sixteen bytes, per call the sketch,
/// the circuit, the column fold, the stages, the tail, plus the direct
/// table.
fn proof_bytes(proof: &binary_jolt_omelette::omelette::AggregateProof) -> usize {
    let mut words = 0_usize;
    for call in &proof.calls {
        words += call.sketch.len();
        words += call.circuit.rounds.len() * 4 + 3;
        words += 2 + call.column_extension.len();
        for stage in &call.stages {
            words += stage.halves.len() + 2 + stage.extension.len();
        }
        words += call.tail.len();
    }
    words += proof.direct.len();
    words * 16
}

fn main() {
    let policy = Policy::BENCH;
    // The tuning overrides: the sweep varies the local error, the keep
    // denominator and the direct threshold without recompiling.
    let params = Params {
        kappa: env_u32("OMELETTE_KAPPA", Params::BENCH.kappa),
        stages_l: env_usize("OMELETTE_STAGES", Params::BENCH.stages_l),
        direct_m: env_usize("OMELETTE_DIRECT", Params::BENCH.direct_m),
        keep_denominator: env_usize("OMELETTE_KEEP", Params::BENCH.keep_denominator),
    };
    let host = rayon::current_num_threads();
    println!("== Omelette lane benchmark parity (our cells on this host, their constants carried)");
    println!("   host: {} threads; the paper's cells ran on {} threads", host, PAPER.threads);
    println!("   policy: {} slots, {} locations, {} selected per digest", policy.slots, policy.locations, policy.subset);
    println!("   paper reference: {} pairs, {:.2} MB -> {:.2} MB ({:.2}x), aggregation {:.2} s, aggregate verify {:.2} s",
        PAPER.pairs, PAPER.raw_payload_mb, PAPER.aggregate_mb, PAPER.reduction_factor,
        PAPER.aggregation_s, PAPER.aggregate_verify_s);
    println!();
    let ladder: Vec<usize> = std::env::var("OMELETTE_LADDER")
        .ok()
        .and_then(|v| {
            let cells: Vec<usize> = v.split(',').filter_map(|c| c.parse().ok()).collect();
            (!cells.is_empty()).then_some(cells)
        })
        .unwrap_or_else(|| vec![1 << 10, 1 << 12, 1 << 15]);
    let mut json_cells = String::new();
    for &pairs in &ladder {
        let cell = run_cell(pairs, policy, params);
        println!("   n={:>6}: raw {:>9.2} MB -> agg {:>8.2} MB ({:>5.2}x), agg {:>6.2} s, verify {:>6.2} s, {:.2} B/pair, {} calls",
            pairs, cell.raw_mb, cell.agg_mb, cell.reduction, cell.agg_s, cell.verify_s,
            cell.per_pair_b, cell.calls);
        json_cells.push_str(&format!(
            "{{\"pairs\":{},\"raw_bytes\":{},\"agg_bytes\":{},\"reduction\":{:.4},\"agg_s\":{:.4},\"verify_s\":{:.4},\"per_pair_b\":{:.3},\"calls\":{},\"individual_verify_s\":{:.4},\"sign_s\":{:.4}}},",
            pairs, cell.raw_bytes, cell.agg_bytes, cell.reduction, cell.agg_s, cell.verify_s,
            cell.per_pair_b, cell.calls, cell.individual_verify_s, cell.sign_s
        ));
    }
    println!();
    println!("== json");
    println!("{{");
    println!("  \"paper_reference\": {{\"pairs\":{},\"raw_mb\":{:.2},\"agg_mb\":{:.2},\"reduction\":{:.2},\"agg_s\":{:.2},\"individual_verify_s\":{:.2},\"agg_verify_s\":{:.2},\"threads\":{},\"per_signature_b\":{},\"ceiling_per_pair_b\":{:.2}}},",
        PAPER.pairs, PAPER.raw_payload_mb, PAPER.aggregate_mb, PAPER.reduction_factor,
        PAPER.aggregation_s, PAPER.individual_verify_s, PAPER.aggregate_verify_s,
        PAPER.threads, PAPER.per_signature_b, PAPER.ceiling_per_pair_b);
    println!("  \"host\": {{\"threads\":{}}},", host);
    println!("  \"our_cells\": [{}]", json_cells.trim_end_matches(','));
    println!("}}");
}

struct Cell {
    raw_bytes: usize,
    agg_bytes: usize,
    reduction: f64,
    agg_s: f64,
    verify_s: f64,
    per_pair_b: f64,
    calls: usize,
    individual_verify_s: f64,
    sign_s: f64,
    raw_mb: f64,
    agg_mb: f64,
}

fn run_cell(pairs: usize, policy: Policy, params: Params) -> Cell {
    let t0 = Instant::now();
    let (list, slots, signatures, _public_keys, raw_bytes) = signed_batch(pairs, policy);
    let sign_s = t0.elapsed().as_secs_f64();
    // The individual verification ground truth, on a slice.
    let t1 = Instant::now();
    let sample = signatures.len().min(256);
    for i in 0..sample {
        let message = format!("omelette bench message {i}");
        debug_assert!(binary_jolt_omelette::signature::verify(
            list[i].0,
            message.as_bytes(),
            &signatures[i],
            policy
        ));
    }
    let individual = t1.elapsed().as_secs_f64() / sample as f64 * pairs as f64;
    // The aggregation.
    let t2 = Instant::now();
    let proof = aggregate(&list, &slots, &signatures, policy, params);
    let agg_s = t2.elapsed().as_secs_f64();
    let agg_bytes = proof_bytes(&proof);
    let t3 = Instant::now();
    let accepted = verify(&list, &slots, &proof, policy, params);
    let verify_s = t3.elapsed().as_secs_f64();
    assert!(accepted, "the honest aggregate must verify");
    let reduction = raw_bytes as f64 / agg_bytes as f64;
    Cell {
        raw_bytes,
        agg_bytes,
        reduction,
        agg_s,
        verify_s,
        per_pair_b: agg_bytes as f64 / pairs as f64,
        calls: proof.calls.len(),
        individual_verify_s: individual,
        sign_s,
        raw_mb: raw_bytes as f64 / (1024.0 * 1024.0),
        agg_mb: agg_bytes as f64 / (1024.0 * 1024.0),
    }
}
