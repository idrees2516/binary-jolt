// keep: (c) Throughput of the packed RMFE kernel against the scalar products.
// keep: (c) The packed protocol's end-to-end throughput at real batch sizes.
//! Prints the crate's throughput measurements: the RMFE-packed AND-product kernel
//! against the scalar field products at a `2^16`-wide layer, and the end-to-end
//! packed reduction at real batch sizes — batches of hundreds to thousands of
//! compressions, with per-compression amortization. With the `mul-count` feature
//! the kernel's and the reduction's field-multiplication counts are printed as
//! well.
#![expect(clippy::print_stdout, reason = "an example reports its measurements")]

use binary_jolt_sha256_gkr::packed;
use binary_jolt_sha256_gkr::sumcheck::{prove, verify};
#[cfg(feature = "mul-count")]
use binary_jolt_sha256_gkr::F128;
use binary_jolt_sha256_gkr::{
    generate_honest, Challenger, CompressInput, TestChallenger, MAX_LOG_INSTANCES,
};
use std::time::Instant;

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

    fn inputs(&mut self, count: usize) -> Vec<CompressInput> {
        (0..count)
            .map(|_| CompressInput {
                cv: std::array::from_fn(|_| self.next() as u32),
                block: std::array::from_fn(|_| self.next() as u32),
            })
            .collect()
    }
}

fn elapsed(start: Instant) -> f64 {
    Instant::now().duration_since(start).as_secs_f64()
}

/// Reset the multiplication counters, if the feature is on.
#[cfg(feature = "mul-count")]
fn reset_counts() {
    let _ = F128::take_multiplication_counts();
}

/// Read and total the multiplication counters, if the feature is on.
#[cfg(feature = "mul-count")]
fn total_counts() -> u64 {
    let counts = F128::take_multiplication_counts();
    counts[0] + counts[1] + counts[2] + counts[3]
}

fn main() {
    let mut rng = Rng(2026);

    // A 2^16-wide layer's product workload: the ANDs of the gate-input forms of
    // 65,536 instance-gate cells, the kernel the protocol's product polynomial
    // rides.
    let width = 1usize << 16;
    let a = packed::pack_bits(&rng.bits(width));
    let b = packed::pack_bits(&rng.bits(width));

    #[cfg(feature = "mul-count")]
    reset_counts();
    let start = Instant::now();
    let scalar_ones = packed::and_scalar(&packed::unpack_bits(&a), &packed::unpack_bits(&b))
        .iter()
        .filter(|v| **v)
        .count();
    let scalar_time = elapsed(start);
    #[cfg(feature = "mul-count")]
    let scalar_muls = total_counts();

    #[cfg(feature = "mul-count")]
    reset_counts();
    let start = Instant::now();
    let packed_ones: usize = packed::and_packed_words(&a, &b)
        .iter()
        .map(|word| word.count_ones() as usize)
        .sum();
    let packed_time = elapsed(start);
    #[cfg(feature = "mul-count")]
    let packed_muls = total_counts();

    assert_eq!(scalar_ones, packed_ones);
    println!("AND products over a 2^16-wide layer:");
    #[cfg(feature = "mul-count")]
    println!(
        "  scalar, one field multiplication per cell : {scalar_time:.3} s, {scalar_muls} field multiplications"
    );
    #[cfg(not(feature = "mul-count"))]
    println!("  scalar, one field multiplication per cell : {scalar_time:.3} s");
    #[cfg(feature = "mul-count")]
    println!(
        "  RMFE-packed, sixteen cells per product    : {packed_time:.3} s, {packed_muls} field multiplications"
    );
    #[cfg(not(feature = "mul-count"))]
    println!("  RMFE-packed, sixteen cells per product    : {packed_time:.3} s");
    #[cfg(feature = "mul-count")]
    println!(
        "  field multiplications per cell           : scalar 1.0, packed {:.4}",
        packed_muls as f64 / width as f64
    );

    // The end-to-end packed reduction at real batch sizes: the witness, the proof,
    // the verification and the amortized per-compression cost, with the exact
    // field-multiplication counts when the feature is on.
    println!("\nthe packed reduction end to end:");
    println!(
        "  {:>8} {:>10} {:>10} {:>9} {:>14} {:>13} {:>14}",
        "batch", "witness s", "prove s", "verify s", "µs/compress", "proof elems", "openings"
    );
    for log_instances in [8, 10, 12] {
        let inputs = rng.inputs(1usize << log_instances);
        let start = Instant::now();
        let witness = match generate_honest(log_instances, &inputs) {
            Ok(witness) => witness,
            Err(_) => std::process::exit(1),
        };
        let witness_time = elapsed(start);

        let mut prover = TestChallenger::new();
        prover.observe_bytes(b"commitment-digest");
        #[cfg(feature = "mul-count")]
        reset_counts();
        let start = Instant::now();
        let proof = match prove(&mut prover, log_instances, &witness) {
            Ok(proof) => proof,
            Err(_) => std::process::exit(1),
        };
        let prove_time = elapsed(start);
        #[cfg(feature = "mul-count")]
        let prove_muls = total_counts();

        let mut verifier = TestChallenger::new();
        verifier.observe_bytes(b"commitment-digest");
        let start = Instant::now();
        let openings = match verify(log_instances, &proof, &mut verifier) {
            Ok(openings) => openings,
            Err(_) => std::process::exit(1),
        };
        let verify_time = elapsed(start);

        let elements: usize = proof
            .layers
            .iter()
            .flat_map(|layer| layer.groups.iter())
            .map(|group| group.product.len() + group.messages.len() * 4 + group.buses.len() + 3)
            .sum::<usize>()
            + proof
                .boundaries
                .iter()
                .map(|family| family.messages.len() * 3 + family.expansion.len() * 3 + 2)
                .sum::<usize>();
        let microseconds = 1e6 * prove_time / (1u32 << log_instances) as f64;
        println!(
            "  {:>8} {:>10.3} {:>10.3} {:>9.3} {:>14.1} {:>13} {:>14}",
            format!("2^{log_instances}"),
            witness_time,
            prove_time,
            verify_time,
            microseconds,
            elements,
            openings.len()
        );
        #[cfg(feature = "mul-count")]
        println!(
            "           field multiplications: prove {prove_muls}, {:.3} per compression",
            prove_muls as f64 / (1usize << log_instances) as f64
        );
        #[cfg(feature = "mul-count")]
        let _ = MAX_LOG_INSTANCES;
    }
}
