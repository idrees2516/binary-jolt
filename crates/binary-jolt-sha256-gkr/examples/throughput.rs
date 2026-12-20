// keep: (c) Throughput of the packed RMFE kernel against the scalar products.
//! Prints the crate's throughput measurements: the RMFE-packed AND-product kernel
//! against the scalar field products at a `2^16`-wide layer, and the end-to-end
//! reduction at small batches. With the `mul-count` feature the kernel's field
//! multiplication counts are printed as well.
#![expect(clippy::print_stdout, reason = "an example reports its measurements")]

use binary_jolt_sha256_gkr::packed;
use binary_jolt_sha256_gkr::sumcheck::{prove, verify};
use binary_jolt_sha256_gkr::{
    generate_honest, CompressInput, TestChallenger, F128, MAX_LOG_INSTANCES,
};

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

    fn words(&mut self, count: usize) -> Vec<u32> {
        (0..count).map(|_| self.next() as u32).collect()
    }
}

fn elapsed(start: std::time::Instant) -> f64 {
    std::time::Instant::now()
        .duration_since(start)
        .as_secs_f64()
}

fn main() {
    let mut rng = Rng(2026);

    // A 2^16-wide layer's product workload: the ANDs of the gate-input forms of
    // 65,536 instance-gate cells.
    let width = 1usize << 16;
    let a = packed::pack_bits(&rng.bits(width));
    let b = packed::pack_bits(&rng.bits(width));

    #[cfg(feature = "mul-count")]
    let _ = F128::take_multiplication_counts();
    let start = std::time::Instant::now();
    let scalar_ones = packed::and_scalar(&packed::unpack_bits(&a), &packed::unpack_bits(&b))
        .iter()
        .filter(|v| **v)
        .count();
    let scalar_time = elapsed(start);
    #[cfg(feature = "mul-count")]
    let scalar_muls = {
        let counts = F128::take_multiplication_counts();
        counts[0] + counts[1] + counts[2] + counts[3]
    };

    #[cfg(feature = "mul-count")]
    let _ = F128::take_multiplication_counts();
    let start = std::time::Instant::now();
    let packed_ones: usize = packed::and_packed_words(&a, &b)
        .iter()
        .map(|word| word.count_ones() as usize)
        .sum();
    let packed_time = elapsed(start);
    #[cfg(feature = "mul-count")]
    let packed_muls = {
        let counts = F128::take_multiplication_counts();
        counts[0] + counts[1] + counts[2] + counts[3]
    };

    assert_eq!(scalar_ones, packed_ones);
    println!("AND products over a 2^16-wide layer:");
    #[cfg(not(feature = "mul-count"))]
    println!("  scalar, one field multiplication per cell : {scalar_time:.3} s");
    #[cfg(feature = "mul-count")]
    println!(
        "  scalar, one field multiplication per cell : {scalar_time:.3} s, {scalar_muls} field multiplications"
    );
    #[cfg(not(feature = "mul-count"))]
    println!("  RMFE-packed, sixteen cells per product    : {packed_time:.3} s");
    #[cfg(feature = "mul-count")]
    println!(
        "  RMFE-packed, sixteen cells per product    : {packed_time:.3} s, {packed_muls} field multiplications"
    );
    #[cfg(feature = "mul-count")]
    println!(
        "  field multiplications per cell           : scalar 1.0, packed {:.3}",
        packed_muls as f64 / width as f64
    );

    // The end-to-end reduction on small batches.
    for log_instances in [2, 3] {
        let inputs = (0..(1usize << log_instances))
            .map(|_| CompressInput {
                cv: {
                    let words = rng.words(8);
                    let mut cv = [0u32; 8];
                    for (i, word) in words.iter().enumerate() {
                        cv[i] = *word;
                    }
                    cv
                },
                block: {
                    let words = rng.words(16);
                    let mut block = [0u32; 16];
                    for (i, word) in words.iter().enumerate() {
                        block[i] = *word;
                    }
                    block
                },
            })
            .collect::<Vec<_>>();
        let witness = match generate_honest(log_instances, &inputs) {
            Ok(witness) => witness,
            Err(_) => std::process::exit(1),
        };
        let mut prover = TestChallenger::new();
        let start = std::time::Instant::now();
        let proof = match prove(&mut prover, log_instances, &witness) {
            Ok(proof) => proof,
            Err(_) => std::process::exit(1),
        };
        let prove_time = elapsed(start);
        let mut verifier = TestChallenger::new();
        let start = std::time::Instant::now();
        let opening = match verify(log_instances, &proof, &mut verifier) {
            Ok(opening) => opening,
            Err(_) => std::process::exit(1),
        };
        let verify_time = elapsed(start);
        let elements: usize = proof
            .layers
            .iter()
            .map(|l| l.messages.len() * 4 + l.buses.len() + 3)
            .sum::<usize>()
            + proof.boundary.messages.len() * 3
            + 1;
        println!(
            "reduction at 2^{log_instances} instances: prove {prove_time:.3} s, verify {verify_time:.3} s, proof {elements} field elements, opening {} coordinates (max batch 2^{MAX_LOG_INSTANCES})",
            opening.point.len()
        );
    }
}
