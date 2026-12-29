#![expect(clippy::unwrap_used, reason = "tests")]

use binary_jolt_keccak::Shape;
use binary_jolt_keccak::{
    prove, prove_with_backend, OutputClaim, PermutationStatement, ProverBackend, Witness,
};
use binary_jolt_keccak_gkr::TranscriptPolicy;
use binary_jolt_transcript::LaneKeccak;
use jolt_field::{One, Zero, F128};
use jolt_transcript::{prover_transcript, FieldTranscript, ProverState};

use super::cuda::CudaDriver;
use super::launch::Driver;
use super::KeccakGkrBackend;
use super::KeccakGkrInputs;

type Native = ProverState<LaneKeccak>;

fn native() -> Native {
    prover_transcript::<LaneKeccak>(&[0x36; 32], &[0x42u64; 4])
}

/// `count` deterministic nonzero input states.
fn inputs(count: u64) -> Vec<[u64; 25]> {
    (0..count)
        .map(|g| {
            std::array::from_fn(|lane| {
                (g.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (lane as u64 + 1)).rotate_left(lane as u32)
            })
        })
        .collect()
}

/// An instance point that mixes binary coordinates, whose equality factors multiply the field
/// unit by a constant, with values whose upper 64-bit limb is nonzero.
fn instance(n_log: usize) -> Vec<F128> {
    (0..n_log as u128)
        .map(|i| match i % 4 {
            1 => F128::one(),
            3 => F128::zero(),
            _ => F128::from_raw((0x9876 << 64) | (0x1234 + i)),
        })
        .collect()
}

fn policy() -> TranscriptPolicy {
    TranscriptPolicy {
        label_prefix: Some(7),
        field_prefix: Some(11),
        grind_bits: |_| 0,
    }
}

/// Proves `count` inputs through the wrapper with the CPU and with `backend`, and compares.
fn wrapper_parity(n_log: usize, count: u64, backend: impl Fn(&Witness) -> KeccakGkrBackend) {
    let shape = Shape::new(n_log, 12).unwrap();
    compare_wrapper(shape, &inputs(count), instance(n_log), backend);
}

fn compare_wrapper(
    shape: Shape,
    inputs: &[[u64; 25]],
    point: Vec<F128>,
    backend: impl FnOnce(&Witness) -> KeccakGkrBackend,
) {
    let witness = Witness::generate(shape, inputs).unwrap();
    let output = OutputClaim::of_inputs(shape, inputs, point).unwrap();
    let statement = PermutationStatement::new(shape, output).unwrap();
    let (mut cpu, mut gpu) = (native(), native());
    let (expected, expected_claims) = prove(&mut cpu, &statement, &witness).unwrap();
    let mut backend = backend(&witness);
    let (proof, claims) = prove_with_backend(&mut gpu, &statement, &mut backend).unwrap();
    assert_eq!(proof.messages, expected.messages);
    assert_eq!(proof.nonces, expected.nonces);
    assert_eq!(claims, expected_claims);
    let next: [F128; 2] = [gpu.challenge().unwrap(), cpu.challenge().unwrap()];
    assert_eq!(next[0], next[1]);
}

fn mixed_case(
    n_log: usize,
    driver: Box<dyn Driver>,
) -> (Vec<[u64; 25]>, Vec<F128>, KeccakGkrBackend) {
    let shape = Shape::new(n_log, 12).unwrap();
    let mut dense = inputs(258);
    let sponge = dense.pop().unwrap();
    let backend = KeccakGkrBackend::new(
        driver,
        KeccakGkrInputs::Partitions {
            shape,
            short: Some(&dense),
            sponge: Some(&[sponge]),
        },
    )
    .unwrap();
    assert_eq!(backend.geometry.extent.groups.stored, 3);
    dense.resize(shape.n() / 2, [0; 25]);
    dense.push(sponge);
    // A binary coordinate could give the lone Sponge input zero weight.
    let point = (0..n_log)
        .map(|i| F128::from_raw((0x9876 << 64) | (0x1234 + i as u128)))
        .collect();
    (dense, point, backend)
}

/// Runs the bare GKR reduction at `depth` with the CPU and with `backend`, and compares.
fn gkr_parity(
    n_log: usize,
    depth: usize,
    count: u64,
    backend: impl Fn(Shape, &[[u64; 25]]) -> KeccakGkrBackend,
) {
    let shape = Shape::new(n_log, depth).unwrap();
    let inputs = inputs(count);
    let witness = Witness::generate(shape, &inputs).unwrap();
    let output = OutputClaim::of_inputs(shape, &inputs, instance(n_log)).unwrap();
    let (mut cpu, mut gpu) = (native(), native());
    let expected = binary_jolt_keccak_gkr::prove(&mut cpu, &witness, &output, policy()).unwrap();
    let mut backend = backend(shape, &inputs);
    let (messages, claims, _) =
        binary_jolt_keccak_gkr::prove_with_backend(&mut gpu, &mut backend, &output, policy())
            .unwrap();
    assert_eq!(messages, expected.0, "depth {depth}, {count} inputs");
    assert_eq!(claims, expected.1);
}

// keep: (c) the two routing corners stay distinct even when they share a transpose block.
#[test]
#[ignore = "requires CUDA"]
fn shared_output_lanes_match_padded_corners() {
    for log in [9, 11] {
        let shape = Shape::new(log, 12).unwrap();
        let low: Vec<_> = (0..log - 1)
            .map(|i| F128::from_raw(7 + i as u128))
            .collect();
        let mut dense = inputs(4);
        let second = dense.pop().unwrap();
        let (_, lanes) =
            KeccakGkrBackend::shared(0, shape, &[&dense, &[second]], &low, None).unwrap();
        dense.resize(shape.n() / 2, [0; 25]);
        dense.push(second);
        for (corner, value) in lanes.into_iter().enumerate() {
            let mut point = low.clone();
            point.push(F128::from_raw(corner as u128));
            assert_eq!(
                value,
                OutputClaim::of_inputs(shape, &dense, point).unwrap().lanes
            );
        }
    }
}

fn device_witness(witness: &Witness) -> KeccakGkrBackend {
    KeccakGkrBackend::cuda(0, KeccakGkrInputs::Witness(witness)).unwrap()
}

fn device_inputs(shape: Shape, inputs: &[[u64; 25]]) -> KeccakGkrBackend {
    KeccakGkrBackend::cuda(0, KeccakGkrInputs::Permutations { shape, inputs }).unwrap()
}

// keep: (a) the CUDA kernels match the CPU wrapper proof byte for byte, at sizes the
// sanitizers finish within their time budget
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn cuda_wrapper_matches_cpu_bounded() {
    wrapper_parity(9, 0, device_witness);
    wrapper_parity(9, 512, device_witness);
}

// keep: (a) the CUDA kernels match the CPU wrapper proof byte for byte, up to 2^19 permutations
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn cuda_wrapper_matches_cpu() {
    wrapper_parity(9, 0, device_witness);
    wrapper_parity(9, 512, device_witness);
    wrapper_parity(12, 3000, device_witness);
    wrapper_parity(18, 1 << 18, device_witness);
    wrapper_parity(19, 1 << 19, device_witness);
}

// keep: (d) a sparse Sponge corner beyond the former 2^18 limit retains its joint coordinate
#[test]
#[ignore = "native CUDA suite"]
fn cuda_mixed_partitions_match_cpu_above_log18() {
    let (dense, point, backend) = mixed_case(19, Box::new(CudaDriver::open(0).unwrap()));
    compare_wrapper(backend.shape(), &dense, point, |_| backend);
}

// keep: (c) full CUDA proofs cover the single, odd, and power-of-two segment counts
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn cuda_gkr_matches_cpu_bounded() {
    for depth in [1, 3, 24] {
        gkr_parity(9, depth, 300, device_inputs);
    }
    gkr_parity(9, 8, 257, device_inputs);
}

// keep: (c) the CUDA layer kernels agree with the CPU on a partial input block and an odd fold row
#[test]
#[ignore = "native CUDA sanitizer suite"]
fn cuda_gkr_matches_cpu_bounded_sanitizer() {
    gkr_parity(9, 8, 257, device_inputs);
}

// keep: (c) the CUDA kernels on every segmentation
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn cuda_gkr_matches_cpu_across_depths() {
    for depth in [1, 2, 3, 4, 6, 8, 12, 24] {
        gkr_parity(10, depth, 1000, device_inputs);
    }
    gkr_parity(14, 2, 9000, device_inputs);
}
