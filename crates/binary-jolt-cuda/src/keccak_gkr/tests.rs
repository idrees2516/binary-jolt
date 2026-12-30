#![expect(clippy::unwrap_used, reason = "tests")]

use binary_jolt_keccak::Shape;
use binary_jolt_keccak::{
    prove, prove_with_backend, OutputClaim, PermutationStatement, ProverBackend, Witness,
};
use binary_jolt_transcript::LaneKeccak;
use jolt_field::F128;
use jolt_transcript::{prover_transcript, FieldTranscript, ProverState};

use super::KeccakGkrBackend;
use crate::device::{Device, Shape as ArenaShape, BITZ_FRONT};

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

// keep: (c) the two routing corners stay distinct even when they share a transpose block.
#[test]
#[ignore = "requires CUDA"]
fn shared_output_lanes_match_padded_corners() {
    for (log, count) in [(9, 4), (11, 4), (19, 258)] {
        let shape = Shape::new(log, 12).unwrap();
        let low: Vec<_> = (0..log - 1)
            .map(|i| F128::from_raw(7 + i as u128))
            .collect();
        let mut dense = inputs(count);
        let second = dense.pop().unwrap();
        let sponge = (log > 9).then_some(1);
        let bytes = KeccakGkrBackend::arena_bytes(shape, Some(dense.len()), sponge).unwrap();
        let mut plan = ArenaShape::new(log as u32, 1, vec![]);
        let slot = plan.table::<u8>(bytes, BITZ_FRONT..=BITZ_FRONT).unwrap();
        let device = Device::new(0, &plan).unwrap();
        let arena = device.begin().unwrap().reserve(slot, bytes).unwrap();
        let (backend, lanes) =
            KeccakGkrBackend::shared(shape, &[&dense, &[second]], &low, arena).unwrap();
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
        if log == 19 {
            assert_eq!(backend.geometry.extent.groups.stored, 3);
            let point = [low, vec![F128::from_raw((0x9876 << 64) | 0x1234)]].concat();
            compare_wrapper(backend.shape(), &dense, point, |_| backend);
        }
    }
}
