#![expect(clippy::unwrap_used, reason = "bounded grinding fixtures")]
use std::ops::Range;

use binary_jolt_transcript::{LaneKeccak, PreparedPow, StockKeccakInspection, LANE_RATE_BYTES};
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::transcript::{BinaryJoltTranscript, Digest256, PreparedTranscript};
use jolt_transcript::{ProverState, Transcript};
use spongefish::SessionId;

use super::{binary_jolt_launch_whir_grind, WhirGrindArgs};
use crate::device::launch::blocks_for;
use crate::device::whir::grind::{grind_cursor_bound, grind_reply, GRIND_BATCH, GRIND_BLOCKS};
use crate::device::{Device, DeviceTable, ProofContext, Shape, TableId};

const SESSION_WORDS: [u64; 4] = [
    742_471_801_862_748_132,
    4_215_496_447_109_533_520,
    13_895_106_855_309_323_883,
    10_558_424_367_370_433_167,
];

fn session_bytes() -> [u8; 32] {
    std::array::from_fn(|i| SESSION_WORDS[i / 8].to_le_bytes()[i % 8])
}

fn accepts(snapshot: &PreparedPow, bits: GrindBits, nonce: u32) -> bool {
    snapshot.check_word(u64::from(nonce)).trailing_zeros() >= u32::from(bits.get())
}

fn native_at(seed: &[u8; 32], extra_words: usize) -> BinaryJoltTranscript {
    let mut transcript = ProverState::<LaneKeccak>::new(
        &SessionId::from_bytes(session_bytes()),
        &jolt_transcript::protocol_tag(b"device-pow-v2"),
    );
    transcript.append(&Digest256(*seed));
    for i in 0..extra_words {
        transcript.append(&(i as u64 + 1));
    }
    transcript
}

fn fixture_at(seed: &[u8; 32], extra_words: usize) -> PreparedPow {
    native_at(seed, extra_words).prepare_pow().unwrap()
}

fn fixture(seed: &[u8; 32]) -> PreparedPow {
    fixture_at(seed, 0)
}

fn stock_at(seed: &[u8; 32], extra_words: usize) -> StockKeccakInspection {
    let mut stock = StockKeccakInspection::new(&session_bytes());
    stock.absorb(&jolt_transcript::protocol_tag(b"device-pow-v2"));
    stock.absorb(seed);
    for i in 0..extra_words {
        stock.absorb(&(i as u64 + 1).to_le_bytes());
    }
    stock
}

const LANES: usize = 25;

struct Tables {
    proof: ProofContext,
    predicate: TableId<u64>,
    control: TableId<u64>,
}

fn tables() -> Tables {
    let mut shape = Shape::new(8, 1, vec![]);
    let predicate = shape.table(LANES, 0..=0).unwrap();
    let control = shape.table(3, 0..=0).unwrap();
    let proof = Device::new(0, &shape).unwrap().begin().unwrap();
    Tables {
        proof,
        predicate,
        control,
    }
}

fn search(
    ctx: &Tables,
    snapshot: &PreparedPow,
    bits: GrindBits,
    range: Range<u64>,
    batch: u32,
) -> Option<u32> {
    let mask = (1u64 << bits.get()) - 1;
    let nonce_word = snapshot.nonce_word_index();
    let blocks = blocks_for(range.end - range.start)
        .unwrap()
        .min(GRIND_BLOCKS);
    let proof = &ctx.proof;
    let predicate = proof.reserve(ctx.predicate, LANES).unwrap();
    let control = proof.reserve(ctx.control, 3).unwrap();
    proof.write_host(&predicate, snapshot.lanes()).unwrap();
    proof
        .write_host(&control, &[range.start, range.end, 0])
        .unwrap();
    let args = WhirGrindArgs {
        predicate: predicate.device().addr() as u64,
        control: control.device_mut().addr() as u64,
        bound: range.end,
        mask,
        nonce_word: nonce_word as u32,
        count_hashes: 1,
        blocks,
        batch,
    };
    let leases = [&predicate, &control]
        .into_iter()
        .map(DeviceTable::ordered_fields)
        .collect::<Vec<_>>();
    proof
        .launch("WHIR grind", leases.iter(), |stream| {
            // SAFETY: the leased inputs span all lanes and control words.
            unsafe { binary_jolt_launch_whir_grind(stream, &raw const args) }
        })
        .unwrap();
    let stats: [u64; 3] = control.to_host().unwrap().try_into().unwrap();
    if range.start == 0 && batch == GRIND_BATCH {
        return grind_reply(range.end, blocks, stats)
            .unwrap()
            .map(|n| u32::try_from(n).unwrap());
    }
    let [cursor, minimum, checks] = stats;
    let checked = range.end - range.start;
    assert!((range.start..=range.end).contains(&minimum));
    assert!(checks <= checked);
    let cursor_bound = grind_cursor_bound(range.clone(), blocks, batch);
    assert!((minimum..=cursor_bound).contains(&cursor));
    if minimum == range.end {
        assert_eq!(checks, checked);
        None
    } else {
        assert!(checks > minimum - range.start);
        Some(u32::try_from(minimum).unwrap())
    }
}
fn check_interval(
    ctx: &Tables,
    seed: &[u8; 32],
    bits: GrindBits,
    range: Range<u64>,
) -> Option<u32> {
    assert!(range.end <= bits.nonce_bound());
    let pow = fixture(seed);
    let expected = range
        .clone()
        .map(|n| n as u32)
        .find(|&n| accepts(&pow, bits, n));
    for batch in [1, 7, 8, 64, 256, 7] {
        assert_eq!(
            search(ctx, &pow, bits, range.clone(), batch),
            expected,
            "{range:?}, batch {batch}"
        );
    }
    expected
}

// keep: (d) the least valid nonce wins across batch races, empty suffixes and the u32 endpoint.
#[test]
#[ignore = "device suite: requires CUDA"]
fn device_grind_nonce_races_and_endpoints() {
    let ctx = tables();
    for extra in 0..=LANE_RATE_BYTES / 8 {
        let seed = [0x93; 32];
        let snapshot = fixture_at(&seed, extra);
        let expected =
            binary_jolt_kernels::oracle::grinding_search(|| stock_at(&seed, extra), 4, 0..2048)
                .unwrap()
                .unwrap();
        for batch in [1, 7, 256] {
            let hit = search(&ctx, &snapshot, GrindBits::new(4).unwrap(), 0..2048, batch);
            assert_eq!(hit, Some(expected), "extra={extra}, batch={batch}");
        }
        for nonce in [0, expected, u32::MAX] {
            assert_eq!(
                snapshot.check_word(u64::from(nonce)),
                binary_jolt_kernels::oracle::grinding_check(stock_at(&seed, extra), nonce)
            );
        }
        let mut successor = stock_at(&seed, extra);
        successor.absorb(&u64::from(expected).to_le_bytes());
        let mut bytes = [0; 8];
        successor.squeeze(&mut bytes);
        assert_eq!(
            u64::from_le_bytes(bytes),
            snapshot.check_word(u64::from(expected))
        );
        let mut live = native_at(&seed, extra);
        live.check_public_grind(4, Some(u64::from(expected)))
            .unwrap();
        assert_eq!(
            binary_jolt_transcript::inspect_prover_lane(&live),
            successor.inspect()
        );
        let actual_next: [u8; 16] = live.verifier_message();
        let mut expected_next = [0; 16];
        successor.squeeze(&mut expected_next);
        assert_eq!(actual_next, expected_next);
        assert_eq!(
            binary_jolt_transcript::inspect_prover_lane(&live),
            successor.inspect()
        );
    }

    let bits1 = GrindBits::new(1).unwrap();
    let bits4 = GrindBits::new(4).unwrap();
    let bits14 = GrindBits::new(14).unwrap();
    let bits25 = GrindBits::new(25).unwrap();
    let zero_seed = (0..32)
        .map(|byte| {
            let mut seed = [0; 32];
            seed[0] = byte;
            seed
        })
        .find(|seed| accepts(&fixture(seed), bits1, 0))
        .unwrap();
    assert_eq!(check_interval(&ctx, &zero_seed, bits1, 0..1), Some(0));

    let high_seed = std::array::from_fn(|i| (i as u8).wrapping_mul(37) | 0x80);
    for seed in [[0; 32], [0xff; 32], high_seed] {
        for bits in [bits1, bits4] {
            assert!(check_interval(&ctx, &seed, bits, 0..bits.nonce_bound()).is_some());
        }
        let _ = check_interval(&ctx, &seed, bits4, 0..17);
        let _ = check_interval(&ctx, &seed, bits4, 13..97);
        let shifted = check_interval(&ctx, &seed, bits4, 257..1000);
        assert!(matches!(shifted, Some(nonce) if nonce >= 257));
    }
    // Adjacent lanes can race to publish their hits.
    let mut racing_seed = [0; 32];
    racing_seed[0] = 30;
    assert!(accepts(&fixture(&racing_seed), bits4, 14));
    assert_eq!(check_interval(&ctx, &racing_seed, bits4, 0..64), Some(13));
    // With batch 8 the earliest hit is last in the first warp's claim.
    // Another warp can report 1672 first.
    let bits9 = GrindBits::new(9).unwrap();
    assert!(accepts(&fixture(&[0; 32]), bits9, 1672));
    assert_eq!(
        check_interval(&ctx, &[0; 32], bits9, 1237..1673),
        Some(1492)
    );
    assert!(accepts(&fixture(&[0; 32]), bits14, 16001));
    assert_eq!(
        check_interval(&ctx, &[0; 32], bits14, 15994..16002),
        Some(16001)
    );
    assert_eq!(check_interval(&ctx, &[0; 32], bits25, 0..17), None);
    let mut g25_seed = [0; 32];
    g25_seed[..8].copy_from_slice(&74_849_733u64.to_le_bytes());
    let g25_pow = fixture(&g25_seed);
    assert_eq!(g25_pow.nonce_word_index(), 12);
    assert_eq!(
        g25_pow.check_word(u64::from(u32::MAX)),
        10_406_525_376_627_998_720
    );
    let endpoint = u64::from(u32::MAX)..1u64 << 32;
    assert_eq!(
        check_interval(&ctx, &[0; 32], bits25, endpoint.clone()),
        None
    );
    assert_eq!(
        check_interval(&ctx, &g25_seed, bits25, endpoint),
        Some(u32::MAX)
    );
}
