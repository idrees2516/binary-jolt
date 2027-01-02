//! The real-reducer battery: one honest aggregate per lane reducer, the
//! corruption each reducer's relations must catch, and the statement
//! digest's cross-checked leaf serialization.
//!
//! The reducers are the lane's own arithmetic — the SHA-256 netlist
//! crate's reference compression, the Keccak-f primitive, the Omelette
//! lane's tagged compression — so the honest members here are real
//! statements, and the corrupted ones are exactly the lies the
//! reductions must reject.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_aggproof::aggregate::{self, Mode, ProveError};
use binary_jolt_aggproof::profile::{Member, Profile, StatementReducer};
use binary_jolt_aggproof::reducers::{
    ChunkOpenings, ChunkOpeningsReducer, KeccakPermutationReducer, KeccakPermutationWitness,
    OmeletteChainReducer, OmeletteChainWitness, Sha256CompressionReducer, Sha256Witness,
};
use binary_jolt_aggproof::statement::{AggParams, AggregateStatement};
use binary_jolt_keccak_f::permute_one;
use binary_jolt_omelette::field::F128 as OmeletteF128;
use binary_jolt_omelette::hash::{compress, Tag};
use binary_jolt_sha256_gkr::sha256::compress as sha256_compress;
use binary_jolt_twist::twist::evaluate_table;
use binary_jolt_twist::F128;

const KAPPA: usize = 5;
const SEED: [u8; 32] = [0xC1; 32];

fn params() -> AggParams {
    AggParams {
        kappa: KAPPA,
        seed: SEED,
    }
}

// The SHA-256 witness an honest caller states: the reference
// compression's own schedule and output as the claims.
fn sha256_witness(index: usize) -> Sha256Witness {
    let cv = [
        0x6A09E667 ^ (index as u32),
        0xBB67AE85,
        0x3C6EF372,
        0xA54FF53A,
        0x510E527F,
        0x9B05688C,
        0x1F83D9AB,
        0x5BE0CD19,
    ];
    let block = [
        0x61626300 ^ (index as u32 * 0x0101_0101), // "abc"-derived, indexed
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0x80000000,
    ];
    let trace = sha256_compress(&cv, &block);
    Sha256Witness {
        cv,
        block,
        claimed_w: trace.w,
        claimed_out: trace.out,
    }
}

// The Keccak witness an honest caller states: the primitive's own
// permutation output as the claim.
fn keccak_witness(index: usize) -> KeccakPermutationWitness {
    let mut pre = [0_u64; 25];
    for (lane, word) in pre.iter_mut().enumerate() {
        *word = u64::from(index as u16).wrapping_mul(0x9E37_79B9_7F4A_7C15) + lane as u64;
    }
    let mut post = pre;
    permute_one(&mut post);
    KeccakPermutationWitness { pre, post }
}

// The Omelette chain an honest caller states: the lane's own tagged
// compression carries the links forward.
fn omelette_witness(index: usize) -> OmeletteChainWitness {
    let mut links = Vec::with_capacity(64);
    links.push(OmeletteF128(u128::from(index as u64) | (u128::from(index as u64) << 64)));
    let mut blocks = Vec::with_capacity(63);
    for step in 0..63 {
        let block = OmeletteF128(
            u128::from((step * 31 + index) as u64)
                | (u128::from((step * 17 + index) as u64) << 64),
        );
        let tag = Tag::SlotNode((step % 8) as u8);
        links.push(compress(&tag, links[step], block));
        blocks.push(block);
    }
    OmeletteChainWitness { links, blocks }
}

// The chunk-openings witness an honest continuation fills: the tables
// are real SHA-256 trace words, the values their true evaluations.
fn chunk_witness(index: usize) -> ChunkOpenings {
    let witness = sha256_witness(index);
    let trace = sha256_compress(&witness.cv, &witness.block);
    let cells = 32;
    let mut table = Vec::with_capacity(cells);
    for cell in 0..cells {
        let words = [
            trace.w[cell * 2],
            trace.w[cell * 2 + 1],
            trace.a[cell],
            trace.e[cell],
        ];
        let raw = u128::from(words[0])
            | (u128::from(words[1]) << 32)
            | (u128::from(words[2]) << 64)
            | (u128::from(words[3]) << 96);
        table.push(F128::from_raw(raw));
    }
    let point = vec![
        F128::from_raw(3),
        F128::from_raw(5),
        F128::from_raw(7),
        F128::from_raw(11),
        F128::from_raw(13),
    ];
    let value = evaluate_table(&table, &point).unwrap();
    ChunkOpenings {
        tables: vec![table],
        points: vec![point],
        values: vec![value],
    }
}

fn prove_honest(members: &[Member], profile: Profile) {
    for mode in [Mode::Revealed, Mode::Succinct, Mode::Whir] {
        let outcome = aggregate::prove(mode, &profile, members, &params()).unwrap();
        let statement = outcome.statement;
        let _ = aggregate::verify(&statement, &outcome.proof).unwrap();
        // The statement digest exists for every mode and is deterministic.
        assert_eq!(statement.digest(), statement.digest());
        assert_eq!(statement.digest().len(), 32);
    }
}

// keep: (a) the public contract — every lane reducer's honest members
// aggregate and verify in all three modes.
#[test]
fn honest_lane_members_aggregate_in_every_mode() {
    let sha = Sha256CompressionReducer::new(0x5A);
    let members: Vec<Member> = (0..4).map(|i| sha.reduce(&sha256_witness(i)).unwrap()).collect();
    prove_honest(&members, Sha256CompressionReducer::PROFILE);

    let keccak = KeccakPermutationReducer::new(0x5B);
    let members: Vec<Member> = (0..4)
        .map(|i| keccak.reduce(&keccak_witness(i)).unwrap())
        .collect();
    prove_honest(&members, KeccakPermutationReducer::PROFILE);

    let omelette = OmeletteChainReducer::new(0x5C);
    let members: Vec<Member> = (0..4)
        .map(|i| omelette.reduce(&omelette_witness(i)).unwrap())
        .collect();
    prove_honest(&members, OmeletteChainReducer::PROFILE);

    let chunk = ChunkOpeningsReducer::new(5, 1).unwrap();
    let members: Vec<Member> = (0..4)
        .map(|i| chunk.reduce(&chunk_witness(i)).unwrap())
        .collect();
    prove_honest(&members, chunk.profile());
}

// keep: (b) the corruption contract — a claimed schedule word that lies
// leaves a non-vanishing residual and the prove fails, never the verify.
#[test]
fn a_corrupted_schedule_word_is_refused_at_the_prove() {
    let reducer = Sha256CompressionReducer::new(0x5A);
    let mut members: Vec<Member> = (0..4)
        .map(|i| reducer.reduce(&sha256_witness(i)).unwrap())
        .collect();
    // Corrupt the third member's claimed schedule: round 40's word.
    let mut witness = sha256_witness(2);
    witness.claimed_w[40] ^= 1;
    members[2] = reducer.reduce(&witness).unwrap();
    let error = aggregate::prove(Mode::Revealed, &reducer.profile(), &members, &params())
        .unwrap_err();
    assert!(matches!(error, ProveError::Shout));
}

// keep: (b) the corruption contract — a claimed digest word that lies
// fails the same way.
#[test]
fn a_corrupted_digest_word_is_refused_at_the_prove() {
    let reducer = Sha256CompressionReducer::new(0x5A);
    let mut members: Vec<Member> = (0..4)
        .map(|i| reducer.reduce(&sha256_witness(i)).unwrap())
        .collect();
    let mut witness = sha256_witness(2);
    witness.claimed_out[3] ^= 0x100;
    members[2] = reducer.reduce(&witness).unwrap();
    let error = aggregate::prove(Mode::Revealed, &reducer.profile(), &members, &params())
        .unwrap_err();
    assert!(matches!(error, ProveError::Shout));
}

// keep: (b) the corruption contract — a claimed Keccak output lane that
// lies is refused.
#[test]
fn a_corrupted_keccak_lane_is_refused_at_the_prove() {
    let reducer = KeccakPermutationReducer::new(0x5B);
    let mut members: Vec<Member> = (0..4)
        .map(|i| reducer.reduce(&keccak_witness(i)).unwrap())
        .collect();
    let mut witness = keccak_witness(2);
    witness.post[7] ^= 0x1;
    members[2] = reducer.reduce(&witness).unwrap();
    let error = aggregate::prove(Mode::Revealed, &reducer.profile(), &members, &params())
        .unwrap_err();
    assert!(matches!(error, ProveError::Shout));
}

// keep: (b) the corruption contract — a claimed Omelette link that lies
// breaks the chain relation and is refused.
#[test]
fn a_corrupted_omelette_link_is_refused_at_the_prove() {
    let reducer = OmeletteChainReducer::new(0x5C);
    let mut members: Vec<Member> = (0..4)
        .map(|i| reducer.reduce(&omelette_witness(i)).unwrap())
        .collect();
    let mut witness = omelette_witness(2);
    witness.links[10].0 ^= 1;
    members[2] = reducer.reduce(&witness).unwrap();
    let error = aggregate::prove(Mode::Revealed, &reducer.profile(), &members, &params())
        .unwrap_err();
    assert!(matches!(error, ProveError::Shout));
}

// keep: (b) the seam's own check — an opening value that is not its
// table's evaluation is rejected at the reducer, before any proof.
#[test]
fn a_false_chunk_opening_is_refused_at_the_seam() {
    let chunk = ChunkOpeningsReducer::new(5, 1).unwrap();
    let mut witness = chunk_witness(0);
    witness.values[0] = witness.values[0] + F128::from_raw(1);
    assert!(chunk.reduce(&witness).is_err());
    // The honest shape still packages.
    assert!(chunk.reduce(&chunk_witness(0)).is_ok());
}

// keep: (c) the digest contract — the leaf serialization is pinned by a
// hand-computed vector: one member, one claim, one coordinate, one value.
#[test]
fn the_statement_digest_leaf_is_the_pinned_serialization() {
    use binary_jolt_aggproof::statement::{EvaluationPublic, MemberPublic};
    let statement = AggregateStatement {
        params: params(),
        profile: Profile {
            cells_log: 6,
            residuals_per_member: 2,
            evaluations_per_member: 2,
        },
        digest: [0_u8; 32],
        members: vec![MemberPublic {
            evaluations: vec![EvaluationPublic {
                point: vec![F128::from_raw(0x0102_0304_0506_0708_090A_0B0C_0D0E_0F10)],
                value: F128::from_raw(0x1112_1314_1516_1718_191A_1B1C_1D1E_1F20),
            }],
        }],
    };
    // The digest of a single member is its own leaf: the domain label, the
    // little-endian claim count, the point coordinate and the value, each
    // as 16-byte little-endian words, under Keccak-256.
    // Keccak-256("binary-jolt-aggproof/digest/v1" || LE64(1) || LE128(coord) || LE128(value))
    let expected: [u8; 32] = [
        0x94, 0x2E, 0xBF, 0x60, 0x39, 0x65, 0x5F, 0x20, 0x5A, 0x7A, 0x15, 0xE7, 0x39, 0x97,
        0x47, 0xDF, 0x03, 0x86, 0x2E, 0x6D, 0xB8, 0x3D, 0xFA, 0xFD, 0x60, 0x6F, 0x49, 0xF5,
        0x71, 0xDF, 0xBE, 0xD1,
    ];
    assert_eq!(statement.digest(), expected);
}

// keep: (c) the digest contract — two members differ from one, and a
// changed claim changes the digest.
#[test]
fn the_statement_digest_binds_the_claims() {
    use binary_jolt_aggproof::statement::{EvaluationPublic, MemberPublic};
    let member = |value: u128| MemberPublic {
        evaluations: vec![EvaluationPublic {
            point: vec![F128::from_raw(1), F128::from_raw(2), F128::from_raw(3)],
            value: F128::from_raw(value),
        }],
    };
    let statement = |members: Vec<MemberPublic>| AggregateStatement {
        params: params(),
        profile: Profile {
            cells_log: 6,
            residuals_per_member: 1,
            evaluations_per_member: 1,
        },
        digest: [0_u8; 32],
        members,
    };
    let one = statement(vec![member(7)]);
    let two = statement(vec![member(7), member(7)]);
    let changed = statement(vec![member(8)]);
    assert_ne!(one.digest(), two.digest());
    assert_ne!(one.digest(), changed.digest());
}

// keep: (d) determinism — the same witness reduces to the same member.
#[test]
fn the_lane_reducers_are_deterministic() {
    let sha = Sha256CompressionReducer::new(0x5A);
    let left = sha.reduce(&sha256_witness(1)).unwrap();
    let right = sha.reduce(&sha256_witness(1)).unwrap();
    assert_eq!(left, right);

    let keccak = KeccakPermutationReducer::new(0x5B);
    let left = keccak.reduce(&keccak_witness(1)).unwrap();
    let right = keccak.reduce(&keccak_witness(1)).unwrap();
    assert_eq!(left, right);

    let omelette = OmeletteChainReducer::new(0x5C);
    let left = omelette.reduce(&omelette_witness(1)).unwrap();
    let right = omelette.reduce(&omelette_witness(1)).unwrap();
    assert_eq!(left, right);
}
