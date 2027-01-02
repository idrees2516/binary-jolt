//! The aggregate lane's honesty battery: both modes' acceptance, every
//! tamper the statement and proof surface the battery can reach — including
//! a systematic sweep over every field element of the proof — the shapes the
//! lane rejects, determinism, and the streaming frontier's agreement with
//! the scheduler oracle.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_aggproof::aggregate::{self, Mode};
use binary_jolt_aggproof::challenger::{KeccakSponge, LaneChallenger, Transcript, AGGPROOF_DOMAIN};
use binary_jolt_aggproof::profile::{
    Member, Profile, SplitMix64, StatementReducer, SyntheticReducer,
};
use binary_jolt_aggproof::statement::{AggParams, AggregateStatement};
use binary_jolt_aggproof::{whir, StreamingAggregator};
use binary_jolt_twist::shout::Challenger as ShoutChallenger;
use binary_jolt_twist::F128;

const KAPPA: usize = 5;
const SEED: [u8; 32] = [0xAB; 32];

fn params() -> AggParams {
    AggParams {
        kappa: KAPPA,
        seed: SEED,
    }
}

fn profile(residuals: usize, evaluations: usize, cells_log: usize) -> Profile {
    Profile {
        cells_log,
        residuals_per_member: residuals,
        evaluations_per_member: evaluations,
    }
}

fn members(profile: Profile, count: usize) -> Vec<Member> {
    let reducer = SyntheticReducer::new(profile, 0x5EED);
    (0..count)
        .map(|index| reducer.reduce(&index).unwrap())
        .collect()
}

fn prove(mode: Mode, profile: Profile, members: &[Member]) -> aggregate::ProveOutcome {
    aggregate::prove(mode, &profile, members, &params()).unwrap()
}

fn one() -> F128 {
    F128::from_raw(1)
}

// keep: (a) public contract — both modes accept the honest aggregate, and
// both walks leave their leftovers at the profile's dimensions.
#[test]
fn honest_aggregates_verify_in_both_modes() {
    let profile = profile(2, 2, 6);
    let members = members(profile, 4);
    for mode in [Mode::Revealed, Mode::Succinct] {
        let outcome = prove(mode, profile, &members);
        let leftover = aggregate::verify(&outcome.statement, &outcome.proof).unwrap();
        let shout = leftover.shout.as_ref().unwrap();
        let twist = leftover.twist.as_ref().unwrap();
        // The shout walks the combined cube: log2(4·2) selector rounds
        // plus the 6 member rounds.
        assert_eq!(shout.point.len(), 3 + 6);
        assert_eq!(twist.point.len(), 6);
        assert_eq!(twist.weights.len(), 8);
    }
}

// keep: (a) public contract — a profile of residuals alone or evaluations
// alone proves with the matching walk alone.
#[test]
fn single_walk_profiles_verify() {
    let residual_only = profile(2, 0, 6);
    let outcome = prove(Mode::Succinct, residual_only, &members(residual_only, 2));
    assert!(outcome.proof.twist.is_none());
    let leftover = aggregate::verify(&outcome.statement, &outcome.proof).unwrap();
    assert!(leftover.shout.is_some() && leftover.twist.is_none());

    let evaluation_only = profile(0, 1, 6);
    let outcome = prove(
        Mode::Succinct,
        evaluation_only,
        &members(evaluation_only, 4),
    );
    assert!(outcome.proof.shout.is_none());
    let leftover = aggregate::verify(&outcome.statement, &outcome.proof).unwrap();
    assert!(leftover.twist.is_some() && leftover.shout.is_none());
}

// keep: (e) soundness rejection — a tampered claimed value breaks the
// twist walk's balance.
#[test]
fn tampered_value_is_rejected() {
    let profile = profile(1, 1, 6);
    let outcome = prove(Mode::Succinct, profile, &members(profile, 4));
    let mut statement = outcome.statement.clone();
    statement.members[2].evaluations[0].value += one();
    assert!(aggregate::verify(&statement, &outcome.proof).is_err());
}

// keep: (e) soundness rejection — a tampered twist round message, member
// claim or folded claim breaks the walk.
#[test]
fn tampered_twist_fields_are_rejected() {
    let profile = profile(1, 1, 6);
    let outcome = prove(Mode::Succinct, profile, &members(profile, 4));
    let mut proof = outcome.proof.clone();
    proof.twist.as_mut().unwrap().round_messages[0][1] += one();
    assert!(aggregate::verify(&outcome.statement, &proof).is_err());

    let mut proof = outcome.proof.clone();
    proof.twist.as_mut().unwrap().member_claims[1] += one();
    assert!(aggregate::verify(&outcome.statement, &proof).is_err());

    let mut proof = outcome.proof.clone();
    proof.twist.as_mut().unwrap().folded_claim += one();
    assert!(aggregate::verify(&outcome.statement, &proof).is_err());
}

// keep: (e) soundness rejection — a tampered shout round message or final
// claim breaks the vanishing walk.
#[test]
fn tampered_shout_fields_are_rejected() {
    let profile = profile(2, 1, 6);
    let outcome = prove(Mode::Succinct, profile, &members(profile, 4));
    let mut proof = outcome.proof.clone();
    proof.shout.as_mut().unwrap().messages[0][2] += one();
    assert!(aggregate::verify(&outcome.statement, &proof).is_err());

    let mut proof = outcome.proof.clone();
    proof.shout.as_mut().unwrap().final_claim += one();
    assert!(aggregate::verify(&outcome.statement, &proof).is_err());
}

// keep: (e) soundness rejection — a statement under a different
// commitment digest draws different challenges and the walks fail.
#[test]
fn wrong_digest_is_rejected() {
    let profile = profile(1, 1, 6);
    let outcome = prove(Mode::Succinct, profile, &members(profile, 4));
    let mut digest = outcome.statement.digest;
    digest[0] ^= 0xFF;
    let statement = AggregateStatement {
        digest,
        ..outcome.statement.clone()
    };
    assert!(aggregate::verify(&statement, &outcome.proof).is_err());
}

// keep: (e) soundness rejection — the revealed mode's binding: swapped
// members do not re-derive the statement's commitment.
#[test]
fn revealed_mode_rejects_a_swapped_member() {
    let profile = profile(1, 1, 6);
    let outcome = prove(Mode::Revealed, profile, &members(profile, 4));
    let mut proof = outcome.proof.clone();
    proof.reveal.as_mut().unwrap().swap(0, 1);
    assert!(aggregate::verify(&outcome.statement, &proof).is_err());
}

// keep: (e) soundness rejection — the revealed mode's vanishing binding: a
// revealed residual that does not vanish is rejected before any commitment
// recompute.
#[test]
fn revealed_mode_rejects_a_non_vanishing_residual() {
    let profile = profile(1, 1, 6);
    let outcome = prove(Mode::Revealed, profile, &members(profile, 4));
    let mut proof = outcome.proof.clone();
    proof.reveal.as_mut().unwrap()[1].residuals[0][0] = one();
    assert_eq!(
        aggregate::verify(&outcome.statement, &proof).unwrap_err(),
        aggregate::VerifyError::RevealMismatch
    );
}

// keep: (e) soundness rejection — the prover refuses a false evaluation
// claim: no proof exists.
#[test]
fn the_prover_refuses_a_false_claim() {
    let profile = profile(1, 1, 6);
    let mut lying = members(profile, 4);
    lying[1].evaluations[0].value += one();
    assert_eq!(
        aggregate::prove(Mode::Revealed, &profile, &lying, &params()).unwrap_err(),
        aggregate::ProveError::Twist
    );
}

// keep: (b) shape regression — the lane rejects non-power-of-two member
// counts, non-batchable profiles, and members that miss their profile.
#[test]
fn malformed_shapes_are_rejected() {
    let good = profile(1, 1, 6);
    assert_eq!(
        aggregate::prove(Mode::Succinct, &good, &members(good, 3), &params()).unwrap_err(),
        aggregate::ProveError::Shape
    );

    let empty = profile(0, 0, 6);
    assert_eq!(
        aggregate::prove(Mode::Succinct, &empty, &members(good, 2), &params()).unwrap_err(),
        aggregate::ProveError::Shape
    );

    let odd = profile(3, 1, 6);
    assert!(odd.check_shape().is_err());

    let mut stray = members(good, 2);
    let _ = stray[0].evaluations.pop();
    assert_eq!(
        aggregate::prove(Mode::Succinct, &good, &stray, &params()).unwrap_err(),
        aggregate::ProveError::Shape
    );
}

// keep: (e) soundness rejection — a systematic sweep: flipping any single
// field element of the succinct proof is rejected.
#[test]
fn mutation_sweep_rejects_every_field_flip() {
    let profile = profile(1, 1, 6);
    let outcome = prove(Mode::Succinct, profile, &members(profile, 4));
    let mut mutations = 0_usize;

    let twist_len = outcome.proof.twist.as_ref().unwrap().round_messages.len();
    for round in 0..twist_len {
        for coefficient in 0..3 {
            let mut proof = outcome.proof.clone();
            proof.twist.as_mut().unwrap().round_messages[round][coefficient] += one();
            assert!(aggregate::verify(&outcome.statement, &proof).is_err());
            mutations += 1;
        }
    }
    for index in 0..outcome.proof.twist.as_ref().unwrap().member_claims.len() {
        let mut proof = outcome.proof.clone();
        proof.twist.as_mut().unwrap().member_claims[index] += one();
        assert!(aggregate::verify(&outcome.statement, &proof).is_err());
        mutations += 1;
    }

    let shout_len = outcome.proof.shout.as_ref().unwrap().messages.len();
    for round in 0..shout_len {
        for coefficient in 0..3 {
            let mut proof = outcome.proof.clone();
            proof.shout.as_mut().unwrap().messages[round][coefficient] += one();
            assert!(aggregate::verify(&outcome.statement, &proof).is_err());
            mutations += 1;
        }
    }
    // Six twist rounds · 3 + 4 member claims, eight shout rounds
    // (log₂(4) selector + 6 member) · 3: 46 mutations, every one rejected.
    assert_eq!(mutations, 46);
}

// keep: (d) wire determinism — the same inputs produce the same proof.
#[test]
fn proving_is_deterministic() {
    let profile = profile(2, 2, 6);
    let members = members(profile, 4);
    let first = prove(Mode::Succinct, profile, &members);
    let second = prove(Mode::Succinct, profile, &members);
    assert_eq!(first.proof, second.proof);
    assert_eq!(first.statement, second.statement);
}

// keep: (a) public contract — the streaming frontier mirrors the
// scheduler oracle's structure law and every standing batch verifies.
#[test]
fn streaming_frontier_agrees_with_the_scheduler_and_verifies() {
    let profile = profile(1, 1, 6);
    let members = members(profile, 16);
    let mut aggregator =
        StreamingAggregator::new(params(), profile, [0x5C; 32], Mode::Succinct).unwrap();
    for (index, member) in members.iter().enumerate() {
        aggregator.push(member.clone()).unwrap();
        assert!(
            aggregator.scheduler_agrees(),
            "frontier disagrees with the scheduler after push {index}"
        );
    }
    let metrics = aggregator.metrics();
    // 16 pushes: the scheduler folds 15 times, one standing batch covers
    // all 16 members, and the lane's merges mirror every fold.
    assert_eq!(metrics.pushes, 16);
    assert_eq!(metrics.scheduler.folds, 15);
    assert_eq!(metrics.standing_batches, 1);
    assert_eq!(metrics.standing_members, 16);
    assert_eq!(metrics.retained_members, 16);
    // The walk ledger: 16 singletons plus the merges — eight of size 2,
    // four of size 4, two of size 8, one of size 16 — the binary
    // counter's 16 + 64 = 80 member-walks.
    assert_eq!(metrics.walked_members, 80);
    let frontier = aggregator.frontier();
    assert_eq!(frontier.len(), 1);
    let batch = &frontier[0];
    let leftover = aggregate::verify(&batch.statement, &batch.proof).unwrap();
    assert!(leftover.shout.is_some() && leftover.twist.is_some());
    // The single standing batch at a power-of-two count is the one-shot
    // compact aggregate: the same statement and proof the batch prover
    // produces.
    let outcome = prove(Mode::Succinct, profile, &members);
    assert_eq!(batch.statement, outcome.statement);
    assert_eq!(batch.proof, outcome.proof);
}

// keep: (a) public contract — the non-power-of-two frontier holds one
// batch per set bit and every batch verifies.
#[test]
fn streaming_frontier_at_non_power_of_two_holds_one_batch_per_set_bit() {
    let profile = profile(1, 1, 6);
    let members = members(profile, 11);
    let mut aggregator =
        StreamingAggregator::new(params(), profile, [0x5D; 32], Mode::Revealed).unwrap();
    for member in &members {
        aggregator.push(member.clone()).unwrap();
    }
    assert!(aggregator.scheduler_agrees());
    // 11 = 0b1011: three standing batches over 1, 2 and 8 members.
    let frontier = aggregator.frontier();
    assert_eq!(frontier.len(), 3);
    let sizes: Vec<usize> = frontier.iter().map(|b| b.indices.len()).collect();
    assert_eq!(sizes, vec![1, 2, 8]);
    for batch in &frontier {
        let _ = aggregate::verify(&batch.statement, &batch.proof).unwrap();
    }
}

// keep: (e) soundness rejection — the streaming push refuses a member
// whose residual does not vanish before it reaches a batch.
#[test]
fn streaming_push_refuses_a_non_vanishing_member() {
    let profile = profile(1, 1, 6);
    let mut lying = members(profile, 2);
    lying[1].residuals[0][0] = one();
    let mut aggregator =
        StreamingAggregator::new(params(), profile, [0x5E; 32], Mode::Succinct).unwrap();
    aggregator.push(members(profile, 1).remove(0)).unwrap();
    assert_eq!(
        aggregator.push(lying.remove(1)).unwrap_err(),
        aggregate::ProveError::Shout
    );
}

// keep: (c) ground-truth invariant — the reference reducer's residuals
// vanish and its claims are true evaluations.
#[test]
fn the_reference_reducer_produces_honest_members() {
    let profile = profile(2, 2, 6);
    let reducer = SyntheticReducer::new(profile, 0x51D);
    for index in 0..8_usize {
        let member = reducer.reduce(&index).unwrap();
        assert!(member
            .residuals
            .iter()
            .all(|r| r.iter().all(|c| *c == F128::from_raw(0))));
        for claim in &member.evaluations {
            assert_eq!(
                binary_jolt_twist::twist::evaluate_table(&claim.table, &claim.point),
                Some(claim.value)
            );
        }
    }
    assert_eq!(reducer.profile(), profile);
}

// keep: (c) ground-truth invariant — the deterministic stream is
// reproducible and its field elements are not all zero.
#[test]
fn the_splitmix_stream_is_reproducible() {
    let mut a = SplitMix64::new(7);
    let mut b = SplitMix64::new(7);
    let table_a = a.table(32);
    let table_b = b.table(32);
    assert_eq!(table_a, table_b);
    assert!(table_a.iter().any(|c| *c != F128::from_raw(0)));
}

// keep: (c) ground-truth invariant — the stacked witness is the member-major
// packing of every table, zero-padded to the balanced layout.
#[test]
fn the_stacked_witness_is_the_member_major_packing() {
    use binary_jolt_aggproof::packing::{pack_table, stacked_witness};
    use binary_jolt_kestrel::ring::RingElt;

    let profile = profile(2, 2, 6);
    let members = members(profile, 5);
    let tables = aggregate::all_tables(&members);
    let (params, witness) = stacked_witness(KAPPA, SEED, &tables);
    let expected: Vec<_> = tables.iter().flat_map(|table| pack_table(table)).collect();
    let rows = params.rows;
    assert_eq!(params.columns, expected.len().div_ceil(rows));
    for (index, ring) in expected.iter().enumerate() {
        assert_eq!(
            &witness.columns()[index / rows][index % rows],
            ring,
            "ring {index}"
        );
    }
    for index in expected.len()..rows * params.columns {
        assert_eq!(
            witness.columns()[index / rows][index % rows],
            RingElt::zero()
        );
    }
}

// keep: (c) ground-truth invariant — the bit-column claim equals the
// stacked extension's value at the row point.
#[test]
fn the_bit_column_claim_is_the_cell_extension() {
    let profile = profile(2, 2, 6);
    let members = members(profile, 2);
    let mut rng = SplitMix64::new(0xB1A5);
    let cube_point: Vec<F128> = (0..profile.cells_log).map(|_| rng.field()).collect();
    let index_point: Vec<F128> = (0..whir::padded_tables(&profile, 2).ilog2())
        .map(|_| rng.field())
        .collect();
    let stacked = whir::stacked_cells(&profile, &members);
    let rows = whir::cell_rows(&stacked);
    // Two cells per row: the row count is half the cell count.
    assert_eq!(rows.len(), stacked.len() / 2);
    assert_eq!(
        whir::geometry(&profile, members.len()).log_rows,
        profile.cells_log - 1 + whir::padded_tables(&profile, 2).ilog2() as usize
    );
    let columns = whir::column_values(&rows, &profile, &cube_point, &index_point);
    let mut point = cube_point;
    point.extend_from_slice(&index_point);
    let expected = binary_jolt_twist::shout::evaluate_table(&stacked, &point).unwrap();
    assert_eq!(whir::column_claim(&columns, point[0]), expected);
    // Both halves carry bits: no row has a zero half.
    assert!(columns[128..]
        .iter()
        .any(|value| *value != F128::from_raw(0)));
    assert!(columns[..128]
        .iter()
        .any(|value| *value != F128::from_raw(0)));
}

// keep: (a) public contract — the WHIR mode accepts the honest aggregate,
// leaves no leftovers, and carries no per-member claims.
#[test]
fn whir_mode_accepts_the_honest_aggregate() {
    for profile in [
        profile(2, 2, 6),
        profile(2, 1, 5),
        profile(2, 0, 5),
        profile(0, 2, 5),
    ] {
        let members = members(profile, 4);
        let outcome = prove(Mode::Whir, profile, &members);
        let leftover = aggregate::verify(&outcome.statement, &outcome.proof).unwrap();
        assert!(leftover.shout.is_none() && leftover.twist.is_none());
        assert_eq!(outcome.proof.whir.as_ref().unwrap().columns.len(), 256);
        // The complete mode carries no walk: the binding and the reducing
        // sum-check alone.
        assert!(outcome.proof.shout.is_none() && outcome.proof.twist.is_none());
        let reduce = outcome.proof.reduce.as_ref().unwrap();
        assert_eq!(
            reduce.rounds.len(),
            profile.cells_log + whir::padded_tables(&profile, 4).ilog2() as usize
        );
    }
}

// keep: (e) soundness rejection — the WHIR mode rejects every reachable
// tamper: the reducing rounds, the column claim, the commitment, the
// statement's digest and claims, and a stray field.
#[test]
fn whir_mode_rejects_the_tamper_battery() {
    let profile = profile(2, 2, 6);
    let members = members(profile, 4);
    let outcome = prove(Mode::Whir, profile, &members);
    let tampered =
        |proof: aggregate::AggregateProof| aggregate::verify(&outcome.statement, &proof).is_err();
    let mut proof = outcome.proof.clone();
    proof.reduce.as_mut().unwrap().rounds[0][1] += one();
    assert!(tampered(proof.clone()));
    proof.reduce.as_mut().unwrap().rounds[3][2] += one();
    assert!(tampered(proof));

    let mut proof = outcome.proof.clone();
    proof.whir.as_mut().unwrap().columns[3] += one();
    assert!(tampered(proof.clone()));
    proof.whir.as_mut().unwrap().columns[200] += one();
    assert!(tampered(proof));

    let mut proof = outcome.proof.clone();
    proof.whir.as_mut().unwrap().commitment.root[0] ^= 1;
    assert!(tampered(proof));

    let mut statement = outcome.statement.clone();
    statement.digest[0] ^= 1;
    assert!(aggregate::verify(&statement, &outcome.proof).is_err());
    let mut statement = outcome.statement.clone();
    statement.members[1].evaluations[0].value += one();
    assert!(aggregate::verify(&statement, &outcome.proof).is_err());

    // A stray walk field is rejected outright.
    let mut proof = outcome.proof.clone();
    proof.reduce = None;
    assert!(aggregate::verify(&outcome.statement, &proof).is_err());
}

// keep: (e) soundness rejection — a committed witness with one non-zero
// residual cell fails the reducing sum-check's closing, as does a member
// whose claimed value is not its table's evaluation.
#[test]
fn whir_mode_rejects_a_non_vanishing_residual() {
    let profile = profile(2, 2, 6);
    let mut bad = members(profile, 4);
    bad[2].residuals[1][5] += one();
    let outcome = prove(Mode::Whir, profile, &bad);
    assert!(aggregate::verify(&outcome.statement, &outcome.proof).is_err());

    let mut bad = members(profile, 4);
    bad[1].evaluations[0].value += one();
    let outcome = prove(Mode::Whir, profile, &bad);
    assert!(aggregate::verify(&outcome.statement, &outcome.proof).is_err());
}

// keep: (d) wire determinism and format — the WHIR mode's proofs are
// byte-equal and do not grow with the member count's claims.
#[test]
fn whir_proving_is_deterministic_and_logarithmic() {
    let profile = profile(2, 2, 6);
    let first = prove(Mode::Whir, profile, &members(profile, 4));
    let second = prove(Mode::Whir, profile, &members(profile, 4));
    assert_eq!(first.proof, second.proof);
    assert_eq!(first.statement, second.statement);

    let larger = prove(Mode::Whir, profile, &members(profile, 16));
    assert_eq!(
        larger.proof.whir.as_ref().unwrap().columns.len(),
        first.proof.whir.as_ref().unwrap().columns.len()
    );
    assert_eq!(
        larger.proof.reduce.as_ref().unwrap().rounds.len(),
        profile.cells_log + whir::padded_tables(&profile, 16).ilog2() as usize
    );
}

// keep: (a) public contract — the Keccak-256 sponge proves and verifies in
// every mode, and a proof is bound to the sponge it names.
#[test]
fn keccak_transcript_proves_and_verifies_in_every_mode() {
    let profile = profile(2, 2, 6);
    let members = members(profile, 4);
    for mode in [Mode::Revealed, Mode::Succinct, Mode::Whir] {
        let bound =
            aggregate::prove_with(mode, &profile, &members, &params(), Transcript::Keccak).unwrap();
        assert_eq!(bound.proof.transcript, Transcript::Keccak);
        let _ = aggregate::verify(&bound.statement, &bound.proof).unwrap();
        let again =
            aggregate::prove_with(mode, &profile, &members, &params(), Transcript::Keccak).unwrap();
        assert_eq!(again.proof, bound.proof, "proving is deterministic");
        // The duplex draws other challenges from the same statement.
        let duplex = prove(mode, profile, &members);
        assert_ne!(duplex.proof, bound.proof);
        let mislabelled = aggregate::AggregateProof {
            transcript: Transcript::Duplex,
            ..bound.proof.clone()
        };
        assert!(
            aggregate::verify(&bound.statement, &mislabelled).is_err(),
            "a proof is bound to the sponge it names"
        );
    }
}

// keep: (c) ground-truth invariant — the sponge's stream is the EVM
// `keccak256` precompile's: the states and the challenge below come from an
// independent Keccak-256 (`scripts/evm/make_fixtures.py`, pycryptodome).
#[test]
fn keccak_sponge_matches_the_precompile_stream() {
    let session = [0x11; 32];
    fn hex(bytes: &[u8]) -> String {
        const DIGITS: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(bytes.len() * 2);
        for byte in bytes {
            out.push(DIGITS[usize::from(byte >> 4)] as char);
            out.push(DIGITS[usize::from(byte & 0x0f)] as char);
        }
        out
    }
    let mut sponge = KeccakSponge::init(&session);
    assert_eq!(
        hex(sponge.state()),
        "ee6cc2d2c5c4743da36016616a9f543ff2b52125d98b42c9162c3c54b9690f7a"
    );
    sponge.absorb(AGGPROOF_DOMAIN);
    assert_eq!(
        hex(sponge.state()),
        "cf90f4ccaf24fd9d47ff6ca9d8310bbefff8a2d70846ff01138eddd51bf8e395"
    );
    sponge.absorb(&[0; 16]);
    assert_eq!(
        hex(sponge.state()),
        "180e077f74234bc98f7d8cef821be846984422e59c6e8296010d26e6ac2ae541"
    );
    let mut out = [0; 16];
    sponge.squeeze(&mut out);
    assert_eq!(hex(&out), "dacb6dd8c08ec6aef360ddb7a15eeb69");
    assert_eq!(
        hex(sponge.state()),
        "dacb6dd8c08ec6aef360ddb7a15eeb6922f693f1ba623a44d56817aa16484bf1"
    );
    // A challenger over the same session draws that challenge.
    let mut challenger = LaneChallenger::with(Transcript::Keccak, &session);
    challenger.observe_bytes(&[0; 16]);
    assert_eq!(
        challenger.challenge().to_raw(),
        u128::from_le_bytes(out),
        "the challenger's stream is the sponge's"
    );
}
