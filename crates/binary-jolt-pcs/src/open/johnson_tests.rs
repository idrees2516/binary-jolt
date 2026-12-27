#![expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "tests assert valid synthetic schedules"
)]
//! Opening proofs over synthetic Johnson schedules,
//! `docs/book/src/02-commitment.md`.

use super::test_support::{challenge_tape, packed_rows, Claim, Recorded, RecordedExt, Words};
use super::{open_stream, open_with_schedule, WireOutput as Output};
use crate::backend::CommitPlan;
use crate::commit::{
    commit_private_lanes, commit_with_extras, commit_with_schedule, CommitMessage, PrivateTree,
};
use crate::ntt::EncoderGeometry;
use crate::rounds::{level_block_len, AffineResponse, RoundState};
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::proof::stream::Stream;
use binary_jolt_verifier::whir::base::BaseClose;
use binary_jolt_verifier::whir::code::Domain;
use binary_jolt_verifier::whir::error::{WhirError, WhirPart};
use binary_jolt_verifier::whir::fold::FoldChallenges;
use binary_jolt_verifier::whir::fold::RoundRecord;
use binary_jolt_verifier::whir::lanes::Lanes;
use binary_jolt_verifier::whir::merkle::{Leaves, MerkleScratch, TreeTag};
use binary_jolt_verifier::whir::params::{
    CommitmentDescriptor, LevelKind, OpeningParameters, OracleContext, Queries, Schedule,
    OOD_SAMPLES,
};
use binary_jolt_verifier::whir::private_leaves::{
    private_leaf_values, BaseCase, LevelFold, TaggedRoot,
};
use binary_jolt_verifier::whir::sample::{sample_value, PaddedSamples};
use binary_jolt_verifier::whir::verify::{Evidence, PrivateClaim};
use binary_jolt_verifier::whir::wire::{WhirCommitment, WhirLevelMessage, WhirOpeningProof};
use binary_jolt_verifier::whir::WhirBits;
use jolt_field::{One, Zero, F128};
use jolt_transcript::{FieldTranscript, ScriptedTranscript};
use std::cell::Cell;

struct Opened {
    schedule: Schedule,
    commitment: WhirCommitment,
    proof: WhirOpeningProof,
    claim: Claim,
    initial: Recorded,
    tape: Vec<F128>,
}

impl Opened {
    fn new(schedule: Schedule, seed: u64) -> Self {
        let t = schedule.mu() - 1;
        let geometry = BitsGeometry { log_rows: t };
        let mut rng = Words(seed);
        let rows = rng.rows(t);
        let claim = Claim::new(&rows, rng.elements(t), rng.elements(8));
        let initial = Recorded::new(b"whir_johnson");
        let mut transcript = initial.fork();
        let (commitment, state) =
            commit_with_schedule(geometry, schedule.clone(), &rows, &mut transcript).unwrap();
        let opening = claim.opening();
        let proof = open_with_schedule(schedule.clone(), state, &opening, &mut transcript).unwrap();
        let tape = challenge_tape(&transcript.events()[initial.events().len()..]);
        Self {
            schedule,
            commitment,
            proof,
            claim,
            initial,
            tape,
        }
    }

    fn verify<T: FieldTranscript<F128>>(
        &self,
        proof: &WhirOpeningProof,
        mut transcript: T,
    ) -> Result<(), WhirError> {
        let request = self.claim.opening();
        let state = WhirBits::verify_commit_with_schedule(
            request.geometry,
            self.schedule.clone(),
            &self.commitment,
            &mut transcript,
        )?;
        WhirBits::verify_opening_with_schedule(
            self.schedule.clone(),
            state,
            &request,
            proof,
            &mut transcript,
        )
    }

    /// The verdict on a tampered proof whose challenges stay the prover's, so
    /// the check that owns the tampered value rejects it rather than the first
    /// check after the transcripts diverge. The ordinary verifier rejects it
    /// too.
    fn tampered(
        &self,
        level: usize,
        change: impl FnOnce(&mut Vec<RoundRecord>, &mut Vec<F128>),
    ) -> WhirError {
        self.tampered_proof(|proof| {
            let level = &mut proof.levels[level];
            let (WhirLevelMessage::Intermediate { overflow, .. }
            | WhirLevelMessage::Final { overflow, .. }
            | WhirLevelMessage::Base(BaseClose { overflow, .. })) = &mut level.message;
            change(&mut level.rounds, overflow);
        })
    }

    /// [`Self::tampered`] for any change to the proof.
    fn tampered_proof(&self, change: impl FnOnce(&mut WhirOpeningProof)) -> WhirError {
        let mut proof = self.proof.clone();
        change(&mut proof);
        assert!(self.verify(&proof, self.initial.fork()).is_err());
        let pinned = ScriptedTranscript::with_script(self.initial.fork(), self.tape.clone());
        self.verify(&proof, pinned).unwrap_err()
    }

    /// The out-of-domain answers that level `level`'s message sends.
    fn answers(proof: &mut WhirOpeningProof, level: usize) -> &mut Vec<F128> {
        let WhirLevelMessage::Intermediate { values, .. } = &mut proof.levels[level].message else {
            panic!("an intermediate level")
        };
        values
    }
}

pub(super) fn schedule(t: usize, levels: &[(usize, usize, usize)], johnson: &[usize]) -> Schedule {
    counted(t, levels, johnson, Queries::All)
}

fn zero_tag() -> PrivateTree {
    PrivateTree {
        tag: TreeTag([0; 11]),
        base_mask: None,
    }
}

fn counted(
    t: usize,
    levels: &[(usize, usize, usize)],
    johnson: &[usize],
    queries: Queries,
) -> Schedule {
    let levels: Vec<_> = levels
        .iter()
        .map(|&(k, c, d)| (k, c, d, queries, None))
        .collect();
    johnson.iter().fold(
        Schedule::from_levels(BitsGeometry { log_rows: t }, &levels).unwrap(),
        |schedule, &index| schedule.with_johnson_level(index).unwrap(),
    )
}

fn plus_one(value: &mut F128) {
    *value += F128::one();
}

// keep: (d) Johnson level openings round-trip through the wire codec
#[test]
fn johnson_levels_open_verify_and_round_trip_the_wire() {
    let two = [(5, 7, 8), (3, 4, 7)];
    for (t, levels, johnson) in [
        (7, &[(5, 3, 5)][..], &[0][..]),
        (7, &[(4, 4, 5)][..], &[0][..]),
        (11, &two[..], &[0][..]),
        (11, &two[..], &[1][..]),
        (11, &two[..], &[0, 1][..]),
        (11, &[(4, 8, 10), (3, 5, 9), (2, 3, 6)][..], &[1][..]),
        (11, &[(4, 8, 10), (3, 5, 9), (2, 3, 6)][..], &[1, 2][..]),
    ] {
        let opened = Opened::new(schedule(t, levels, johnson), 0x51ed_270b_9a3c_4f11);
        opened.verify(&opened.proof, opened.initial.fork()).unwrap();
        for (index, level) in opened.proof.levels.iter().enumerate() {
            let k = if johnson.contains(&index) {
                levels[index].0
            } else {
                0
            };
            assert_eq!(level.message.overflow().len(), k);
            assert!(level
                .rounds
                .iter()
                .all(|record| matches!(record, RoundRecord::Affine(_)) == (k > 0)));
        }
        let mut bytes = Vec::new();
        opened
            .proof
            .write_for_schedule(&mut bytes, &opened.schedule)
            .unwrap();
        assert_eq!(
            WhirOpeningProof::read_with_schedule(&bytes, &opened.schedule),
            Some(opened.proof.clone())
        );
    }
}

// keep: (a) a synthetic commitment on the shifted domain opens and verifies
// there, and a verifier on the clear domain rejects its proof
#[test]
fn shifted_commitments_verify_only_on_their_domain() {
    let three = [(4, 8, 10), (3, 5, 9), (2, 3, 6)];
    for (levels, johnson) in [
        (&three[..], &[1, 2][..]),
        (&[(5, 7, 8), (3, 4, 7)], &[0, 1]),
    ] {
        let clear = schedule(11, levels, johnson);
        let shifted = clear.clone().with_shifted_domain();
        let opened = Opened::new(shifted, 0x3c6e_f372_fe94_f82b);
        opened.verify(&opened.proof, opened.initial.fork()).unwrap();
        let mismatched = Opened {
            schedule: clear,
            ..opened
        };
        assert!(mismatched
            .verify(&mismatched.proof, mismatched.initial.fork())
            .is_err());
    }
}

// keep: (e) private lane dimensions follow the layout law from the carry, and
// the layout, transition and level-0 lane checks reject the rest (the review
// examples)
#[test]
fn private_lanes_follow_the_layout_law() {
    let two = counted(11, &[(5, 7, 8), (3, 4, 7)], &[0, 1], Queries::Count(4));
    let lanes = two.clone().with_private_lanes(0).unwrap().private_lanes();
    let dimensions = lanes
        .unwrap()
        .unwrap()
        .into_iter()
        .map(|l| (l.carry(), l.coefficients()));
    assert_eq!(dimensions.collect::<Vec<_>>(), [(0, 208), (80, 72)]);
    let one = counted(4, &[(3, 2, 6)], &[0], Queries::Count(1)).with_private_lanes(0);
    let rows = Words(5).rows(4);
    let extras = Words(6).elements(4 * 8).into();
    let request = commit_private_lanes(
        BitsGeometry { log_rows: 4 },
        (one.unwrap(), HashSuite::default()),
        &rows,
        extras,
        zero_tag(),
        &mut Recorded::new(b"one"),
    );
    let expected = WhirError::Shape {
        part: WhirPart::LaneValues,
        expected: 36 * 8,
        actual: 4 * 8,
    };
    assert_eq!(request.err(), Some(expected));
    let flat = counted(7, &[(3, 5, 6), (3, 2, 6)], &[0, 1], Queries::Count(1));
    let narrow = counted(
        11,
        &[(4, 8, 10), (3, 5, 9), (2, 3, 6)],
        &[0, 1, 2],
        Queries::Count(4),
    );
    let all = counted(11, &[(5, 7, 8), (3, 4, 7)], &[0, 1], Queries::All);
    let exact = counted(11, &[(5, 7, 8), (3, 4, 7)], &[1], Queries::Count(4));
    let wide = counted(11, &[(6, 6, 8)], &[0], Queries::Count(4));
    for (schedule, carry, level) in [
        (wide, 0, 0),
        (two, 4096, 0),
        (flat, 0, 1),
        (narrow, 0, 2),
        (all, 0, 0),
        (exact, 0, 0),
    ] {
        let error = schedule.with_private_lanes(carry).err();
        assert_eq!(error, Some(WhirError::InvalidSchedule { level }));
    }
    let top = counted(32, &[(3, 30, 31)], &[0], Queries::Count(1));
    assert!(top.clone().with_private_lanes(0).is_ok());
    let error = top.with_private_lanes(1).err();
    assert_eq!(error, Some(WhirError::InvalidSchedule { level: 0 }));
}

// keep: (b) the commit table covers a later level whose transform span exceeds
// level 0's
#[test]
fn private_commit_tables_cover_every_level_span() {
    let geometry = BitsGeometry { log_rows: 7 };
    let levels = [
        (3, 5, 8, Queries::Count(1), None),
        (3, 2, 7, Queries::Count(50), None),
    ];
    let johnson = Schedule::from_levels(geometry, &levels)
        .unwrap()
        .with_johnson_level(0)
        .unwrap()
        .with_johnson_level(1)
        .unwrap();
    let wide = johnson.with_private_lanes(0).unwrap();
    assert_eq!(wide.transform_logs().unwrap(), [6, 7]);
    let plan = CommitPlan::new(geometry, OracleContext::Geometry(wide)).unwrap();
    assert!(plan.domain().unwrap().validate_dimensions(7, 7).is_ok());
}

// keep: (e) a private tree authenticates only under its tag, and a one-level
// schedule's leaves end with the base mask's encoding; the commit requires
// that mask exactly when the level-zero tree is the last
#[test]
fn private_trees_tag_their_leaves_and_bundle_the_base_mask() {
    let tag = TreeTag([3; 11]);
    for (t, levels, q) in [(4, &[(3, 2, 6)][..], 1), (11, &[(5, 7, 8), (3, 4, 7)], 4)] {
        let geometry = BitsGeometry { log_rows: t };
        let ids: Vec<_> = (0..levels.len()).collect();
        let schedule = counted(t, levels, &ids, Queries::Count(q));
        let schedule = schedule.with_private_lanes(0).unwrap();
        let plan = CommitPlan::new(geometry, OracleContext::Geometry(schedule.clone())).unwrap();
        let (encoding, suite) = (plan.encoding().unwrap(), plan.hash_suite());
        let (logical, extra) = (encoding.logical_positions(), encoding.extra_positions());
        let mut rng = Words(t as u64);
        let rows = rng.rows(t);
        let extras = rng.elements(extra * encoding.lanes());
        let mask = rng.elements(logical + extra);
        let last = levels.len() == 1;
        let commit = |base_mask: Option<Vec<F128>>| {
            let tree = PrivateTree {
                tag: tag.clone(),
                base_mask,
            };
            let extras = extras.clone().into();
            let transcript = &mut Recorded::new(b"tagged");
            commit_private_lanes(
                geometry,
                (schedule.clone(), HashSuite::default()),
                &rows,
                extras,
                tree,
                transcript,
            )
        };
        let refused = commit((!last).then(|| mask.clone()));
        assert_eq!(
            refused.err(),
            Some(WhirError::UnsupportedExtras { level: 0 })
        );
        let (commitment, state) = commit(last.then(|| mask.clone())).unwrap();
        let (k, l, d) = (levels[0].0, encoding.lanes(), logical + extra);
        let message: Vec<_> = packed_rows(&rows).into_iter().chain(extras).collect();
        let mut prover = RoundState::new(message, rng.elements(d << k)).unwrap();
        let mut rounds = Vec::new();
        let (overflow, _) = prover
            .run_affine_blocks(d, k, false, level_block_len(d << k), &mut |_| {
                let [a, b] = [rng.element(), rng.element()];
                rounds.push(FoldChallenges::Affine { a, b });
                Ok(AffineResponse { a, b })
            })
            .unwrap();
        let fold = LevelFold {
            rounds: &rounds,
            coefficients: d,
            domain: Domain::Shifted,
            overflow: &overflow,
        };
        let positions = [1, 6, 9];
        let code = state.codeword.as_ref().unwrap();
        let lanes = positions.iter().flat_map(|&x| &code[x * l..(x + 1) * l]);
        let lanes = lanes.flat_map(|v| [v.to_raw() as u64, (v.to_raw() >> 64) as u64]);
        let leaves = Leaves::new(lanes.collect(), 2 * l).unwrap();
        let digests = state.tree.multiproof(&positions, 0).unwrap();
        // `b_star = 0` keeps `m*` free of `N_D`; the verifier's test covers it.
        let a = rng.element();
        let fold_masked = |v: &[F128]| -> Vec<F128> {
            let pairs = prover.message.iter().zip(v);
            pairs
                .map(|(&m, &r)| (F128::one() + a) * m + a * r)
                .collect()
        };
        let check = |tag: &TreeTag, masked: &[F128]| {
            let base = BaseCase {
                a,
                b: F128::zero(),
                masked,
                h: F128::zero(),
            };
            let root = TaggedRoot {
                suite,
                root: &commitment.root,
                depth: levels[0].2,
                tag,
                level: 0,
            };
            let base = last.then_some(&base);
            private_leaf_values(&root, &positions, (leaves.lanes(), &digests), &fold, base)
        };
        let single = EncoderGeometry::new(logical, extra, 1, encoding.code_positions()).unwrap();
        let (head, tail) = prover.message.split_at(logical);
        let message = CommitMessage::Native(head);
        let (folded, _) = commit_with_extras(single, Lanes::Shifted, suite, message, tail).unwrap();
        let v_bar = positions.map(|x| folded[x]).to_vec();
        let (masked, failed) = (
            fold_masked(&mask),
            Err(WhirError::MerkleAuthentication { level: 0 }),
        );
        assert_eq!(check(&tag, &masked), Ok(v_bar));
        let mut wrong = tag.0;
        wrong[10] ^= 1;
        assert_eq!(check(&TreeTag(wrong), &masked), failed);
        if last {
            let mut other = mask.clone();
            other[0] += F128::one();
            assert_eq!(check(&tag, &fold_masked(&other)), failed);
        }
    }
}

// keep: (e) private samples match a reference on scripted pad draws, every
// opening entrance refuses a private commitment or join tail first, and the
// private entrance refuses a clear one before any draw
#[test]
fn private_commitments_pad_their_samples_and_openings_refuse_them() {
    let geometry = BitsGeometry { log_rows: 11 };
    let levels = [(5, 7, 8), (3, 4, 7)];
    let shapes: Vec<_> = levels
        .iter()
        .map(|&(k, c, d)| (k, c, d, Queries::Count(4), None))
        .collect();
    let parameters = OpeningParameters {
        bridge_grind_bits: GrindBits::new(7),
        closing_grind_bits: vec![None; counted(11, &levels, &[], Queries::All).res()],
    };
    let clear = Schedule::from_levels_with_parameters(geometry, &shapes, parameters)
        .unwrap()
        .with_johnson_level(0)
        .unwrap()
        .with_johnson_level(1)
        .unwrap();
    let private = clear.clone().with_private_lanes(5).unwrap();
    let descriptor = |schedule| CommitmentDescriptor::try_from(schedule).unwrap();
    assert!(!descriptor(&private).compatible_with(&descriptor(&clear)));
    let uncarried = clear.clone().with_private_lanes(0).unwrap();
    let uncarried = descriptor(&uncarried);
    assert_eq!(uncarried.coefficients, descriptor(&private).coefficients);
    assert!(!uncarried.compatible_with(&descriptor(&private)));
    let plan = CommitPlan::new(geometry, OracleContext::Geometry(private.clone())).unwrap();
    let encoding = plan.encoding().unwrap();
    let mut rng = Words(0x5be0_cd19_137e_2179);
    let rows = rng.rows(11);
    let extras = rng.elements(encoding.extra_positions() * encoding.lanes());
    let message = CommitMessage::Packed(&rows);
    let encoded = commit_with_extras(
        encoding,
        Lanes::Shifted,
        plan.hash_suite(),
        message,
        &extras,
    );
    let initial = Recorded::new(b"whir_private");
    let draws = rng.elements(8);
    let [z1, z2, a, b, j00, j01, j10, j11] = draws[..] else {
        panic!("eight draws")
    };
    assert_ne!(j01, j10);
    let scripted = |pads: &[F128]| {
        let script = [&[z1, z2][..], pads].concat();
        ScriptedTranscript::with_script(initial.fork(), script)
    };
    let pads = [a, b, a, b, j00, j01, j10, j11];
    let commit = |pads: &[F128]| {
        let extras = extras.clone().into();
        commit_private_lanes(
            geometry,
            (private.clone(), HashSuite::default()),
            &rows,
            extras,
            zero_tag(),
            &mut scripted(pads),
        )
    };
    let (commitment, state) = commit(&pads).unwrap();
    assert_eq!(state.codeword.as_deref(), Some(&encoded.unwrap().0[..]));
    // `N = l·K + carry = 2^(5+7) + 5`, then the pads `R_1, R_2`.
    let n = (1 << 12) + 5;
    let flat: Vec<_> = packed_rows(&rows)
        .into_iter()
        .chain(extras.clone())
        .collect();
    let mut prefix = flat[..n].to_vec();
    prefix.resize(n.next_power_of_two(), F128::zero());
    let matrix = [[j00, j01], [j10, j11]];
    let expected: Vec<_> = [z1, z2]
        .into_iter()
        .zip(matrix)
        .map(|(z, [p, q])| sample_value(z, &prefix).unwrap() + p * flat[n] + q * flat[n + 1])
        .collect();
    assert_eq!(commitment.samples, expected);
    assert_eq!(commit(&[a, b].repeat(8)).err(), Some(WhirError::Transcript));
    let rows_only = commit_with_schedule(geometry, private.clone(), &rows, &mut initial.fork());
    assert!(matches!(
        rows_only.err(),
        Some(WhirError::Shape {
            part: WhirPart::LaneValues,
            ..
        })
    ));
    let verified = || {
        let schedule = private.clone();
        let mut transcript = scripted(&pads);
        WhirBits::verify_commit_with_schedule(geometry, schedule, &commitment, &mut transcript)
            .unwrap()
    };
    let verifier = verified();
    assert_eq!(verifier.sample_point(), [z1, z2]);
    assert_eq!(verifier.pads().map(PaddedSamples::matrix), Some(matrix));
    let claim = Claim::new(&rows, rng.elements(11), rng.elements(8));
    let refused = Some(WhirError::UnsupportedExtras { level: 0 });
    let mut transcript = initial.fork();
    let opened = open_with_schedule(private.clone(), state, &claim.opening(), &mut transcript);
    assert_eq!(opened.err(), refused);
    let (_, state) = commit(&pads).unwrap();
    let overridden = open_with_schedule(clear.clone(), state, &claim.opening(), &mut transcript);
    assert_eq!(overridden.err(), refused);
    let mut output = Output::logged();
    let (_, state) = commit(&pads).unwrap();
    let streamed = open_stream(state, &claim.opening(), &mut transcript, &mut output);
    assert_eq!(streamed.err(), refused);
    assert_eq!(transcript.events().len(), initial.events().len());
    assert_eq!(output.position(), 0);
    let opened = Opened::new(clear, 0x1f83_d9ab_fb41_bd6b);
    let (proof, mut transcript) = (opened.proof, opened.initial.fork());
    let state = WhirBits::verify_commit_with_schedule(
        geometry,
        opened.schedule,
        &opened.commitment,
        &mut transcript,
    );
    let (events, called) = (transcript.events().to_vec(), Cell::new(false));
    let packing = |_| {
        called.set(true);
        let main = |_: &[F128]| Ok(F128::zero());
        PrivateClaim {
            sigma: F128::zero(),
            carried: &[],
            main,
        }
    };
    let state = state.unwrap();
    let owned = Evidence::Owned(&proof);
    let entered = WhirBits::verify_private_opening(state, owned, &[], packing, &mut transcript);
    assert_eq!(entered, Err(WhirError::InvalidSchedule { level: 0 }));
    assert!(transcript.events() == events && !called.get());
    let owned = WhirBits::verify_opening_with_schedule(
        private.clone(),
        verifier,
        &claim.opening(),
        &proof,
        &mut initial.fork(),
    );
    assert_eq!(owned.err(), refused);
    let opening = claim.opening();
    let borrowed = WhirBits::verify_opening_bytes(verified(), &opening, &[], &mut initial.fork());
    assert_eq!(borrowed.err(), refused);
    let (mut stream, scratch) = (Stream::new(&[], 0), &mut MerkleScratch::default());
    let streamed = WhirBits::verify_opening_stream(
        verified(),
        &opening,
        &mut stream,
        &mut initial.fork(),
        scratch,
    );
    assert!(
        matches!(streamed, Err(BinaryJoltVerifierError::Opening(e)) if e.downcast_ref() == refused.as_ref())
    );
    #[cfg(feature = "test-utils")]
    {
        use super::join_tests::Fixture;
        use binary_jolt_arith::Configuration;
        use binary_jolt_verifier::commitment::CommittedInput;
        use binary_jolt_verifier::whir::{join::CommittedOpeningProof, join_schedule::Selection};
        let join = Fixture::new(6, 3);
        let (_, proof, _) = join.prove(join.selection());
        let (static_state, statics) = (join.static_state(), join.static_opening());
        let joined = WhirBits::verify_committed_with_selection(
            verified(),
            &static_state,
            &opening,
            &statics,
            &proof,
            (join.selection(), None),
            &mut initial.fork(),
        );
        assert_eq!(joined.err(), refused);
        let (commitment, mut proof, _) = join.prove(join.selection());
        let Selection::Join(mut tailed) = join.selection() else {
            panic!("a join")
        };
        let tail = counted(4, &[(3, 2, 6)], &[0], Queries::Count(1));
        tailed.tail = tail.with_private_lanes(0).unwrap();
        tailed.bridge = GrindBits::new(7);
        let CommittedOpeningProof::Joined(unground) = &mut proof else {
            panic!("a joined proof")
        };
        unground.bridge_nonce = None;
        let tailed = join.verify(&commitment, &proof, Some(Selection::Join(tailed)));
        assert_eq!(tailed.err(), refused);
        let compact = CommittedInput::Compact {
            bytes: &[],
            configuration: Configuration::RV64I,
        };
        let compact = WhirBits::verify_committed(
            verified(),
            &static_state,
            &opening,
            &statics,
            compact,
            &mut initial.fork(),
        );
        assert_eq!(compact.err(), refused);
    }
}

// keep: (e) verifier rejects mutations of Johnson proof components
#[test]
fn johnson_tampering_is_rejected_with_its_typed_error() {
    let opened = Opened::new(
        schedule(11, &[(5, 7, 8), (3, 4, 7)], &[0, 1]),
        0x0bad_c0de_1234_5678,
    );
    for level in 0..2 {
        for coefficient in 0..4 {
            let error = opened.tampered(level, |rounds, _| {
                let RoundRecord::Affine(record) = &mut rounds[1] else {
                    panic!("Johnson level holds affine records")
                };
                plus_one(&mut record[coefficient]);
            });
            assert_eq!(
                error,
                WhirError::ClosingIdentityMismatch,
                "{level} {coefficient}"
            );
        }
    }
    let error = opened.tampered(0, |_, overflow| plus_one(&mut overflow[2]));
    assert_eq!(error, WhirError::ClosingIdentityMismatch);
    let error = opened.tampered(1, |_, overflow| plus_one(&mut overflow[0]));
    assert!(
        matches!(error, WhirError::FinalCodeMismatch { .. }),
        "{error:?}"
    );
    for level in 0..2 {
        let error = opened.tampered(level, |_, overflow| overflow.push(F128::one()));
        assert!(
            matches!(
                error,
                WhirError::Shape {
                    part: WhirPart::Overflow,
                    ..
                }
            ),
            "{error:?}"
        );
    }
}

/// The production Johnson schedule at `t = 15`, a Johnson level 0 with two
/// commit samples and a Johnson level 1 entered with two out-of-domain
/// samples, opens and verifies. The same shapes with a sampled scalar (exact)
/// level 0 and without grinding pin the tampering verdicts: each tampered
/// value reaches the final claim identity under the prover's challenges,
/// where a grinding site after it would otherwise reject first.
// keep: (e) verifier rejects mutated samples and affine rounds
#[test]
fn samples_and_affine_rounds_reject_with_typed_errors() {
    let geometry = BitsGeometry { log_rows: 15 };
    let production = Schedule::public_trace(geometry, Default::default()).unwrap();
    let kinds: Vec<_> = production.levels().iter().map(|level| level.kind).collect();
    assert_eq!(kinds, [LevelKind::Johnson, LevelKind::Johnson]);
    assert_eq!(production.commit_samples(), OOD_SAMPLES);
    assert_eq!(production.samples_after(0), OOD_SAMPLES);
    let opened = Opened::new(production.clone(), 0x5a4e_7e1d_0c3b_2a19);
    opened.verify(&opened.proof, opened.initial.fork()).unwrap();
    let shapes: Vec<_> = production
        .levels()
        .iter()
        .map(|level| (level.k, level.c, level.d, level.queries, None))
        .collect();
    let parameters = OpeningParameters {
        bridge_grind_bits: None,
        closing_grind_bits: vec![None; production.res()],
    };
    let schedule = Schedule::from_levels_with_parameters(geometry, &shapes, parameters)
        .unwrap()
        .with_johnson_level(1)
        .unwrap();
    let opened = Opened::new(schedule, 0x5a4e_7e1d_0c3b_2a19);
    opened.verify(&opened.proof, opened.initial.fork()).unwrap();
    assert_eq!(Opened::answers(&mut opened.proof.clone(), 0).len(), 2);
    // A wrong out-of-domain answer.
    for sample in 0..2 {
        let error = opened.tampered_proof(|proof| plus_one(&mut Opened::answers(proof, 0)[sample]));
        assert_eq!(error, WhirError::ClosingIdentityMismatch, "sample {sample}");
    }
    // Answers that are each right for the other point: γ_1 binds each answer
    // to its own sample.
    let error = opened.tampered_proof(|proof| Opened::answers(proof, 0).swap(0, 1));
    assert_eq!(error, WhirError::ClosingIdentityMismatch);
    // A first Johnson round inconsistent with the γ-batched claim.
    for coefficient in 0..2 {
        let error = opened.tampered(1, |rounds, _| {
            let RoundRecord::Affine(record) = &mut rounds[0] else {
                panic!("Johnson level holds affine records")
            };
            plus_one(&mut record[coefficient]);
        });
        assert_eq!(
            error,
            WhirError::ClosingIdentityMismatch,
            "u slot {coefficient}"
        );
    }
    // e_0 or e_1 off by one, in every round.
    for round in 0..opened.schedule.levels()[1].k {
        for coefficient in [2, 3] {
            let error = opened.tampered(1, |rounds, _| {
                let RoundRecord::Affine(record) = &mut rounds[round] else {
                    panic!("Johnson level holds affine records")
                };
                plus_one(&mut record[coefficient]);
            });
            assert_eq!(
                error,
                WhirError::ClosingIdentityMismatch,
                "round {round} e slot {coefficient}"
            );
        }
    }
}
