use super::{
    commit, commit_schedule, commit_with_extras, commit_with_plan, CommitMessage, CommitPlan,
    EncoderGeometry, HashSuite, MerkleTree, WhirError, WhirPart,
};
use crate::open::test_support::{on_threads, packed_rows, Words};
use binary_jolt_transcript::ScriptedLaneInspection;
use binary_jolt_verifier::commitment::{BitsGeometry, BitsWire};
use binary_jolt_verifier::transcript::recorded_fixture;
use binary_jolt_verifier::whir::code::Domain;
use binary_jolt_verifier::whir::lanes::{FinalizerSites, Lanes};
use binary_jolt_verifier::whir::params::{Schedule, OOD_SAMPLES};
use binary_jolt_verifier::whir::sample::sample_coordinates;
use binary_jolt_verifier::whir::{wire::WhirCommitment, WhirBits};
use jolt_field::{Zero, F128};
use jolt_transcript::Transcript;
use sha3::{Digest, Sha3_256};
use std::sync::Arc;

// keep: (a) commit schedule uses only sample counts and rejects layouts that cannot fit
#[test]
fn commit_schedule_geometry_is_checked() -> Result<(), WhirError> {
    let max_count = u32::MAX as usize;
    let boundaries = [0, 1, max_count, max_count.saturating_add(1), usize::MAX];
    let spread = (0..1024).map(|i| i * (usize::MAX / 1024));
    for count in boundaries.into_iter().chain(spread) {
        let schedule = commit_schedule(count);
        if count <= max_count {
            assert_eq!(schedule?.slot_counts(), (count as u32, 1, 0));
        } else {
            assert!(matches!(
                schedule,
                Err(WhirError::LengthOverflow {
                    part: WhirPart::CommitSamples
                })
            ));
        }
    }
    Ok(())
}

fn commit_fixture(log_rows: usize, row_count: usize) -> Result<Vec<u8>, WhirError> {
    let geometry = BitsGeometry { log_rows };
    let rows: Arc<[[u64; 4]]> = (1..=row_count as u64)
        .map(|row| std::array::from_fn(|lane| row.rotate_left(13 * lane as u32)))
        .collect::<Vec<_>>()
        .into();
    let mut prover = recorded_fixture(b"whir_commit_fixture");
    prover.append(&(log_rows as u64));
    let mut verifier = prover.fork();
    let (commitment, _) = commit(geometry, &rows, &mut prover)?;
    let mut bytes = Vec::new();
    commitment.write(&mut bytes);
    assert_eq!(bytes.get(..2), Some([0xff, 5].as_slice()));
    assert_eq!(
        WhirCommitment::read(&bytes, geometry),
        Some(commitment.clone())
    );
    let _ = WhirBits::verify_commit_with_schedule(
        geometry,
        Schedule::new(geometry)?,
        &commitment,
        &mut verifier,
    )?;
    assert_eq!(prover.state(), verifier.state());
    Ok(bytes)
}

// keep: (d) the exact and sampled commit wire has the verifier's transcript effects
#[test]
fn exact_and_sampled_commit_bytes() -> Result<(), WhirError> {
    let exact = commit_fixture(6, 64)?;
    let sampled = commit_fixture(12, 4096)?;
    assert_eq!(exact.len(), 2 + 32);
    assert_eq!(sampled.len(), 2 + 32 + 16 * OOD_SAMPLES);
    {
        let fingerprints: [[u8; 32]; 2] =
            [exact, sampled].map(|bytes| Sha3_256::digest(bytes).into());
        assert_eq!(
            fingerprints,
            [
                [
                    111, 46, 148, 128, 8, 233, 144, 112, 131, 133, 153, 96, 39, 144, 78, 67, 38,
                    33, 228, 155, 251, 254, 147, 118, 84, 110, 119, 24, 150, 171, 131, 70
                ],
                [
                    48, 204, 188, 213, 176, 61, 222, 51, 103, 254, 189, 14, 183, 240, 26, 137, 107,
                    91, 19, 91, 150, 86, 97, 204, 112, 105, 184, 20, 254, 34, 132, 114
                ]
            ]
        );
    }
    Ok(())
}

// keep: (c) Invert each shifted coset independently to recover the prefix, suffix and zero tail.
#[test]
fn shifted_commitment_round_trip() -> Result<(), WhirError> {
    let mut rng = Words(113);
    let (lanes, domain) = (4, Domain::Shifted);
    let synthetic = Lanes::Shifted;
    let suite = HashSuite::Keccak256;
    for (log, extra, n) in [(2, 2, 16), (9, 3, 2048)] {
        let geometry = EncoderGeometry::new(1 << log, extra, lanes, n)?;
        let rows = rng.rows(log + 1);
        let mut coefficients = packed_rows(&rows);
        let extras = rng.elements(lanes * extra);
        let (mut code, tree) = on_threads(4, || {
            commit_with_extras(
                geometry,
                synthetic,
                suite,
                CommitMessage::Packed(&rows),
                &extras,
            )
        })?;
        let (native, _) = commit_with_extras(
            geometry,
            synthetic,
            suite,
            CommitMessage::Native(&coefficients),
            &extras,
        )?;
        assert_eq!(code, native);
        assert_eq!(code.len(), n * lanes);
        assert_eq!(
            tree.root(),
            MerkleTree::build_canonical(suite, &code, lanes)?.root()
        );

        coefficients.extend(extras);
        coefficients.resize(geometry.transform_span() * lanes, F128::zero());
        let mut coordinates = [F128::zero(); 32];
        for layer in 0..geometry.transform_log() {
            let positions = 2 << layer;
            for (block, values) in code.chunks_exact_mut(positions * lanes).enumerate() {
                let x = domain.point(block * positions)?;
                sample_coordinates(x, &mut coordinates[..=layer]);
                let (low, high) = values.split_at_mut(values.len() / 2);
                for (a, b) in low.iter_mut().zip(high) {
                    *b += *a;
                    *a += coordinates[layer] * *b;
                }
            }
        }
        for coset in code.chunks_exact(coefficients.len()) {
            assert_eq!(coset, coefficients);
        }
    }
    Ok(())
}

// keep: (d) The zero-extra oracle preserves every clear leaf and authentication path.
#[test]
fn clear_commitment_matches_zero_extras() -> Result<(), WhirError> {
    let geometry = BitsGeometry { log_rows: 12 };
    let rows = Words(37).rows(geometry.log_rows);
    for suite in HashSuite::ALL {
        let plan =
            CommitPlan::with_schedule(geometry, Schedule::new(geometry)?)?.with_hash_suite(suite);
        let (code, tree) = commit_with_extras(
            plan.encoding()?,
            Lanes::Clear,
            suite,
            CommitMessage::Packed(&rows),
            &[],
        )?;
        let (commitment, state) =
            commit_with_plan(plan, &rows, &mut recorded_fixture(b"zero_extras"))?;
        assert_eq!(commitment.root, *tree.root());
        assert_eq!(state.codeword.as_deref(), Some(code.as_slice()));
        assert_eq!(state.tree().nodes(), tree.nodes());
    }
    Ok(())
}

// keep: (a) Reject invalid spans, mis-sized inputs and private lanes without
// their schedule before building the tree.
#[test]
fn checked_extra_dimensions() -> Result<(), WhirError> {
    let shape = |logical, extra, size| EncoderGeometry::new(logical, extra, 2, size);
    for (logical, extra, size) in [(0, 1, 2), (4, 5, 8), (4, 1, 7), (1, usize::MAX, 8)] {
        assert!(shape(logical, extra, size).is_err());
    }
    let wide = EncoderGeometry::new(128, 120, 32, 256)?;
    let clear = commit_with_extras(
        wide,
        Lanes::Clear,
        HashSuite::default(),
        CommitMessage::Native(&[]),
        &[],
    );
    assert!(matches!(
        clear,
        Err(WhirError::Shape {
            part: WhirPart::LaneValues,
            expected: 0,
            actual: 120
        })
    ));
    let private = commit_with_extras(
        EncoderGeometry::new(4, 0, 8, 64)?,
        Lanes::Private {
            carry: 0,
            entry: None,
            base: None,
            finalizer: FinalizerSites::default(),
        },
        HashSuite::default(),
        CommitMessage::Native(&[F128::zero(); 32]),
        &[],
    );
    assert_eq!(private.err(), Some(WhirError::InvalidSchedule { level: 0 }));
    let geometry = shape(4, 1, 8)?;
    let values = [F128::zero(); 10];
    let odd = EncoderGeometry::new(3, 1, 1, 8)?;
    let packed = CommitMessage::Packed(&[[0; 4]]);
    assert!(matches!(
        commit_with_extras(
            odd,
            Lanes::Shifted,
            HashSuite::default(),
            packed,
            &values[..1]
        ),
        Err(WhirError::Shape {
            part: WhirPart::FinalValues,
            expected: 3,
            actual: 2
        })
    ));
    for (len, extra) in [(7, 2), (10, 0), (8, 1), (8, 3)] {
        assert!(matches!(
            commit_with_extras(
                geometry,
                Lanes::Shifted,
                HashSuite::default(),
                CommitMessage::Native(&values[..len]),
                &values[..extra]
            ),
            Err(WhirError::Shape { .. })
        ));
    }
    Ok(())
}
