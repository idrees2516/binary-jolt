#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "tests enter fixed-length levels"
)]

use super::enter_private_level;
use crate::base::bind_base;
use crate::commit::{commit_private_lanes, PrivateTree};
use crate::open::test_support::{packed_rows, Recorded, RecordedExt, Words};
use crate::open::{open_private, FreshLevel};
use crate::rounds::RoundState;
use binary_jolt_arith::Configuration;
use binary_jolt_verifier::admission::descriptor::{rows, DescriptorPolicy, RegistrationDescriptor};
use binary_jolt_verifier::admission::wire_bound::BackendWireBound;
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::points::eq_index;
use binary_jolt_verifier::proof::stream::Stream;
use binary_jolt_verifier::whir::base::BaseClose;
use binary_jolt_verifier::whir::error::{WhirError, WhirPart};
use binary_jolt_verifier::whir::lanes::LaneRows;
use binary_jolt_verifier::whir::mask::MaskWeight;
use binary_jolt_verifier::whir::merkle::TreeTag;
use binary_jolt_verifier::whir::params::{OpeningParameters, Queries, Schedule};
use binary_jolt_verifier::whir::verify::{Evidence, PrivateClaim, PrivateTrace};
use binary_jolt_verifier::whir::wire::{WhirLevelMessage, WhirOpeningProof};
use binary_jolt_verifier::whir::WhirBits;
use jolt_field::{Field, One, Ring, Zero, F128};
use std::cell::Cell;

const FOLD_BITS: u32 = 2;
const ENTRY_BITS: u32 = 3;
const BATCH_BITS: u32 = 5;
const BASE_BITS: u32 = 4;

fn inner(left: &[F128], right: &[F128]) -> F128 {
    left.iter().zip(right).map(|(&x, &y)| x * y).sum()
}

/// `W_j` at each point for `j < 33`, by the definition `W_0 = X`,
/// `W_(j+1) = κ_j·(W_j² + W_j)` with `κ_j^−1 = W_j(β_(j+1))·(W_j(β_(j+1)) + 1)`.
fn basis_values(points: &[F128]) -> Vec<[F128; 33]> {
    let mut at: Vec<F128> = (1..34).map(|j| F128::from_raw(1 << j)).collect();
    let mut values = points.to_vec();
    let mut out = vec![[F128::zero(); 33]; points.len()];
    for j in 0..33 {
        for (row, &value) in out.iter_mut().zip(&values) {
            row[j] = value;
        }
        let kappa = (at[j] * (at[j] + F128::one())).inverse().unwrap();
        for value in values.iter_mut().chain(&mut at) {
            *value = kappa * (value.square() + *value);
        }
    }
    out
}

fn fresh_levels(schedule: &Schedule, tags: &[TreeTag], rng: &mut Words) -> Vec<FreshLevel> {
    let levels = schedule.levels().len();
    (1..levels)
        .map(|i| {
            let next = schedule.private_level(i).unwrap().unwrap();
            let (rows, l) = (next.rows(), next.values() / next.coefficients());
            FreshLevel {
                tree: PrivateTree {
                    tag: tags[i].clone(),
                    base_mask: (i + 1 == levels).then(|| rng.elements(next.coefficients())),
                },
                pads: [rng.element(), rng.element()],
                masks: rng.elements(l * rows.p),
                seeds: rng.elements(l * rows.r),
            }
        })
        .collect()
}

// keep: (c) the private entry of the prover matches the spec's weight
// `γ·s_1 + γ²·s_2 + ε·ω` and refuses samples, slices and positions of another
// layout before it touches the transcript; the opening program then opens one
// and two private levels through the wire, after the clear codeword release;
// the three proof forms verify with equal events and refuse, before any draw,
// an entry nonce at its bound, a bad count, short and surplus data; the
// verifier refuses tampers and, before any draw, a sampled path past its bound
#[test]
fn private_openings_match_the_verifier_and_the_spec_weights() {
    let mut previous = None;
    for (t, levels, carry, q) in [
        (4, &[(3, 2, 6)][..], 1, 1),
        (11, &[(5, 7, 8), (3, 4, 7)], 5, 4),
    ] {
        let geometry = BitsGeometry { log_rows: t };
        let site = GrindBits::new(BASE_BITS).filter(|_| levels.len() > 1);
        let shapes: Vec<_> = levels
            .iter()
            .map(|&(k, c, d)| (k, c, d, Queries::Count(q), site))
            .collect();
        let mut closing = vec![site; levels[levels.len() - 1].1 - 1];
        closing.push(None);
        let parameters = OpeningParameters {
            bridge_grind_bits: None,
            closing_grind_bits: closing,
        };
        let batch = |i: usize| GrindBits::new(BATCH_BITS).filter(|_| i + 1 < levels.len());
        let schedule = Schedule::from_levels_with_parameters(geometry, &shapes, parameters);
        let schedule = (0..levels.len())
            .fold(schedule.unwrap(), |s, i| {
                let folds = vec![GrindBits::new(FOLD_BITS); levels[i].0];
                let s = s.with_johnson_level(i).unwrap();
                s.with_level_grinding(i, folds, batch(i)).unwrap()
            })
            .with_bridge_grind_bits(GrindBits::new(FOLD_BITS))
            .with_private_lanes(carry)
            .unwrap()
            .with_entry_grind_bits(GrindBits::new(ENTRY_BITS))
            .with_base_grind_bits(GrindBits::new(BASE_BITS));
        let (k, c, _) = levels[0];
        let last = levels.len() == 1;
        let rows = LaneRows::new(k, c, carry, q as usize, last).unwrap();
        let (l, d) = (1 << k, rows.coefficients);
        let mut rng = Words(0x6a09_e667_f3bc_c908 ^ t as u64);
        let words = rng.rows(t);
        let mut extras = vec![F128::zero(); (d - (1 << c)) * l];
        let lanes = (rows.m..rows.m + rows.p).chain(rows.b..d);
        let lanes = lanes.flat_map(|s| l * (s - (1 << c))..l * (s + 1 - (1 << c)));
        for t in (0..carry + 2).chain(lanes) {
            extras[t] = rng.element();
        }
        let message: Vec<_> = packed_rows(&words)
            .into_iter()
            .chain(extras.clone())
            .collect();
        let initial = Recorded::new(b"private_entry");
        let tags: Vec<_> = (0..levels.len() as u64).map(|i| TreeTag([i; 11])).collect();
        let commit = || {
            let tree = PrivateTree {
                tag: tags[0].clone(),
                base_mask: last.then(|| Words(1).elements(d)),
            };
            let (schedule, extras) = (schedule.clone(), extras.clone().into());
            let mut prover = initial.fork();
            let committed = commit_private_lanes(
                geometry,
                (schedule, HashSuite::default()),
                &words,
                extras,
                tree,
                &mut prover,
            );
            (committed.unwrap(), prover)
        };
        let ((commitment, mut committed), prover) = commit();
        committed.defer_codeword();
        let verified = || {
            let mut verifier = initial.fork();
            let schedule = schedule.clone();
            let state = WhirBits::verify_commit_with_schedule(
                geometry,
                schedule,
                &commitment,
                &mut verifier,
            );
            (state.unwrap(), verifier)
        };
        let state = verified().0;
        let pads = state.pads().unwrap();

        let prefix = pads.prefix() as usize;
        let mut start = rng.elements(message.len());
        start[prefix..].fill(F128::zero());
        let len = message.len();
        let (samples, values) = (WhirPart::CommitSamples, WhirPart::LaneValues);
        let other = previous
            .as_ref()
            .map(|other| (Some(other), len, len, samples));
        for (pads, message_len, weight_len, part) in [
            (None, len, len, samples),
            (Some(pads), len - 1, len, values),
            (Some(pads), len, len - 1, values),
        ]
        .into_iter()
        .chain(other)
        {
            let (mut transcript, mut weight) = (prover.fork(), start.clone());
            let entered = enter_private_level(
                &mut transcript,
                (&schedule, 0),
                &message[..message_len],
                &mut weight[..weight_len],
                pads,
                &[],
            );
            assert!(matches!(entered, Err(WhirError::Shape { part: p, .. }) if p == part));
            assert_eq!(
                (transcript.events(), weight),
                (prover.events(), start.clone())
            );
        }
        let (mut transcript, mut weight) = (prover.fork(), start.clone());
        let entry = (&schedule, 0);
        let entry = enter_private_level(
            &mut transcript,
            entry,
            &message,
            &mut weight,
            Some(pads),
            &[],
        );
        let entry = entry.unwrap();
        assert!(entry.nonce.is_some());
        let parity = |u: usize| F128::from_raw((u.count_ones() & 1).into());
        let a = rows.p.trailing_zeros() as usize;
        let lift = if last {
            basis_values(&[F128::from_raw(1 << a)])[0][a - 1]
        } else {
            F128::zero()
        };
        let samples = basis_values(&pads.points());
        let mut expected = start.clone();
        for (t, value) in expected.iter_mut().enumerate() {
            let (s, u) = (t / l, t % l);
            let mut scale = entry.gamma;
            for (j, row) in pads.matrix().into_iter().enumerate() {
                *value += scale
                    * match t.checked_sub(prefix) {
                        None => (0..33)
                            .filter(|b| t >> b & 1 == 1)
                            .fold(F128::one(), |x, b| x * samples[j][b]),
                        Some(h) => row.get(h).copied().unwrap_or(F128::zero()),
                    };
                scale *= entry.gamma;
            }
            if s == rows.m + rows.p / 2 - 1 {
                *value += entry.epsilon;
            } else if s == rows.m + rows.p - 1 {
                *value += entry.epsilon * (F128::one() + parity(u) + lift);
            }
        }
        assert_eq!(weight, expected);
        if last {
            let (mut transcript, zero) = (prover.fork(), vec![F128::zero(); 39]);
            let mut short = RoundState::new(zero.clone(), zero.clone()).unwrap();
            let refused = bind_base(
                &mut transcript,
                &schedule,
                &zero,
                &mut short,
                (Vec::new(), &[]),
            );
            assert!(matches!(
                refused,
                Err(WhirError::Shape {
                    expected: 40,
                    actual: 39,
                    ..
                })
            ));
            assert_eq!(transcript.events(), prover.events());
        }

        let fresh = |rng: &mut Words| fresh_levels(&schedule, &tags, rng);
        let packing = |eta| {
            let mut weight = start[..prefix].to_vec();
            weight[0] += eta;
            Ok(weight)
        };
        let mut prover = prover;
        let proof = open_private(committed, fresh(&mut rng), packing, &mut prover).unwrap();
        assert!(proof.bridge_nonce.is_some() && proof.levels[0].round_nonces[0].is_some());
        let mut bytes = Vec::new();
        proof.write_for_schedule(&mut bytes, &schedule).unwrap();
        assert_eq!(
            WhirOpeningProof::read_with_schedule(&bytes, &schedule),
            Some(proof.clone())
        );
        let main = start[..l << c].iter().enumerate();
        let (called, quiet) = (Cell::new(false), Cell::new(false));
        let run = |evidence: Evidence<'_, '_>, carried: &[F128], tags: &[TreeTag]| {
            let (state, mut verifier) = verified();
            let before = verifier.events().to_vec();
            let claim = |eta| {
                called.set(true);
                let main = main.clone();
                let bridge = move |q: &[F128]| {
                    let at = |t| eq_index(q, t).unwrap();
                    Ok(main.map(|(t, &w)| w * at(t)).sum::<F128>() + eta * at(0))
                };
                PrivateClaim {
                    sigma: inner(&start, &message) + eta * message[0],
                    carried,
                    main: bridge,
                }
            };
            let verdict =
                WhirBits::verify_private_opening(state, evidence, tags, claim, &mut verifier);
            quiet.set(verifier.events() == before);
            (verdict, verifier.events().to_vec())
        };
        let verify = |proof: &WhirOpeningProof, carried: &[F128], tags: &[TreeTag]| {
            run(Evidence::Owned(proof), carried, tags).0
        };
        let carried = &start[l << c..prefix];
        let mut ordered = Vec::new();
        proof.write_ordered(&mut ordered, &schedule).unwrap();
        let mut stream = Stream::new(&ordered, 0);
        let forms = [
            Evidence::Owned(&proof),
            Evidence::Borrowed(&bytes),
            Evidence::Stream(&mut stream),
        ];
        let runs: Vec<_> = forms
            .into_iter()
            .map(|evidence| run(evidence, carried, &tags))
            .collect();
        assert!(runs.iter().all(|run| run.0.is_ok() && run.1 == runs[0].1));
        assert!(stream.finish().is_ok());
        let bound = 1u64 << (ENTRY_BITS + 7);
        let (mut nonce, mut surplus) = (proof.clone(), proof.clone());
        nonce.levels[0].batch_nonce = Some(bound as u32);
        surplus.closing_rounds.push([F128::zero(); 2]);
        let entry = |wire: &[u8]| [&wire[..24], &bound.to_le_bytes(), &wire[32..]].concat();
        let (mut counted, long) = (bytes.clone(), [&bytes[..], &[0]].concat());
        let first = &proof.levels[0];
        let message = match &first.message {
            WhirLevelMessage::Intermediate {
                overflow, values, ..
            } => 32 + 16 * (overflow.len() + values.len()),
            WhirLevelMessage::Base(base) => 16 * (base.overflow.len() + base.masked.len() + 3) + 8,
            WhirLevelMessage::Final { values, overflow } => 16 * (values.len() + overflow.len()),
        };
        let rounds = first.rounds.iter().map(|r| 16 * r.values().len() + 8);
        let hint = 32 + rounds.sum::<usize>() + message + 8 * usize::from(first.nonce.is_some());
        let count = (first.leaves.len() as u32).to_le_bytes();
        assert_eq!(counted[hint..hint + 4], count);
        counted[hint..hint + 4].fill(0);
        let (entry_bytes, entry_ordered) = (entry(&bytes), entry(&ordered));
        let mut streams = [&entry_ordered[..], &ordered[..8]].map(|data| Stream::new(data, 0));
        let [at_bound, short] = &mut streams;
        for evidence in [
            Evidence::Owned(&nonce),
            Evidence::Borrowed(&entry_bytes),
            Evidence::Stream(at_bound),
            Evidence::Borrowed(&counted),
            Evidence::Stream(short),
            Evidence::Owned(&surplus),
            Evidence::Borrowed(&long),
        ] {
            called.set(false);
            let refused = run(evidence, carried, &tags).0.is_err();
            assert!(refused && quiet.get() && !called.get());
        }
        let refused = verify(&proof, carried, &tags[1..]);
        assert!(matches!(
            refused,
            Err(WhirError::Shape {
                part: WhirPart::Levels,
                ..
            })
        ));
        let refused = verify(&proof, &carried[1..], &tags);
        assert!(matches!(
            refused,
            Err(WhirError::Shape {
                part: WhirPart::LaneValues,
                ..
            })
        ));
        let tampers: [fn(&mut BaseClose); 5] = [
            |base| base.scalars[0] += F128::one(),
            |base| base.scalars[1] += F128::one(),
            |base| base.h += F128::one(),
            |base| base.masked[0] += F128::one(),
            |base| base.overflow[0] += F128::one(),
        ];
        for tamper in tampers {
            let mut changed = proof.clone();
            let message = changed.levels.last_mut().map(|level| &mut level.message);
            if let Some(WhirLevelMessage::Base(close)) = message {
                tamper(close);
            }
            assert!(verify(&changed, carried, &tags).is_err());
        }
        let mut changed = proof.clone();
        changed.closing_rounds[levels[levels.len() - 1].1 - 1][1] += F128::one();
        assert_eq!(
            verify(&changed, carried, &tags),
            Err(WhirError::ClosingIdentityMismatch)
        );
        if last {
            let mut long = proof.clone();
            let digest = long.levels[0].digests[0];
            long.levels[0].digests.push(digest);
            called.set(false);
            assert_eq!(
                verify(&long, carried, &tags),
                Err(WhirError::Shape {
                    part: WhirPart::Digests,
                    expected: 6,
                    actual: 7,
                })
            );
            assert!(quiet.get() && !called.get());
        }

        let opened = |later: Vec<FreshLevel>, weight: usize| {
            let ((_, committed), mut prover) = commit();
            let one_hot = (0..weight).map(|i| F128::from_raw((i + 1 == weight).into()));
            let packing = |_| Ok(one_hot.collect());
            open_private(committed, later, packing, &mut prover).err()
        };
        assert_eq!(
            opened(fresh(&mut rng), prefix + 1),
            Some(WhirError::Shape {
                part: WhirPart::LaneValues,
                expected: prefix,
                actual: prefix + 1,
            })
        );
        if !last {
            assert!(matches!(
                opened(Vec::new(), 0),
                Some(WhirError::Shape {
                    part: WhirPart::Levels,
                    ..
                })
            ));
            let mut short = fresh(&mut rng);
            short[0].masks.truncate(1);
            assert!(matches!(
                opened(short, 0),
                Some(WhirError::Shape {
                    part: WhirPart::LaneValues,
                    ..
                })
            ));
            let mut unmasked = fresh(&mut rng);
            unmasked[0].tree.base_mask = None;
            assert_eq!(
                opened(unmasked, 0),
                Some(WhirError::UnsupportedExtras { level: 1 })
            );
            let next = schedule.private_level(1).unwrap().unwrap();
            let mut weight = vec![F128::zero(); next.values()];
            let values = weight.clone();
            for positions in [&[0, 0][..], &[]] {
                let (mut transcript, entry) = (prover.fork(), (&schedule, 1));
                let entered = enter_private_level(
                    &mut transcript,
                    entry,
                    &values,
                    &mut weight,
                    Some(pads),
                    positions,
                );
                assert_eq!(entered.err(), Some(WhirError::Positions { level: 0 }));
                assert_eq!(transcript.events(), prover.events());
            }
        }
        previous = state.pads().cloned();
    }
    let wide = 1usize << (usize::BITS - 3);
    assert!([(3, wide), (usize::BITS as usize, 0)]
        .into_iter()
        .all(|(k, m)| MaskWeight::new(k, m, 8, false).is_none()));
}

// keep: (e) an admitted private row opens through the stream within its bound, its bridge
// nonce first, and refuses a bad bridge word before packing and a tamper
#[test]
fn an_admitted_private_row_opens_through_the_stream() {
    let row = rows::fixture(Configuration::RV64I, 1).unwrap();
    let mut fields = row.fields().clone();
    (fields.commitment_backend, fields.parameter_set) = (3, 128);
    let bytes = RegistrationDescriptor::from_fields_unchecked(fields).encode();
    let admitted = DescriptorPolicy::experimental().admit(&bytes);
    let row = admitted.unwrap().descriptor().clone();
    let schedule = row.private_trace_schedule(1).unwrap();
    let (tags, log_rows) = (vec![TreeTag([0; 11]), TreeTag([1; 11])], 16);
    let (mut rng, initial) = (Words(0x510e_527f_ade6_82d1), Recorded::new(b"admitted"));
    let (words, copy) = (rng.rows(log_rows), schedule.clone());
    let lanes = schedule.private_level(0).unwrap().unwrap();
    let tree = PrivateTree {
        tag: tags[0].clone(),
        base_mask: None,
    };
    let (mut prover, geometry) = (initial.fork(), BitsGeometry { log_rows });
    let extras = vec![F128::zero(); lanes.values() - (2 << log_rows)].into();
    let commit = commit_private_lanes(
        geometry,
        (copy, row.hash_suite()),
        &words,
        extras,
        tree,
        &mut prover,
    );
    let (commitment, committed) = commit.unwrap();
    let weight = vec![F128::zero(); lanes.prefix().get() as usize];
    let (w, value) = (rng.element(), packed_rows(&words)[0]);
    let packing = |eta| Ok([&[w + eta][..], &weight[1..]].concat());
    let later = fresh_levels(&schedule, &tags, &mut rng);
    let proof = open_private(committed, later, packing, &mut prover).unwrap();
    let mut ordered = Vec::new();
    proof.write_ordered(&mut ordered, &schedule).unwrap();
    let bound = BackendWireBound::private(&schedule).unwrap();
    assert!(ordered.len() as u64 <= bound.framed_opening_bytes);
    let bridge = u64::from(proof.bridge_nonce.unwrap());
    assert_eq!(ordered[..8], bridge.to_le_bytes());
    let formed = Cell::new(0);
    let claim = |eta| {
        formed.set(formed.get() + 1);
        PrivateClaim {
            sigma: (w + eta) * value,
            carried: &weight[2 << log_rows..],
            main: move |q: &[F128]| Ok((w + eta) * eq_index(q, 0).unwrap()),
        }
    };
    let verify = |bytes: &[u8]| {
        let (mut verifier, copy, tags) = (initial.fork(), schedule.clone(), tags.clone());
        let trace = PrivateTrace::commit(row.hash_suite(), copy, tags, &commitment, &mut verifier);
        let mut stream = Stream::new(bytes, 0);
        let opened = trace.unwrap().open(&mut stream, claim, &mut verifier);
        opened.is_ok() && stream.finish().is_ok()
    };
    assert!(verify(&ordered));
    let mut bridged = ordered.clone();
    bridged[..8].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(!verify(&bridged) && formed.get() == 1);
    *ordered.last_mut().unwrap() ^= 1;
    assert!(!verify(&ordered));
}
