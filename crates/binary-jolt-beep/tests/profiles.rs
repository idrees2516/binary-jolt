// keep: (c) The regimes' exact integer quantities — the agreement, the
// keep: Johnson list, the pretender bound and the DKT26 count — against
// the reference `fold_numbers.py` of the BEEP repository.
// keep: (a) The paper's first table: the Johnson lane's `m` — four
// keep: points, two with the MCA error — and its query counts.
// keep: (b) The paper's second table: the capacity lane's `m` — 28 for a
// keep: fold of two rows, 33 for the single arity-32 execution, 198
// keep: evaluations in it.
// keep: (e) The introduction's univariate numbers: the best split of a
// keep: fold of 32 rows — `(2, 3)` plain, `(1, 1, 1, 1, 1)` with the MCA
// keep: error, the single `(5,)` beyond the Johnson bound — 46, 20 and
// keep: 222 evaluations: the count the BEEP update states.
// keep: (e) The strict lane: the unique-radius agreement is above the
// keep: Johnson one, the list is one, and its `m` is below the Johnson
// keep: lane's.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_beep::profiles::{
    best_split_at, dkt_count, fold_error_bits, select_threshold, Deep2Profile, Eta, EvaderChain,
    FoldWindow, Regime,
};

/// The reference's field, code and target: `2^128`, dimension `2^20`,
/// rate `1/2`, 128 bits.
const LOG_ELL: usize = 20;
const LOG_INV_RATE: usize = 1;
const LAMBDA: f64 = 128.0;

fn eta(decimal: &str) -> Eta {
    Eta::new(decimal).unwrap()
}

/// The paper's common fold threshold: the tables' columns share one `g`
/// so that every fold round reads the same error, `2^20 / |F|` at the
/// reference code — the reference's `fold:threshold = 2^20`.
fn reference_threshold(setting: &binary_jolt_beep::profiles::Setting) -> usize {
    (1usize << 20) - setting.fold_extra() + 1
}

/// The paper's first table's columns.
const JOHNSON_ETAS: [&str; 5] = ["0.05", "0.02", "0.01", "0.005", "0.001"];

#[test]
fn johnson_integer_quantities_match_the_reference() {
    // The exact values of `fold_numbers.py`'s `setting` at the five slacks.
    const AGREEMENTS: [usize; 5] = [1_587_769, 1_524_854, 1_503_882, 1_493_397, 1_485_008];
    const LISTS: [usize; 5] = [14, 35, 70, 141, 707];
    const PRETENDERS: [usize; 5] = [509_384, 572_299, 593_271, 603_756, 612_145];
    for (column, slack) in JOHNSON_ETAS.iter().enumerate() {
        let setting = Regime::Johnson { eta: eta(slack) }
            .setting(LOG_ELL, LOG_INV_RATE)
            .unwrap();
        assert_eq!(
            setting.agreement, AGREEMENTS[column],
            "agreement at {slack}"
        );
        assert_eq!(setting.exact_list, Some(LISTS[column]), "list at {slack}");
        assert_eq!(setting.pretenders, PRETENDERS[column], "N at {slack}");
    }
}

#[test]
fn dkt_counts_match_the_reference() {
    // The exact counts of `fold_numbers.py`'s `dkt_count` at the five
    // slacks, in integers.
    const COUNTS: [u128; 5] = [
        4_515_083_264,
        53_714_778_125,
        433_224_822_248,
        3_386_512_406_620,
        422_558_744_513_390,
    ];
    for (column, slack) in JOHNSON_ETAS.iter().enumerate() {
        let setting = Regime::Johnson { eta: eta(slack) }
            .setting(LOG_ELL, LOG_INV_RATE)
            .unwrap();
        let count = dkt_count(1 << 21, 1 << LOG_ELL, setting.agreement).unwrap();
        assert_eq!(count, COUNTS[column], "DKT count at {slack}");
    }
}

#[test]
fn the_first_tables_points_and_queries() {
    // The paper's first table: the multilinear chain, the fold rounds at
    // the common `2^20` threshold, `m` the least points of the `k = 2`
    // stage at the code level — messages of `2^21` entries.
    const M: [usize; 5] = [4, 4, 4, 4, 4];
    const M_MCA: [usize; 5] = [2, 2, 2, 2, 2];
    const QUERIES: [usize; 5] = [319, 279, 267, 262, 258];
    for (column, slack) in JOHNSON_ETAS.iter().enumerate() {
        for (mca, expected) in [(false, M[column]), (true, M_MCA[column])] {
            let regime = if mca {
                Regime::JohnsonMca { eta: eta(slack) }
            } else {
                Regime::Johnson { eta: eta(slack) }
            };
            let setting = regime.setting(LOG_ELL, LOG_INV_RATE).unwrap();
            let t = reference_threshold(&setting);
            assert!(t > setting.pretenders);
            let m = setting
                .least_points(
                    EvaderChain::Multilinear,
                    FoldWindow::first(1, 1),
                    LOG_ELL,
                    t,
                    LAMBDA,
                )
                .unwrap();
            assert_eq!(m, expected, "m at {slack} (MCA: {mca})");
            // The fold round's error at the common threshold is exactly
            // `2^20 / |F|`: 108 bits.
            assert!((fold_error_bits(t, setting.fold_extra()) + 108.0).abs() < 1e-9);
        }
        let setting = Regime::Johnson { eta: eta(slack) }
            .setting(LOG_ELL, LOG_INV_RATE)
            .unwrap();
        assert_eq!(
            setting.queries(LAMBDA),
            QUERIES[column],
            "queries at {slack}"
        );
    }
}

#[test]
fn the_profiles_own_thresholds_stay_sound() {
    // A single profile's own threshold — the least power of two above
    // `N + extra` — stays sound (`t >= N + 1`) and its fold rounds hold
    // at least the common threshold's bits.
    for slack in JOHNSON_ETAS {
        for regime in [
            Regime::Johnson { eta: eta(slack) },
            Regime::JohnsonMca { eta: eta(slack) },
        ] {
            let setting = regime.setting(LOG_ELL, LOG_INV_RATE).unwrap();
            let (g, t) = select_threshold(setting.pretenders, setting.fold_extra());
            assert!(t >= setting.pretenders + 1, "the threshold at {slack}");
            assert!(g <= 20);
            assert!(fold_error_bits(t, setting.fold_extra()) <= -108.0);
        }
    }
}

#[test]
fn the_second_tables_points_and_evaluations() {
    // The paper's second table: the hypothetical code of list size
    // `2^1000` at distance `eta` from capacity, the multilinear chain,
    // the fold rounds at the common `2^20` threshold, and `m` of the
    // `k = 2` stage at the code level.
    const EACH: [usize; 3] = [28, 28, 28];
    const ONCE: [usize; 3] = [33, 33, 33];
    const QUERIES: [usize; 3] = [149, 136, 132];
    for (column, slack) in ["0.05", "0.02", "0.01"].iter().enumerate() {
        let regime = Regime::CapacityList {
            eta: eta(slack),
            log_list: 1000,
        };
        let setting = regime.setting(LOG_ELL, LOG_INV_RATE).unwrap();
        let t = reference_threshold(&setting);
        let two = setting
            .least_points(
                EvaderChain::Multilinear,
                FoldWindow::first(1, 1),
                LOG_ELL,
                t,
                LAMBDA,
            )
            .unwrap();
        assert_eq!(two, EACH[column], "m of the k = 2 stage at {slack}");
        let once = setting
            .least_points(
                EvaderChain::Multilinear,
                FoldWindow::first(5, 5),
                LOG_ELL,
                t,
                LAMBDA,
            )
            .unwrap();
        assert_eq!(
            once, ONCE[column],
            "m of the single arity-32 execution at {slack}"
        );
        // The single execution's evaluations: `m (log k + 1) = 33 * 6`.
        assert_eq!(once * (5 + 1), 198, "evaluations of the arity-32 stage");
        assert_eq!(
            setting.queries(LAMBDA),
            QUERIES[column],
            "queries at {slack}"
        );
    }
}

#[test]
fn the_introduction_univariate_suits() {
    // The introduction's numbers, the univariate chain: the best split of
    // a fold of 32 rows of the reference code, its sample points and its
    // evaluations, at the paper's common threshold. The reference's
    // `INTRO_UNI_BEST_SPLITS`.
    for slack in ["0.05", "0.02", "0.01", "0.005", "0.001"] {
        let plain = Regime::Johnson { eta: eta(slack) };
        let setting = plain.setting(LOG_ELL, LOG_INV_RATE).unwrap();
        let t = reference_threshold(&setting);
        let split = best_split_at(&setting, EvaderChain::Univariate, 5, LOG_ELL, t, LAMBDA);
        let folds: Vec<usize> = split.stages.iter().map(|s| s.folds).collect();
        assert_eq!(
            folds,
            vec![2, 3],
            "the plain best split at {slack} (the tie with (3, 2) breaks lexicographically)"
        );
        assert_eq!(split.values, 46, "the plain evaluations at {slack}");
        assert_eq!(split.points, 13, "the plain points at {slack}");
    }
    // With the MCA error: the splits and evaluations of the reference's
    // `INTRO_UNI_BEST_SPLITS` — `k = 2` five times at the two coarsest
    // slacks (20 evaluations, the count the BEEP update states for `k =
    // 32` at the Johnson bound), the coarser splits at the finer ones.
    const MCA_SPLITS: [&[&[usize]]; 5] = [
        &[&[1, 1, 1, 1, 1]],
        &[&[1, 1, 1, 1, 1]],
        &[&[2, 1, 1, 1]],
        &[&[2, 2, 1]],
        &[&[1, 2, 2], &[2, 1, 2], &[2, 2, 1]],
    ];
    const MCA_VALUES: [usize; 5] = [20, 20, 24, 28, 30];
    const MCA_POINTS: [usize; 5] = [10, 10, 10, 10, 11];
    for (column, slack) in ["0.05", "0.02", "0.01", "0.005", "0.001"]
        .iter()
        .enumerate()
    {
        let mca = Regime::JohnsonMca { eta: eta(slack) };
        let setting = mca.setting(LOG_ELL, LOG_INV_RATE).unwrap();
        let t = reference_threshold(&setting);
        let split = best_split_at(&setting, EvaderChain::Univariate, 5, LOG_ELL, t, LAMBDA);
        let folds: Vec<usize> = split.stages.iter().map(|s| s.folds).collect();
        assert!(
            MCA_SPLITS[column].contains(&folds.as_slice()),
            "the MCA best split at {slack} is {folds:?}, not one of {:?}",
            MCA_SPLITS[column]
        );
        assert_eq!(
            split.values, MCA_VALUES[column],
            "the MCA evaluations at {slack}"
        );
        assert_eq!(
            split.points, MCA_POINTS[column],
            "the MCA points at {slack}"
        );
    }
    // Beyond the Johnson bound, the list of `2^1000`: one execution with
    // `k = 32`, `m = 37`, 222 evaluations — fewer than the 223 the BEEP
    // update announces.
    for slack in ["0.05", "0.02", "0.01"] {
        let hyp = Regime::CapacityList {
            eta: eta(slack),
            log_list: 1000,
        };
        let setting = hyp.setting(LOG_ELL, LOG_INV_RATE).unwrap();
        let t = reference_threshold(&setting);
        let split = best_split_at(&setting, EvaderChain::Univariate, 5, LOG_ELL, t, LAMBDA);
        let folds: Vec<usize> = split.stages.iter().map(|s| s.folds).collect();
        assert_eq!(folds, vec![5], "the capacity best split at {slack}");
        assert_eq!(split.values, 222, "the capacity evaluations at {slack}");
        assert!(split.values < 223, "below the announced 223 at {slack}");
        assert_eq!(split.points, 37, "the capacity points at {slack}");
    }
}

#[test]
fn the_strict_lane_is_below_the_johnson_lanes_needs() {
    // The strict unique-decoding-radius Ligerito profile: the agreement
    // is the unique radius's, above the Johnson lane's, the list is one
    // and the MCA flag off; its `m` is at most the Johnson lane's.
    for slack in ["0.05", "0.02", "0.01"] {
        let strict = Regime::UniqueStrict { eta: eta(slack) };
        let setting = strict.setting(LOG_ELL, LOG_INV_RATE).unwrap();
        assert_eq!(setting.exact_list, Some(1), "the list size is one");
        assert!(!setting.mca, "no MCA error in the strict lane");
        let johnson = Regime::Johnson { eta: eta(slack) }
            .setting(LOG_ELL, LOG_INV_RATE)
            .unwrap();
        assert!(
            setting.agreement > johnson.agreement,
            "the unique radius demands more agreement than the Johnson one at {slack}"
        );
        assert!(setting.pretenders < johnson.pretenders);
        let (_, t) = select_threshold(setting.pretenders, setting.fold_extra());
        let m = setting
            .least_points(
                EvaderChain::Multilinear,
                FoldWindow::first(1, 1),
                LOG_ELL,
                t,
                LAMBDA,
            )
            .unwrap();
        let (_, t_j) = select_threshold(johnson.pretenders, johnson.fold_extra());
        let m_j = johnson
            .least_points(
                EvaderChain::Multilinear,
                FoldWindow::first(1, 1),
                LOG_ELL,
                t_j,
                LAMBDA,
            )
            .unwrap();
        assert!(m <= m_j, "the strict lane needs no more points at {slack}");
    }
}

#[test]
fn the_profiles_annotation_carries_the_basis() {
    // The annotation the lane's artifacts quote: the basis, the chain and
    // the counts — every regime states its radius.
    let cases = [
        (
            Regime::UniqueStrict { eta: eta("0.05") },
            "unique-decoding radius",
        ),
        (
            Regime::Johnson { eta: eta("0.05") },
            "Johnson-radius list decoding",
        ),
        (Regime::JohnsonMca { eta: eta("0.05") }, "DKT26 MCA count"),
        (
            Regime::CapacityList {
                eta: eta("0.05"),
                log_list: 1000,
            },
            "beyond-Johnson exponential list size",
        ),
    ];
    for (regime, phrase) in cases {
        let profile = Deep2Profile::select(
            &regime,
            EvaderChain::Multilinear,
            5,
            0,
            LOG_ELL,
            LOG_INV_RATE,
            LAMBDA,
        )
        .unwrap();
        let annotation = profile.annotation();
        assert!(annotation.contains(phrase), "annotation {annotation:?}");
        assert!(
            annotation.contains("multilinear chain"),
            "annotation {annotation:?}"
        );
        // The plan covers the ladder and every stage is nondegenerate.
        assert_eq!(profile.stages.iter().map(|s| s.folds).sum::<usize>(), 5);
        assert!(profile.stages.iter().all(|s| s.samples >= 1));
        // The counts the profile states are the plan's own.
        assert_eq!(
            profile.evals,
            profile
                .stages
                .iter()
                .map(|s| s.samples * (s.folds + 1))
                .sum::<usize>()
        );
        assert_eq!(
            profile.points,
            profile.stages.iter().map(|s| s.samples).sum::<usize>()
        );
    }
}
