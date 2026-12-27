use super::*;

#[test]
fn a_changed_trace_column_rejects_in_both_branches() {
    for exponents in [TRACE, GROWTH] {
        let fixture = fixture(exponents, 40);
        let proved = pipeline(&fixture, Tamper::None);
        for y in 0..256 {
            assert!(
                verify(&fixture, &proved, Tamper::Column(y)).is_err(),
                "{exponents:?}, column {y}"
            );
        }
    }
}

#[test]
fn a_changed_reduce_cycles_round_moves_c_end_and_rejects() {
    for exponents in [TRACE, GROWTH] {
        let fixture = fixture(exponents, 45);
        let proved = pipeline(&fixture, Tamper::None);
        for (round, polynomial) in proved.proof.rounds.round_polynomials.iter().enumerate() {
            for k in 0..polynomial.coeffs_except_linear_term().len() {
                assert!(
                    verify(&fixture, &proved, Tamper::Round(round, k)).is_err(),
                    "{exponents:?}, round {round} coefficient {k}"
                );
            }
        }
    }
}

#[test]
fn a_false_residual_or_claim_rejects() {
    for exponents in [GROWTH, TALL] {
        let fixture = fixture(exponents, 50);
        let proved = pipeline(&fixture, Tamper::None);
        assert!(verify(&fixture, &proved, Tamper::Residual).is_err());
        assert!(run(&fixture, Tamper::ClaimValue).is_err());
    }
    assert!(run(&fixture(TRACE, 51), Tamper::ClaimValue).is_err());
}

#[test]
fn every_partial_and_column_round_coefficient_is_bound() {
    let fixture = fixture(GROWTH, 60);
    let proved = pipeline(&fixture, Tamper::None);
    for b in 0..128 {
        assert!(
            verify(&fixture, &proved, Tamper::Partial(b)).is_err(),
            "partial {b}"
        );
    }
    for round in 0..=LOG_SHEET_COLUMNS {
        for k in 0..2 {
            assert!(
                verify(&fixture, &proved, Tamper::ColumnsRound(round, k)).is_err(),
                "round {round} coefficient {k}"
            );
        }
    }
}

#[test]
fn a_changed_segment_bit_rejects() {
    for (exponents, seed) in [(TRACE, 70), (GROWTH, 71), (TALL, 72)] {
        let fixture = fixture(exponents, seed);
        let cells: Vec<_> = fixture
            .placement
            .rects()
            .iter()
            .filter_map(|&rect| segment_cell(&fixture.claims, rect))
            .collect();
        assert!(cells.len() + 1 >= exponents.len(), "{exponents:?}");
        for cell in cells {
            assert!(
                run(&fixture, Tamper::SegmentBit(cell)).is_err(),
                "{exponents:?} claims {cell:?}"
            );
            assert!(
                run(&fixture, Tamper::StaleTable(cell)).is_err(),
                "{exponents:?} opening {cell:?}"
            );
        }
    }
}

#[test]
fn zero_family_coefficients_keep_the_weighted_closure_bound() {
    let fixture = fixture(GROWTH, 91);
    let zero = ZeroWeight::Coefficient;
    let proved = pipeline_with_zero(&fixture, Tamper::None, Some(zero));
    assert_eq!(proved.outcome.coefficient, F128::zero());
    assert_eq!(proved.outcome.scale, F128::one());
    assert_ne!(proved.outcome.final_claim, F128::zero());
    assert_eq!(proved.outcome.weight(), F128::zero());
    assert_eq!(proved.outcome.residual(), F128::zero());
    assert!(verify(&fixture, &proved, Tamper::None).unwrap().grows);

    for tamper in [Tamper::Column(0), Tamper::Residual, Tamper::Partial(0)] {
        let error = verify(&fixture, &proved, tamper).unwrap_err();
        assert!(
            error.starts_with("open.columns:"),
            "{zero:?} {tamper:?}: {error}"
        );
    }

    // A different committed native bit leaves the arithmetic claims unchanged;
    // even at zero family weight the fresh column reduction must bind its opening.
    let stale = pipeline_with_zero(&fixture, Tamper::StaleTable((0, 0)), Some(zero));
    let error = verify(&fixture, &stale, Tamper::None).unwrap_err();
    assert!(error.starts_with("opening:"), "{zero:?}: {error}");
}

// keep: (b) the structured caller checks the column vector's width before the rounds
#[test]
fn a_column_vector_of_the_wrong_width_rejects_before_the_rounds() {
    let fixture = fixture(TRACE, 40);
    for change in [-1, 1] {
        let mut proved = pipeline(&fixture, Tamper::None);
        let _ = proved.proof.rounds.round_polynomials.pop();
        let columns = proved.proof.values.0.len();
        let width = columns.checked_add_signed(change).unwrap();
        proved.proof.values.0.resize(width, F128::zero());
        let error = verify(&fixture, &proved, Tamper::None).unwrap_err();
        let expected = format!("column vector has {width} values, expected {columns}");
        assert!(error.contains(&expected), "{error}");
    }
}

// keep: (e) a family member that reports more rounds than the shape is refused before the batch takes it
#[test]
fn a_family_member_with_more_rounds_than_the_shape_is_refused() {
    let error = prove(&fixture(TRACE, 40), Tamper::Widened, None)
        .err()
        .unwrap();
    assert!(format!("{error:?}").contains("ProofShape"), "{error:?}");
}
