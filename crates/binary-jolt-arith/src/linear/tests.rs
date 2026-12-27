#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "tests build valid lists over literal dimensions"
)]
use super::*;

const ROOT: Root = [7; 32];
const LOG: usize = 4;

fn f(value: u128) -> F128 {
    F128::from_raw(value.wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835))
}

fn term(coefficients: Coefficients<'_>) -> Term<'_> {
    Term {
        root: ROOT,
        domain: Domain::clear(LOG),
        coefficients,
    }
}

fn declared() -> [Declared; 1] {
    [Declared {
        root: ROOT,
        domain: Domain::clear(LOG),
    }]
}

fn check<'a>(
    declared: &'a [Declared],
    equations: &'a [LinearEquation<'a>],
) -> CheckedEquations<'a> {
    LinearEquations {
        declared,
        equations,
    }
    .check(1 << 8)
    .unwrap()
}

/// `eq(point, i)` for every `i`, built by doubling one coordinate at a time.
fn table(point: &[F128]) -> Vec<F128> {
    let mut table = vec![F128::one()];
    for &r in point {
        let high: Vec<F128> = table.iter().map(|&w| w * r).collect();
        for w in &mut table {
            *w *= F128::one() + r;
        }
        table.extend(high);
    }
    table
}

/// The weight on every coefficient, written out from the layout's definition.
fn expand(layout: Coefficients<'_>) -> Vec<F128> {
    let mut weights = vec![F128::zero(); 1 << LOG];
    match layout {
        Coefficients::Dense { start, weights: w } => {
            weights[start..start + w.len()].copy_from_slice(w);
        }
        Coefficients::Sparse { entries } => entries.iter().for_each(|&(i, w)| weights[i] = w),
        Coefficients::Tensor {
            start,
            point,
            scale,
        } => {
            for (i, w) in table(point).into_iter().enumerate() {
                weights[start + i] = scale * w;
            }
        }
    }
    weights
}

// keep: (c) prover weights match each layout's definition and the verifier's evaluation
#[test]
fn weights_match_direct_dense_evaluation() {
    let dense = [f(1), f(2), f(3)];
    let sparse = [(0, f(4)), (9, f(5)), (15, f(6))];
    let block = [f(7), f(8)];
    let layouts = [
        Coefficients::Dense {
            start: 5,
            weights: &dense,
        },
        Coefficients::Sparse { entries: &sparse },
        Coefficients::Tensor {
            start: 8,
            point: &block,
            scale: f(9),
        },
    ];
    let point: Vec<F128> = (10..10 + LOG as u128).map(f).collect();
    let rho = [f(11), f(12)];
    let declared = declared();
    let mut cases: Vec<Vec<Coefficients<'_>>> = vec![Vec::new()];
    cases.extend(layouts.iter().map(|&layout| vec![layout]));
    cases.push(layouts.to_vec());
    for layouts in &cases {
        let terms: Vec<Term<'_>> = layouts.iter().map(|&layout| term(layout)).collect();
        let second = &terms[terms.len().min(1)..];
        let equations = [
            LinearEquation {
                target: f(13),
                terms: &terms,
            },
            LinearEquation {
                target: f(14),
                terms: second,
            },
        ];
        let mut expected = vec![F128::zero(); 1 << LOG];
        for (coefficient, terms) in rho.iter().zip([&terms[..], second]) {
            for read in terms {
                for (sum, w) in expected.iter_mut().zip(expand(read.coefficients)) {
                    *sum += *coefficient * w;
                }
            }
        }
        let checked = check(&declared, &equations);
        let mut weights = vec![F128::zero(); 1 << LOG];
        checked.add_weights(ROOT, &rho, &mut weights).unwrap();
        assert_eq!(weights, expected);
        let direct: F128 = expected
            .iter()
            .zip(table(&point))
            .map(|(&w, e)| w * e)
            .sum();
        assert_eq!(checked.weight(ROOT, &rho, &point).unwrap(), direct);
        assert_eq!(
            checked.target(&rho).unwrap(),
            rho[0] * f(13) + rho[1] * f(14)
        );
    }
}

// keep: (e) each malformed request is rejected with its typed error before use
#[test]
fn validation_rejects_each_malformed_request() {
    let weights = [f(1); 2];
    let at = TermAt {
        equation: 0,
        term: 0,
    };
    let declared = declared();
    let other = Declared {
        root: [8; 32],
        ..declared[0]
    };
    let run = |declared: &[Declared], read: Term<'_>, bound: usize| {
        let terms = [read];
        LinearEquations {
            declared,
            equations: &[LinearEquation {
                target: F128::zero(),
                terms: &terms,
            }],
        }
        .check(bound)
        .map(|_| ())
    };
    let dense = |start| {
        term(Coefficients::Dense {
            start,
            weights: &weights,
        })
    };
    let huge = Declared {
        domain: Domain::clear(usize::BITS as usize),
        ..declared[0]
    };
    let unknown = [term(Coefficients::Dense {
        start: 0,
        weights: &[],
    }); 1];
    let unknown = LinearEquation {
        target: F128::zero(),
        terms: &unknown,
    };
    let counted = |bound| {
        LinearEquations {
            declared: &[other],
            equations: &[unknown; 3],
        }
        .check(bound)
        .map(|_| ())
    };
    let cases = [
        (
            LinearEquations::<F128> {
                declared: &declared,
                equations: &[],
            }
            .check(99)
            .map(|_| ()),
            EquationError::NoEquations,
        ),
        (
            run(&[huge], dense(0), 99),
            EquationError::DomainTooLarge { declared: 0 },
        ),
        (
            run(&[declared[0], declared[0]], dense(0), 99),
            EquationError::DuplicateRoot { declared: 1 },
        ),
        (run(&[other], dense(0), 99), EquationError::UnknownRoot(at)),
        (
            run(
                &declared,
                Term {
                    domain: Domain::clear(LOG + 1),
                    ..dense(0)
                },
                99,
            ),
            EquationError::DomainMismatch(at),
        ),
        (
            run(
                &declared,
                term(Coefficients::Tensor {
                    start: 0,
                    point: &[f(1); LOG + 1],
                    scale: f(1),
                }),
                999,
            ),
            EquationError::Dimension(at),
        ),
        (
            run(&declared, dense(15), 99),
            EquationError::OutsideLayout(at),
        ),
        (
            run(&declared, dense(usize::MAX), 99),
            EquationError::OutsideLayout(at),
        ),
        (
            run(
                &declared,
                term(Coefficients::Sparse {
                    entries: &[(3, f(1)), (3, f(1))],
                }),
                99,
            ),
            EquationError::OutsideLayout(at),
        ),
        (
            run(
                &declared,
                term(Coefficients::Tensor {
                    start: 2,
                    point: &[f(1); 2],
                    scale: f(1),
                }),
                99,
            ),
            EquationError::OutsideLayout(at),
        ),
        (
            run(&declared, dense(0), 13),
            EquationError::WorkExceeded { bound: 13 },
        ),
        (
            run(&declared, dense(15), 13),
            EquationError::WorkExceeded { bound: 13 },
        ),
        (
            run(&declared, unknown.terms[0], 3),
            EquationError::WorkExceeded { bound: 3 },
        ),
        (
            run(
                &declared,
                term(Coefficients::Tensor {
                    start: 0,
                    point: &[f(1); 64],
                    scale: f(1),
                }),
                99,
            ),
            EquationError::WorkExceeded { bound: 99 },
        ),
        (counted(3), EquationError::WorkExceeded { bound: 3 }),
        (counted(99), EquationError::UnknownRoot(at)),
    ];
    for (actual, expected) in cases {
        assert_eq!(actual, Err(expected));
    }
    assert_eq!(run(&declared, dense(0), 14), Ok(()));
    assert_eq!(run(&declared, unknown.terms[0], 4), Ok(()));
    let empty = [LinearEquation {
        target: F128::zero(),
        terms: &[],
    }];
    let checked = check(&declared, &empty);
    let length = |expected, actual| EquationError::Length { expected, actual };
    assert_eq!(checked.target(&[]), Err(length(1, 0)));
    assert_eq!(checked.weight(ROOT, &[], &[]), Err(length(1, 0)));
    let one = [term(Coefficients::Dense {
        start: 0,
        weights: &weights,
    })];
    let one = [LinearEquation {
        target: F128::zero(),
        terms: &one,
    }];
    let one = check(&declared, &one);
    assert_eq!(
        one.weight(ROOT, &[f(1)], &[f(1); LOG - 1]),
        Err(length(LOG, LOG - 1))
    );
    assert_eq!(
        one.add_weights(ROOT, &[f(1)], &mut [F128::zero(); 3]),
        Err(length(1 << LOG, 3))
    );
    assert_eq!(checked.single(ROOT, Domain::clear(LOG)), Ok(()));
    for (root, domain, error) in [
        (
            [8; 32],
            Domain::clear(LOG),
            EquationError::ForeignRoot { declared: 0 },
        ),
        (
            ROOT,
            Domain::clear(LOG + 1),
            EquationError::CommitmentDomain { declared: 0 },
        ),
        (
            ROOT,
            Domain {
                log_len: LOG,
                offset: f(1),
            },
            EquationError::Unsupported(Unsupported::Domain),
        ),
    ] {
        assert_eq!(checked.single(root, domain), Err(error));
    }
    assert_eq!(
        check(&[declared[0], other], &empty).single(ROOT, Domain::clear(LOG)),
        Err(EquationError::Unsupported(Unsupported::JointOpening))
    );
}
