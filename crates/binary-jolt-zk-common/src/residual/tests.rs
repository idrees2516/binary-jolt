use super::{eq_table, mask_term, Tables, DEGREE, ONE};
use crate::rows::{Counter, RowError};
use jolt_field::F128;
use jolt_zk::masking::{AffineRow, ProductOperand, ProductPair, ProductRow};

fn f(value: u128) -> F128 {
    F128::from_raw(value)
}

fn cube(variables: usize) -> impl Iterator<Item = Vec<F128>> {
    (0..1u128 << variables).map(move |bits| (0..variables).map(|b| f((bits >> b) & 1)).collect())
}

fn row(pairs: &[(u128, u128)], offset: u128) -> ProductRow<F128> {
    let constant = |value| AffineRow::constant(f(value));
    let mut pairs = pairs.iter().map(|&(x, y)| ProductPair {
        x: ProductOperand::Affine(constant(x)),
        y: constant(y),
    });
    let first = pairs.next().unwrap();
    let rest: Vec<_> = pairs.collect();
    let z = [&first].into_iter().chain(&rest);
    let z = z.map(|p| p.x.form().constant * p.y.constant).sum::<F128>() + f(offset);
    ProductRow {
        first,
        rest,
        z: AffineRow::constant(z),
    }
}

// keep: (c) on the Boolean cube W(AB − C) sums to the τ-weighted row sums,
// a row may hold through its sum alone, zero-filled positions add nothing,
// rows weigh low bits first, a target sits at its row's first pair, and τ
// must have exactly the row point's length.
#[test]
fn cube_sum_is_the_weighted_row_sum() {
    let tau = [f(5), f(9)];
    let sum = |offset| {
        let rows = [
            row(&[(3, 5)], 0),
            row(&[(2, 9), (4, 6)], 0),
            row(&[(7, 7), (8, 1)], offset),
        ];
        let tables =
            Tables::new(&rows, &tau, f(0), |form| Ok::<_, RowError>(form.constant)).unwrap();
        assert_eq!(tables.w.len(), 8);
        assert_eq!(tables.w[3], (ONE + tau[0]) * tau[1]);
        assert_eq!(tables.c[3..5], [rows[2].z.constant, f(0)]);
        let at = |table: &[F128], x: &[F128]| {
            eq_table(x)
                .iter()
                .zip(table)
                .map(|(e, v)| *e * *v)
                .sum::<F128>()
        };
        let cube_sum: F128 = cube(3)
            .map(|x| {
                at(&tables.w, &x) * (at(&tables.a, &x) * at(&tables.b, &x) + at(&tables.c, &x))
            })
            .sum();
        let weights = eq_table(&tau);
        let rows_sum: F128 = rows
            .iter()
            .zip(weights)
            .map(|(r, w)| w * r.evaluate(&[], &[]).unwrap())
            .sum();
        assert_eq!(cube_sum, rows_sum);
        cube_sum
    };
    assert_eq!(sum(0), f(0));
    assert_ne!(sum(1), f(0));
    let one = Tables::new(&[row(&[(3, 5)], 0)], &[f(5)], f(0), |form| {
        Ok::<_, RowError>(form.constant)
    });
    let point = RowError::Count {
        counter: Counter::Point,
        planned: 0,
        recorded: 1,
    };
    assert!(matches!(one, Err(error) if error == point));
}

// keep: (c) the mask weights reproduce U summed over the cube, bound to each
// prefix with the suffix summed, and at a full point.
#[test]
fn mask_terms_match_direct_evaluation() {
    let k = 3;
    let (point, r) = ([f(5), f(9), f(13)], f(21));
    let power = |x: F128, e: usize| (0..e).map(|_| x).product::<F128>();
    for (i, e) in (0..=k).flat_map(|i| (0..DEGREE).map(move |e| (i, e))) {
        let u = |x: &[F128]| {
            let p = if e == 0 {
                ONE
            } else {
                x.iter().map(|&xj| power(xj, e)).sum()
            };
            p * x.iter().skip(i).product::<F128>()
        };
        let total: F128 = cube(k).map(|x| u(&x)).sum();
        assert_eq!(
            mask_term(i, e, k, &[])
                .iter()
                .skip(1)
                .copied()
                .sum::<F128>(),
            total
        );
        for j in 0..k {
            let poly = mask_term(i, e, k, &point[..j]);
            let at_r = poly
                .iter()
                .enumerate()
                .map(|(t, c)| *c * power(r, t))
                .sum::<F128>();
            let direct = cube(k - j - 1)
                .map(|s| u(&[&point[..j], &[r], &s[..]].concat()))
                .sum::<F128>();
            assert_eq!(at_r, direct, "σ_{{{i},{e}}} at prefix {j}");
        }
        assert_eq!(mask_term(i, e, k, &point)[0], u(&point));
    }
}
