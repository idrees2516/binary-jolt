//! Reed–Solomon encoding in evaluation form, the QUASI codewords (the paper's Section 2.2).
//!
//! A `k`-symbol stripe is the polynomial `P(x) = Σ_i stripe[i] · x^i` (the first byte the constant term) and
//! its length-`n` codeword is `(P(α_0), …, P(α_{n-1}))` on the evaluation points `α_j = 2^j`. Distinct
//! polynomials of degree below `k` agree on at most `k − 1` points, so distinct codewords differ in at least
//! `n − k + 1` coordinates, the minimum distance the coverage lemmas need. Encoding a coordinate is Horner's
//! rule: `k` field products on the log/exp tables.

use super::gf256::Field;

/// Encodes `stripe` (length `k` ≤ `n ≤ 255`) into the `n` bytes of `codeword`: coordinate `j` is `P(2^j)`.
pub fn encode(field: &Field, stripe: &[u8], codeword: &mut [u8]) {
    let n = codeword.len();
    assert!(stripe.len() <= n && n <= 255);
    for j in 0..n {
        let alpha = field.point(j);
        let mut acc = 0;
        for &coefficient in stripe.iter().rev() {
            acc = field.mul(acc, alpha) ^ coefficient;
        }
        codeword[j] = acc;
    }
}

#[cfg(test)]
use alloc::vec::Vec;

/// The number of positions at which the encodings of two distinct stripes agree: at most `k − 1`, the
/// complement of the `n − k + 1` minimum distance.
#[cfg(test)]
pub fn agreements(field: &Field, stripe: &[u8], other: &[u8], n: usize) -> usize {
    let mut one = [0; 255];
    let mut two = [0; 255];
    encode(field, stripe, &mut one[..n]);
    encode(field, other, &mut two[..n]);
    one[..n].iter().zip(&two[..n]).filter(|(a, b)| a == b).count()
}

/// Solves the Vandermonde system for the `k` coefficients of the degree-below-`k` polynomial through the
/// points `(2^j, y_j)` of `positions`, by Gaussian elimination over GF(2^8). The tests' erasure decoder: any
/// `k` distinct coordinates carry the same information as the stripe itself.
#[cfg(test)]
fn lagrange_to_coefficients(field: &Field, positions: &[usize], values: &[u8], out: &mut [u8]) {
    let k = out.len();
    assert_eq!(positions.len(), values.len());
    assert_eq!(positions.len(), k);
    // Rows of the Vandermonde system: `Σ_i c_i · (2^j)^i = y_j`, one row per position.
    let mut matrix = [[0u8; 256]; 256];
    let mut rhs = [0u8; 256];
    for (row, (&j, &y)) in positions.iter().zip(values).enumerate() {
        let mut power = 1;
        for column in 0..k {
            matrix[row][column] = power;
            power = field.mul(power, field.point(j));
        }
        rhs[row] = y;
    }
    // Forward elimination: the leading coefficient of each pivot column.
    for column in 0..k {
        let pivot = (column..k).find(|&r| matrix[r][column] != 0).expect("distinct points");
        matrix.swap(column, pivot);
        rhs.swap(column, pivot);
        let inverse = field.inv(matrix[column][column]);
        for j in (column + 1)..k {
            if matrix[j][column] == 0 {
                continue;
            }
            let factor = field.mul(matrix[j][column], inverse);
            for c in column..k {
                matrix[j][c] ^= field.mul(factor, matrix[column][c]);
            }
            rhs[j] ^= field.mul(factor, rhs[column]);
        }
    }
    // Back substitution, from the constant term up.
    for row in (0..k).rev() {
        let mut sum = rhs[row];
        for column in (row + 1)..k {
            sum ^= field.mul(matrix[row][column], out[column]);
        }
        out[row] = field.mul(sum, field.inv(matrix[row][row]));
    }
}

#[test]
fn distinct_stripes_agree_on_few_coordinates() {
    // Two codewords that agree on `k` coordinates are equal, the coverage argument's heart: distinct stripes
    // agree on at most `k − 1` of `n` coordinates, the complement of the `n − k + 1` minimum distance.
    let field = Field::new();
    for &(k, n) in &[(24, 70), (8, 70), (32, 187), (2, 4), (32, 34)] {
        let stripe: Vec<_> = (0..k).map(|i| (i * 37 + 11) as u8).collect();
        let other: Vec<_> = (0..k).map(|i| (i * 41 + 7) as u8).collect();
        let same = agreements(&field, &stripe, &other, n);
        assert!(same <= k - 1, "{same} agreements for k {k}, need at most {}", k - 1);
    }
}

#[test]
fn any_k_coordinates_determine_the_stripe() {
    // The erasure decoder the honest-party coverage lemmas rest on: from any `k` distinct coordinates the
    // stripe's coefficients come back exactly.
    let field = Field::new();
    let (k, n) = (24, 70);
    let stripe: Vec<_> = (0..k).map(|i| (i * 37 + 11) as u8).collect();
    let mut codeword = [0; 255];
    encode(&field, &stripe, &mut codeword[..n]);
    let positions = [0, 1, 3, 7, 15, 31, 63, 69, 5, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 2, 4, 6, 8, 10];
    let values: Vec<u8> = positions.iter().map(|&j| codeword[j]).collect();
    let mut recovered = [0; 24];
    lagrange_to_coefficients(&field, &positions, &values, &mut recovered);
    assert_eq!(recovered.as_slice(), stripe.as_slice());
}
