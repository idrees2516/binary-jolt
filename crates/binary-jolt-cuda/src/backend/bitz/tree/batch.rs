use binary_jolt_kernels::product_tree::{
    linear_quotient, ProductRoundInterpolation, ProductTreeError,
};
use jolt_field::F128;

pub(crate) const FOREST_STATE_FIELDS: usize = 11;
pub(crate) const GLOBAL_STATE_FIELDS: usize = 6;
pub(crate) const MATRIX_FIELDS: usize = 25;

/// Rows are quotient coefficients. Columns are the native claim and round nodes.
pub(crate) fn interpolation(
    arity: usize,
    coordinate: F128,
) -> Result<[F128; MATRIX_FIELDS], ProductTreeError> {
    if !matches!(arity, 1 | 2 | 4) {
        return Err(ProductTreeError::TableShape { vars: arity });
    }
    let one = F128::from_raw(1);
    let mut matrix = [F128::default(); MATRIX_FIELDS];
    let plan = if arity == 1 {
        None
    } else {
        Some(ProductRoundInterpolation::new(arity.ilog2())?)
    };
    for column in 0..=arity {
        let mut basis = [F128::default(); 5];
        basis[column] = one;
        let coefficients = if let Some(plan) = plan {
            plan.coefficients(coordinate, basis[0], &basis[1..=arity])?
        } else {
            linear_quotient(coordinate, basis[0], basis[1])
        };
        for (row, coefficient) in coefficients.into_iter().enumerate() {
            matrix[5 * row + column] = coefficient;
        }
    }
    Ok(matrix)
}
