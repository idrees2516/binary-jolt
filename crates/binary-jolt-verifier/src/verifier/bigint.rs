//! Combine trace gathers at the shared router cycle point.

use crate::domain::StageDomain;
use crate::stages::reduce::cycles::bits_reduction::BitsColumnClaim;
use jolt_field::F128;

pub fn merge_columns<D: StageDomain>(
    domain: &D,
    first: Option<BitsColumnClaim<F128, D::Value>>,
    second: Option<BitsColumnClaim<F128, D::Value>>,
) -> Option<BitsColumnClaim<F128, D::Value>> {
    match (first, second) {
        (Some(mut first), Some(second)) => {
            first.value = domain.add(&first.value, &second.value);
            first.support.extend(second.support);
            Some(first)
        }
        (first, second) => first.or(second),
    }
}
