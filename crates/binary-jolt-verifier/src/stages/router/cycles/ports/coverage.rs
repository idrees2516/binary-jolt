//! Advice coverage with port flag families and Xbigint classes.

use crate::bitz::bigint::BigintPlacement;
use crate::bitz::bridge::bigint::BigintCycleValues;
use crate::proof::RouterCycleValues;
use crate::domain::StageDomain;
use crate::error::BinaryJoltVerifierError;
use crate::stages::router::cycles::verify::{advice_mismatch, advice_residual};
use jolt_field::F128;

/// The bigint placement and the bridge's cycle values whose port-mode classes
/// join the advice coverage equation; `None` without a bigint bridge.
pub type PortClasses<'a, V = F128> = Option<(&'a BigintPlacement, &'a BigintCycleValues<V>)>;

/// `count_M + Σ_c count_c + count_Cl + count_Gf + Σ_P count_P = Advice(r_3)`
/// over `domain`, failing with the advice mismatch passed through `wrap`, where `advice_residual` adds
/// each `count_P` from `values.ports`. `Σ_c count_c` reads the bridge's
/// coverage tail at its port-mode classes; the bridge's record reductions
/// authenticate each `count_c`.
pub fn check_port_advice_coverage<D: StageDomain>(
    domain: &mut D,
    (values, count_m): (&RouterCycleValues<D::Value>, D::Value),
    bigint: PortClasses<'_, D::Value>,
    wrap: impl FnOnce(BinaryJoltVerifierError) -> BinaryJoltVerifierError,
) -> Result<(), BinaryJoltVerifierError> {
    let count = match bigint {
        Some((placement, cycle)) => domain.add(&count_m, &cycle.class_counts(&*domain, placement)),
        None => count_m,
    };
    let residual = advice_residual(domain, values, count);
    domain
        .check_zero(residual)
        .map_err(|error| D::error(error, || wrap(advice_mismatch().into())))
}
