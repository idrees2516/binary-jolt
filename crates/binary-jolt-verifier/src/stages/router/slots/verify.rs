//! Expands and verifies the five short router fold values.
use super::RouterShortLaneInputClaims;
use super::RouterShortOutputClaims;
use super::{
    RouterSlotsBatchInputClaims, RouterSlotsBatchInputPoints, RouterSlotsBatchOutputClaims,
    RouterSlotsBatchOutputPoints, RouterSlotsBatchSumchecks,
};
use crate::commitment::BitsCommitmentScheme;
use crate::points::PointsError;
use crate::proof::RouterFoldValues;
use crate::public::routes::{short_point, RouteTensors};
use crate::stages::memory::read::ports::RamMemoryRead;
use crate::stages::spartan::lane::{
    Output as SpartanOuterBatchOutput, SpartanLaneBatchOutputPoints, SpartanOuterOutputClaims,
    LANE_ROW_VARIABLES,
};
use crate::statement::CheckedInputs;
use jolt_field::{JoltField, F128};
use std::sync::Arc;

/// Verified router folds and their low-variable-first short slots, consumed by batches `router.cycles` through `reduce.cycles`.
pub struct Output<V = F128> {
    /// Seventeen short-slot coordinates consumed by batches `router.cycles`, `memory.read`, `memory.value`, `memory.bytecode` and `reduce.cycles`.
    pub x: Vec<F128>,
    /// Five router folds consumed by batch `router.cycles`.
    pub claims: OutputClaims<V>,
    /// The bigint bridge's `c_mem`, sent after the prefix exit, which batch
    /// `memory.read` takes as one target; the prover adds its word weights.
    pub memory: Option<RamMemoryRead<V>>,
}

/// The batch's output cells over any value domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputClaims<V> {
    pub router_short: RouterShortOutputClaims<V>,
}

impl<F: JoltField> From<RouterSlotsBatchOutputClaims<F>> for OutputClaims<F> {
    fn from(claims: RouterSlotsBatchOutputClaims<F>) -> Self {
        Self {
            router_short: claims.router_short,
        }
    }
}

impl Output {
    /// Retains verified short cells and recovers the shared low-variable-first slot point.
    /// Invalid compare-router point dimensions return `PointsError`.
    pub fn new(
        claims: RouterSlotsBatchOutputClaims<F128>,
        points: RouterSlotsBatchOutputPoints<F128>,
    ) -> Result<Self, PointsError> {
        let x = output_point(&points)?;
        Ok(Self {
            x,
            claims: claims.into(),
            memory: None,
        })
    }
}

pub(crate) fn output_point(
    points: &RouterSlotsBatchOutputPoints<F128>,
) -> Result<Vec<F128>, PointsError> {
    let x = short_point(&points.router_short.compare)?;
    record!(fields("x", &x));
    Ok(x)
}

/// Concrete short relation and its consumed batch `spartan.outer` cells at `ρ_1 ++ r_1`.
pub struct Inputs {
    pub batch: RouterSlotsBatchSumchecks<F128>,
    pub claims: RouterSlotsBatchInputClaims<F128>,
    pub points: RouterSlotsBatchInputPoints<F128>,
}

/// Converts the batch `spartan.outer` lane cells into the short router relation.
/// Points are low-variable-first; malformed row or cycle dimensions return `PointsError`.
pub fn from_upstream<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    spartan_outer: &SpartanOuterBatchOutput,
) -> Result<Inputs, PointsError> {
    from_upstream_with_routes(
        checked,
        spartan_outer,
        checked
            .preprocessing()
            .route_tensors(checked.layout(), checked.families().has_straddle_load())?,
    )
}

/// Converts the batch `spartan.outer` cells using this proof's canonical lane route tensors.
/// The caller derives `routes` from `checked.layout()`; malformed row or
/// cycle dimensions return `PointsError`.
pub fn from_upstream_with_routes<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    spartan_outer: &SpartanOuterBatchOutput,
    routes: Arc<RouteTensors>,
) -> Result<Inputs, PointsError> {
    let batch = slot_batch(checked, &spartan_outer.points, routes)?;
    let outer = &spartan_outer.claims.spartan_outer;
    let claims = RouterSlotsBatchInputClaims {
        router_short: lane_inputs(outer),
    };
    let points = batch.input_points();
    Ok(Inputs {
        batch,
        claims,
        points,
    })
}

pub(crate) fn lane_inputs<V: Clone>(
    outer: &SpartanOuterOutputClaims<V>,
) -> RouterShortLaneInputClaims<V> {
    RouterShortLaneInputClaims {
        az: outer.az.clone(),
        bz: outer.bz.clone(),
        cz: outer.cz.clone(),
    }
}

pub(crate) fn slot_batch(
    checked: &CheckedInputs<'_, impl BitsCommitmentScheme>,
    points: &SpartanLaneBatchOutputPoints<F128>,
    routes: Arc<RouteTensors>,
) -> Result<RouterSlotsBatchSumchecks<F128>, PointsError> {
    let point = &points.spartan_outer.az;
    let (rho_1, r_1) =
        point
            .split_at_checked(LANE_ROW_VARIABLES)
            .ok_or(PointsError::Dimension {
                expected: LANE_ROW_VARIABLES,
                actual: point.len(),
            })?;
    if r_1.len() != checked.log_T() {
        return Err(PointsError::Dimension {
            expected: checked.log_T(),
            actual: r_1.len(),
        });
    }
    RouterSlotsBatchSumchecks::new(rho_1.to_vec(), r_1.to_vec(), routes, checked.layout())
}

impl<V> From<[V; 5]> for RouterShortOutputClaims<V> {
    fn from([variant, shift, memory, compare, branch]: [V; 5]) -> Self {
        Self {
            variant,
            shift,
            memory,
            compare,
            branch,
        }
    }
}

/// Expands the five wire folds into canonical router cells.
pub fn expand(values: &RouterFoldValues) -> RouterSlotsBatchOutputClaims<F128> {
    RouterSlotsBatchOutputClaims {
        router_short: [
            values.variant,
            values.shift,
            values.memory,
            values.compare,
            values.branch,
        ]
        .into(),
    }
}
/// Extracts the five scalar folds in wire order.
pub fn values(claims: &OutputClaims<F128>) -> RouterFoldValues {
    let c = &claims.router_short;
    RouterFoldValues {
        variant: c.variant,
        shift: c.shift,
        memory: c.memory,
        compare: c.compare,
        branch: c.branch,
    }
}
