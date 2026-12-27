//! Batch `spartan.outer` over the lane: draws `tau` and verifies `SpartanOuter`.

use super::spartan_outer::SpartanOuterOutputClaims;
use super::{
    SpartanLaneBatchOutputClaims, SpartanLaneBatchOutputPoints, SpartanLaneBatchSumchecks,
    LANE_ROW_VARIABLES,
};
use crate::error::BinaryJoltVerifierError;
use crate::grinding::{PhaseSite, VectorChallenges};
use crate::points::PointsError;
use jolt_field::{JoltField, F128};
use jolt_transcript::FieldTranscript;
use jolt_verifier::VerifierError;

/// The three wire values of batch `spartan.outer`, in wire order.
pub type LaneValues = SpartanOuterOutputClaims<F128>;

/// Verified outer claims at `ρ_1 ++ r_1`, consumed by batch `router.slots`
/// (`RouterShort`) and, through `r_1`, by batches `router.cycles` and
/// `reduce.cycles`.
pub struct Output<V = F128> {
    /// `az`, `bz`, `cz`: `A`, `B′` and `C″` at `ρ_1 ++ r_1`.
    pub claims: OutputClaims<V>,
    /// The shared point `ρ_1 ++ r_1`, low variable first in each part.
    pub points: SpartanLaneBatchOutputPoints<F128>,
}

/// The batch's output cells over any value domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputClaims<V> {
    pub spartan_outer: SpartanOuterOutputClaims<V>,
}

impl<V> Output<V> {
    /// `ρ_1`, the six row coordinates of the outer point.
    pub fn rho_1(&self) -> Result<&[F128], PointsError> {
        let point = &self.points.spartan_outer.az;
        point
            .get(..LANE_ROW_VARIABLES)
            .ok_or(PointsError::Dimension {
                expected: LANE_ROW_VARIABLES,
                actual: point.len(),
            })
    }

    /// `r_1`, the cycle suffix after the six row coordinates.
    pub fn r_1(&self) -> Result<&[F128], PointsError> {
        let point = &self.points.spartan_outer.az;
        point
            .get(LANE_ROW_VARIABLES..)
            .ok_or(PointsError::Dimension {
                expected: LANE_ROW_VARIABLES,
                actual: point.len(),
            })
    }
}

/// Draws `tau` of `6 + log T` coordinates, row
/// coordinates first, on the protocol transcript.
pub fn from_log_T<T: FieldTranscript<F128>>(
    log_T: usize,
    transcript: &mut T,
    vectors: &mut impl VectorChallenges<T>,
) -> Result<SpartanLaneBatchSumchecks<F128>, BinaryJoltVerifierError> {
    draw_outer(log_T, &[], transcript, vectors).map(|(lane, _)| lane)
}

/// The native and product checks draw independent points under the same grind.
pub fn draw_outer<T: FieldTranscript<F128>>(
    log_T: usize,
    product_rounds: &[usize],
    transcript: &mut T,
    vectors: &mut impl VectorChallenges<T>,
) -> Result<(SpartanLaneBatchSumchecks<F128>, Vec<Vec<F128>>), BinaryJoltVerifierError> {
    let (tau, product) = vectors.phase(transcript, PhaseSite::F2, |draws| {
        draws.outer_points(LANE_ROW_VARIABLES + log_T, product_rounds)
    })?;
    record!(fields("tau", &tau));
    let batch = SpartanLaneBatchSumchecks::new(log_T, tau).map_err(|error| {
        VerifierError::StageClaimSumcheckFailed {
            stage: "spartan.outer".to_owned(),
            reason: error.to_string(),
        }
    })?;
    Ok((batch, product))
}

/// Places the three wire values as the batch's output claims.
pub fn expand(values: &LaneValues) -> SpartanLaneBatchOutputClaims<F128> {
    SpartanLaneBatchOutputClaims {
        spartan_outer: values.clone(),
    }
}

impl<F: JoltField> From<SpartanLaneBatchOutputClaims<F>> for OutputClaims<F> {
    fn from(claims: SpartanLaneBatchOutputClaims<F>) -> Self {
        Self {
            spartan_outer: claims.spartan_outer,
        }
    }
}
