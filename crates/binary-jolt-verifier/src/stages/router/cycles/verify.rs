//! The upstream inputs, the link draws and the advice coverage of the five cycle reductions.

use jolt_field::{JoltField, F128};
use jolt_transcript::{ClaimDomain, FieldTranscript};
use jolt_verifier::VerifierError;

use super::ports::PortLinkDraws;
use super::router_cycle::{
    RouterCycleBranchInputClaims, RouterCycleBranchOutputClaims, RouterCycleCompareInputClaims,
    RouterCycleCompareOutputClaims, RouterCycleMemoryInputClaims, RouterCycleMemoryOutputClaims,
    RouterCycleShiftInputClaims, RouterCycleShiftOutputClaims, RouterCycleVariantInputClaims,
    RouterCycleVariantOutputClaims,
};
use super::straddle::{StraddleDraws, StraddleValues};
use super::{
    RouterCyclesBatchChallenges, RouterCyclesBatchInputClaims, RouterCyclesBatchInputPoints,
    RouterCyclesBatchOutputClaims, RouterCyclesBatchOutputPoints, RouterCyclesBatchSumchecks,
};
use crate::commitment::BitsCommitmentScheme;
use crate::error::BinaryJoltVerifierError;
use crate::grinding::{PhaseSite, VectorChallenges};
use crate::points::PointsError;
use crate::proof::{RouterCycleValues, RouterFoldValues};
use crate::stages::router::slots::{self as router_slots, Output as ShortOutput};
use crate::stages::spartan::lane::Output as SpartanOuterBatchOutput;
use crate::statement::CheckedInputs;

/// Verified router-cycle cells consumed by batches `memory.read`, `memory.bytecode` and `reduce.cycles` at low-variable-first points.
pub struct Output<V = F128> {
    /// Word, kind and committed values consumed by batches `memory.read`, `memory.bytecode` and `reduce.cycles`.
    pub claims: CycleClaims<V>,
    /// Inner-first, cycle-last cell points consumed by batches `memory.read`, `memory.bytecode` and `reduce.cycles`.
    pub points: RouterCyclesBatchOutputPoints<F128>,
    pub straddle: Option<(StraddleDraws, StraddleValues<V>)>,
    /// The port links' draws, consumed by the Keccak early link and the late
    /// links of `reduce.ports`; empty without port links.
    pub ports: PortLinkDraws,
    /// `inc_link` when a port link owns it, reduced by `BitsReduction.IncLink`.
    pub port_inc_link: Option<V>,
    /// Reflected source openings from the Xgf128 gather at the shared router point.
    pub reflected: Option<[V; 3]>,
}

/// The batch's output cells over any value domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CycleClaims<V = F128> {
    pub variant: RouterCycleVariantOutputClaims<V>,
    pub shift: RouterCycleShiftOutputClaims<V>,
    pub memory: RouterCycleMemoryOutputClaims<V>,
    pub compare: RouterCycleCompareOutputClaims<V>,
    pub branch: RouterCycleBranchOutputClaims<V>,
}

impl<F: JoltField> From<RouterCyclesBatchOutputClaims<F>> for CycleClaims<F> {
    fn from(claims: RouterCyclesBatchOutputClaims<F>) -> Self {
        let RouterCyclesBatchOutputClaims {
            variant,
            shift,
            memory,
            compare,
            branch,
        } = claims;
        Self {
            variant,
            shift,
            memory,
            compare,
            branch,
        }
    }
}

impl<F: JoltField> From<CycleClaims<F>> for RouterCyclesBatchOutputClaims<F> {
    fn from(claims: CycleClaims<F>) -> Self {
        let CycleClaims {
            variant,
            shift,
            memory,
            compare,
            branch,
        } = claims;
        Self {
            variant,
            shift,
            memory,
            compare,
            branch,
        }
    }
}

impl<V> Output<V> {
    /// Borrows the common cycle point read by batches `memory.read`, `memory.bytecode` and `reduce.cycles`.
    pub fn r_3(&self) -> &[F128] {
        &self.points.branch.branch
    }
}

/// Concrete cycle batch and its five consumed short folds.
pub struct Inputs {
    pub batch: RouterCyclesBatchSumchecks<F128>,
    pub claims: RouterCyclesBatchInputClaims<F128>,
    pub points: RouterCyclesBatchInputPoints<F128>,
}

/// Converts batch `spartan.outer`'s cycle suffix and batch `router.slots`'s router folds into cycle-batch inputs.
/// Short slots and cycle points are low-variable-first; invalid dimensions return `PointsError`.
pub fn from_upstream<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    spartan_outer: &SpartanOuterBatchOutput,
    router_slots: &ShortOutput,
) -> Result<Inputs, PointsError> {
    let (batch, points) = batch(checked, spartan_outer, router_slots)?;
    let claims = input_values(&router_slots::verify::values(&router_slots.claims));
    Ok(Inputs {
        batch,
        claims,
        points,
    })
}

/// Converts the five canonical short wire folds to cycle input cells.
pub fn input_values(values: &RouterFoldValues) -> RouterCyclesBatchInputClaims<F128> {
    RouterCyclesBatchInputClaims {
        variant: RouterCycleVariantInputClaims {
            fold: values.variant,
        },
        shift: RouterCycleShiftInputClaims { fold: values.shift },
        memory: RouterCycleMemoryInputClaims {
            fold: values.memory,
        },
        compare: RouterCycleCompareInputClaims {
            fold: values.compare,
        },
        branch: RouterCycleBranchInputClaims {
            fold: values.branch,
        },
    }
}

/// `count_m + Σ_P count_P + Advice(r_3)`, which is zero when advice coverage holds.
pub(crate) fn advice_residual<D: ClaimDomain<F128>>(
    domain: &D,
    values: &RouterCycleValues<D::Value>,
    count_m: D::Value,
) -> D::Value {
    let counts = (values.ports.flags.iter()).fold(count_m, |sum, link| domain.add(&sum, &link.count));
    match &values.advice {
        Some(advice) => domain.add(&counts, advice),
        None => counts,
    }
}

pub(crate) fn advice_mismatch() -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: "router.cycles".to_owned(),
        reason: "advice coverage disagrees with Advice(r_3)".to_owned(),
    }
}

/// The cycle batch and its input points at the upstream points.
pub(crate) fn batch<S: BitsCommitmentScheme, V>(
    checked: &CheckedInputs<'_, S>,
    spartan_outer: &SpartanOuterBatchOutput<V>,
    router_slots: &ShortOutput<V>,
) -> Result<
    (
        RouterCyclesBatchSumchecks<F128>,
        RouterCyclesBatchInputPoints<F128>,
    ),
    PointsError,
> {
    let r_1 = spartan_outer.r_1()?;
    if r_1.len() != checked.log_T() {
        return Err(PointsError::Dimension {
            expected: checked.log_T(),
            actual: r_1.len(),
        });
    }
    let batch = RouterCyclesBatchSumchecks::with_port_families(
        checked.layout(),
        r_1.to_vec(),
        router_slots.x.clone(),
        checked.families(),
        checked.port_links(),
    )?;
    let points = batch.input_points()?;
    Ok((batch, points))
}

/// Draws the port and straddle link challenges before the first link input.
pub fn draw_links<S: BitsCommitmentScheme, T: FieldTranscript<F128>>(
    checked: &CheckedInputs<'_, S>,
    batch: &RouterCyclesBatchSumchecks<F128>,
    transcript: &mut T,
    vectors: &mut impl VectorChallenges<T>,
) -> Result<
    (
        RouterCyclesBatchChallenges<F128>,
        PortLinkDraws,
        Option<StraddleDraws>,
    ),
    BinaryJoltVerifierError,
> {
    if checked.hosting()?.link_groups().is_empty() {
        return Ok((
            batch.draw_challenges(transcript)?,
            PortLinkDraws::default(),
            None,
        ));
    }
    let (ports, straddle) = vectors.phase(transcript, PhaseSite::Link, |draws| {
        let mut draw = |group| draws.vector(group).map_err(BinaryJoltVerifierError::from);
        let ports = checked.port_links().draw_groups(&mut draw)?;
        let straddle = checked
            .layout()
            .configuration()
            .zicclsm()
            .then(|| StraddleDraws::draw_groups(checked.families().straddle_records(), &mut draw))
            .transpose()?;
        Ok::<_, BinaryJoltVerifierError>((ports, straddle))
    })?;
    Ok((batch.draw_challenges(transcript)?, ports, straddle))
}

// keep: (b) A lone Zbc table needs advice coverage but no reflected register openings.
#[cfg(test)]
#[test]
fn carryless_only_has_no_native_link() {
    use crate::proof::LinkPresence;
    use binary_jolt_arith::{Addon, Configuration};
    let presence = LinkPresence::of_exponents(Configuration::RV64I.with(Addon::Zbc), &[1]);
    assert!(presence.advice());
    assert!(!presence.gf);
    assert!(presence.binary);
}
