//! Batch `router.cycles` binds all five router cycle relations at one cycle point.
//! Coverage needs no member: `ports::check_port_advice_coverage` checks it at `r_3`.

pub mod ports;
pub mod router_cycle;
#[cfg(any(test, feature = "test-utils"))]
mod alone;
pub mod straddle;
pub mod verify;
pub(crate) use shape::{claims, native_inputs, native_terms, openings};
pub use shape::{output_claims, read_links, read_straddle, Cells, CycleMember, CyclesShape, GatherReads};
pub use verify::Output;
#[cfg(any(test, feature = "test-utils"))]
pub use alone::{sent_outputs, verify_alone};

use crate::points::PointsError;
use crate::proof::LinkPresence;
use crate::statement::{FamilyDescriptor, LOG_T_MAX};
use binary_jolt_arith::Layout;
use jolt_field::{JoltField, Zero, F128};
use jolt_transcript::FieldTranscript;
use jolt_verifier::stages::relations::{ConcreteSumcheck, SumcheckBatch};
use jolt_verifier::VerifierError;
pub use router_cycle::{
    RouterCycleBranch, RouterCycleBranchInputClaims, RouterCycleBranchOutputClaims,
    RouterCycleCompare, RouterCycleCompareInputClaims, RouterCycleCompareOutputClaims,
    RouterCycleMemory, RouterCycleMemoryInputClaims, RouterCycleMemoryOutputClaims,
    RouterCycleShift, RouterCycleShiftInputClaims, RouterCycleShiftOutputClaims,
    RouterCycleVariant, RouterCycleVariantInputClaims, RouterCycleVariantOutputClaims,
};
use std::sync::Arc;

/// Generated member order and low-variable-first geometry of this batch.
#[derive(SumcheckBatch)]
#[sumcheck_batch(
    round_encoding = "scheduled_width",
    no_draw_challenges,
    no_opening_values
)]
pub struct RouterCyclesBatchSumchecks<F: JoltField> {
    pub variant: RouterCycleVariant<F>,
    pub shift: RouterCycleShift<F>,
    pub memory: RouterCycleMemory<F>,
    pub compare: RouterCycleCompare<F>,
    pub branch: RouterCycleBranch<F>,
}

impl<F: JoltField> RouterCyclesBatchSumchecks<F> {
    /// Checks the low-variable-first short slots `x`, returning `PointsError` for an invalid width.
    /// This constructor does not bound `r_1`; `verify::from_upstream` checks its trace width and `for_geometry` checks the supplied trace exponent.
    pub fn new(layout: &Layout, r_1: Vec<F>, x: Vec<F>) -> Result<Self, PointsError> {
        Self::with_load(layout, r_1, x, false)
    }

    fn with_load(
        layout: &Layout,
        r_1: Vec<F>,
        x: Vec<F>,
        straddle_load: bool,
    ) -> Result<Self, PointsError> {
        let r_1 = Arc::new(r_1);
        let x = Arc::new(x);
        let memory =
            RouterCycleMemory::new_shared(layout, Arc::clone(&r_1), Arc::clone(&x), straddle_load)?;
        Ok(Self {
            variant: RouterCycleVariant::new_shared(layout, Arc::clone(&r_1), Arc::clone(&x))?,
            shift: RouterCycleShift::new_shared(layout, Arc::clone(&r_1), Arc::clone(&x))?,
            memory,
            compare: RouterCycleCompare::new_shared(layout, Arc::clone(&r_1), Arc::clone(&x))?,
            branch: RouterCycleBranch::new_shared(layout, r_1, x)?,
        })
    }
    pub fn with_families(
        layout: &Layout,
        r_1: Vec<F>,
        x: Vec<F>,
        descriptor: &FamilyDescriptor,
    ) -> Result<Self, PointsError> {
        let presence = LinkPresence::of_families(descriptor);
        let mut batch = Self::with_load(layout, r_1, x, presence.zicclsm)?;
        if presence.straddle.contains(&true) {
            batch.variant.set_straddle_presence(presence.straddle)?;
        }
        if presence.advice() {
            batch.variant.set_advice();
        }
        Ok(batch)
    }
    pub fn input_points(&self) -> Result<RouterCyclesBatchInputPoints<F>, PointsError> {
        Ok(RouterCyclesBatchInputPoints {
            variant: self.variant.input_points()?,
            shift: self.shift.input_points()?,
            memory: self.memory.input_points()?,
            compare: self.compare.input_points()?,
            branch: self.branch.input_points()?,
        })
    }

    pub fn draw_challenges<T: FieldTranscript<F>>(
        &self,
        transcript: &mut T,
    ) -> Result<RouterCyclesBatchChallenges<F>, VerifierError> {
        Ok(RouterCyclesBatchChallenges {
            variant: self.variant.draw_challenges(transcript)?,
            shift: self.shift.draw_challenges(transcript)?,
            memory: self.memory.draw_challenges(transcript)?,
            compare: self.compare.draw_challenges(transcript)?,
            branch: self.branch.draw_challenges(transcript)?,
        })
    }
}

use crate::proof::native_geometry;
router_cycles_batch_sumchecks_members!(native_geometry);
// After the listing macro, which `shape` invokes.
mod shape;

impl RouterCyclesBatchSumchecks<F128> {
    /// Constructs bounded zero short and cycle points solely to read the canonical router member geometry.
    /// Invalid point dimensions return `PointsError`.
    pub fn for_geometry(log_T: usize, layout: &Layout) -> Result<Self, PointsError> {
        if !(1..=usize::from(LOG_T_MAX)).contains(&log_T) {
            return Err(PointsError::Dimension {
                expected: usize::from(LOG_T_MAX),
                actual: log_T,
            });
        }
        use crate::claims::router_short_lane::RouterShortLaneSymbolic;
        use jolt_protocol_traits::expr::SymbolicSumcheck as _;
        Self::new(
            layout,
            vec![F128::zero(); log_T],
            vec![F128::zero(); RouterShortLaneSymbolic::new(()).rounds()],
        )
    }
}
