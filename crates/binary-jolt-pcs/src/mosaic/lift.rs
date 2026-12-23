//! The claims that flow through a MosaicPCS batch.

use crate::mosaic::layout::Placement;

/// One evaluation claim about one packed component: `p̃_i(r_i) = v_i`.
#[derive(Clone, Debug)]
pub struct MosaicClaim {
    /// The component's placement in the packed hypercube.
    pub placement: Placement,
    /// The claim's point, in the component's own variables.
    pub point: Vec<jolt_field::F128>,
    /// The claimed value.
    pub value: jolt_field::F128,
}

impl MosaicClaim {
    /// A claim from the component's placement, point, and value.
    pub fn new(placement: Placement, point: Vec<jolt_field::F128>, value: jolt_field::F128) -> Self {
        Self {
            placement,
            point,
            value,
        }
    }

    /// The lifted point `r_i ∥ s_i`: the same claim about `G̃`.
    pub fn lifted_point(&self) -> Vec<jolt_field::F128> {
        crate::mosaic::lift(&self.placement, &self.point)
    }
}

/// The single claim a batch collapses to: `G̃(r_G) = v_G`, ready for the
/// ring-switching step and the one PCS evaluation argument.
#[derive(Clone, Debug)]
pub struct BatchedClaim {
    /// The batch's final random point.
    pub point: Vec<jolt_field::F128>,
    /// `v_G = G̃(point)`.
    pub value: jolt_field::F128,
}
