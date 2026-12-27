//! T26 capacity enforcement for joint BitZ + Keccak tick schedules.

use binary_jolt_verifier::bitz::exponent::batch::Batch;
use binary_jolt_verifier::bitz::plan::Levels;
use binary_jolt_verifier::chains::Chains;

use super::super::ticks::{Front, Plan};
use super::abi::{
    JointError, DEVICE_COMMAND_BYTES, DEVICE_HEADER_BYTES, MAX_BITZ_LAYERS, MAX_BITZ_ROUNDS,
    MAX_COMMANDS, MAX_FORESTS, PLAN_REGION_BYTES,
};

/// Capacity-checked joint schedule validation.
#[derive(Debug)]
pub(crate) struct JointPlan;

impl JointPlan {
    /// Lower `chains` and `levels` and check the T26 capacity ceilings.
    pub(crate) fn lower(
        chains: Chains<'_>,
        levels: &Levels,
        front: Front,
        _arena_base: u64,
        _diagnostics: bool,
    ) -> Result<Self, JointError> {
        let plan = Plan::lower(chains, levels, front)?;
        let batch = Batch::new(levels);
        let forest_count = batch.forest_count();
        let bitz_layers = batch.layers().count();
        let max_bitz_rounds = batch
            .layers()
            .map(|layer| layer.parent_vars())
            .max()
            .unwrap_or(0);
        if plan.command_count() > MAX_COMMANDS
            || forest_count > MAX_FORESTS
            || bitz_layers > MAX_BITZ_LAYERS
            || max_bitz_rounds > MAX_BITZ_ROUNDS
        {
            return Err(JointError::Capacity);
        }
        if (DEVICE_HEADER_BYTES + plan.command_count() * DEVICE_COMMAND_BYTES) as u64
            > PLAN_REGION_BYTES
        {
            return Err(JointError::Capacity);
        }
        Ok(Self)
    }
}
