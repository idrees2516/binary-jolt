use std::mem::size_of;

use binary_jolt_arith::{Bytecode, Layout};
use binary_jolt_transcript::schedule::Failure;
use binary_jolt_verifier::bitz::bridge::slots::SlotsShape;
use binary_jolt_verifier::statement::FamilyDescriptor;
use jolt_field::F128;

use super::{Shape, StreamArtifacts};
use crate::backend::{CyclesLayout, RouterLayouts, SlotsLayout};
use crate::device::schedule::router_cycles::bridge::{
    BridgeProjectionCapacity, BridgeProjectionLayout, CompactBridgeLayout,
};
use crate::device::schedule::router_cycles::HostedCyclesCapacity;
use crate::device::schedule::router_slots::CrossingUploadLayout;
use crate::device::schedule::ScheduleError;

const MAX_DENSE_BRIDGE_PROJECTION_BYTES: usize = 256 << 20;

/// The exit fields after `c_native` of the slot shape's exit (`c_mem`, then
/// one delta per ported Xbigint class and Keccak partition).
pub(crate) fn family_prefix_shares(families: &FamilyDescriptor) -> usize {
    SlotsShape::exit(families).width() - 1
}

impl Shape {
    /// Declares the slot batch for this program. An occupied prefix has
    /// `prefix_members` gathers with at most `prefix_pairs` factor pairs in total.
    pub fn router_slots(
        &mut self,
        layout: &Layout,
        bytecode: &Bytecode,
        prefix_members: usize,
        prefix_pairs: usize,
    ) -> Result<(), ScheduleError> {
        self.router_slots_with_shares(layout, bytecode, prefix_members, prefix_pairs, 0)
    }

    /// Declares the slot batch with `prefix_shares` port-prefix exit fields
    /// (`c_mem` and per-provider deltas) absorbed after `c_native`.
    pub fn router_slots_with_shares(
        &mut self,
        layout: &Layout,
        bytecode: &Bytecode,
        prefix_members: usize,
        prefix_pairs: usize,
        prefix_shares: usize,
    ) -> Result<(), ScheduleError> {
        self.declare_router_slots(
            layout,
            bytecode,
            prefix_members,
            prefix_pairs,
            prefix_shares,
            false,
            None,
        )
    }

    /// Declares the slot batch matching `families.has_straddle_load()` and
    /// `prefix_shares` port-prefix exit fields. When `families` carries occupied
    /// straddles, also declares crossing bitmap upload tables so resident Z3
    /// routers can stage crossing bitmaps when Z2 history has not already published them.
    pub fn router_slots_for_families(
        &mut self,
        layout: &Layout,
        bytecode: &Bytecode,
        families: &FamilyDescriptor,
        prefix_members: usize,
        prefix_pairs: usize,
        prefix_shares: usize,
    ) -> Result<(), ScheduleError> {
        self.router_slots_for_families_with_artifacts(
            layout,
            bytecode,
            families,
            prefix_members,
            prefix_pairs,
            prefix_shares,
            None,
        )
    }

    #[expect(clippy::too_many_arguments, reason = "explicit slot layout capacities")]
    pub(super) fn router_slots_for_families_with_artifacts(
        &mut self,
        layout: &Layout,
        bytecode: &Bytecode,
        families: &FamilyDescriptor,
        prefix_members: usize,
        prefix_pairs: usize,
        prefix_shares: usize,
        artifacts: Option<&mut StreamArtifacts>,
    ) -> Result<(), ScheduleError> {
        self.declare_router_slots(
            layout,
            bytecode,
            prefix_members,
            prefix_pairs,
            prefix_shares,
            families.has_straddle_load(),
            artifacts,
        )?;
        if (layout.configuration().zicclsm()
            || families.straddle_records().iter().any(Option::is_some))
            && self.routers.crossings.is_none()
        {
            self.router_crossings()?;
        }
        Ok(())
    }

    /// Declares crossing load/store bitmap and fault-latch upload tables for
    /// resident `router.slots` and `router.cycles` Zicclsm execution.
    pub fn router_crossings(&mut self) -> Result<(), ScheduleError> {
        if self.routers.crossings.is_some() {
            return Err(ScheduleError::Declared("router.crossings"));
        }
        self.routers.crossings = Some(self.declaring(CrossingUploadLayout::declare)?);
        Ok(())
    }

    #[expect(clippy::too_many_arguments, reason = "explicit slot layout capacities")]
    fn declare_router_slots(
        &mut self,
        layout: &Layout,
        bytecode: &Bytecode,
        prefix_members: usize,
        prefix_pairs: usize,
        prefix_shares: usize,
        straddle_load: bool,
        artifacts: Option<&mut StreamArtifacts>,
    ) -> Result<(), ScheduleError> {
        if self.routers.slots.is_some() {
            return Err(ScheduleError::Declared("router.slots"));
        }
        self.routers.slots = Some(self.declaring(|shape| {
            SlotsLayout::declare_with_shares(
                shape,
                layout,
                bytecode,
                prefix_members,
                prefix_pairs,
                prefix_shares,
                straddle_load,
                artifacts,
            )
        })?);
        Ok(())
    }

    pub(crate) fn router_layouts(&self) -> &RouterLayouts {
        &self.routers
    }

    /// Declares the cycle batch for these native and hosted member geometries.
    /// Each hosted declaration supplies its exact wire width and table capacities.
    pub fn router_cycles(
        &mut self,
        layout: &Layout,
        bytecode: &Bytecode,
        families: &FamilyDescriptor,
        hosted: &[HostedCyclesCapacity],
    ) -> Result<(), ScheduleError> {
        self.router_cycles_with_artifacts(layout, bytecode, families, hosted, None)
    }

    pub(super) fn router_cycles_with_artifacts(
        &mut self,
        layout: &Layout,
        bytecode: &Bytecode,
        families: &FamilyDescriptor,
        hosted: &[HostedCyclesCapacity],
        artifacts: Option<&mut StreamArtifacts>,
    ) -> Result<(), ScheduleError> {
        if self.routers.cycles.is_some() {
            return Err(ScheduleError::Declared("router.cycles"));
        }
        self.routers.cycles = Some(self.declaring(|shape| {
            CyclesLayout::declare(shape, layout, bytecode, families, hosted, artifacts)
        })?);
        Ok(())
    }

    /// Declares device tables for the L2 mapped gather projection kernel
    /// (`MappedGatherDirectory::launch_project_device`).
    #[expect(clippy::too_many_arguments, reason = "explicit arena capacities")]
    pub fn router_bridge_projection(
        &mut self,
        gather_count: usize,
        source_count: usize,
        term_count: usize,
        table_len: usize,
        points_len: usize,
        live_records: usize,
        cycles: usize,
    ) -> Result<(), ScheduleError> {
        if self.routers.bridge_projection.is_some() {
            return Err(ScheduleError::Declared("router.bridge.projection"));
        }
        self.routers.bridge_projection = Some(self.declaring(|shape| {
            BridgeProjectionLayout::declare(
                shape,
                gather_count,
                source_count,
                term_count,
                table_len,
                points_len,
                live_records,
                cycles,
            )
        })?);
        Ok(())
    }

    /// Declares device tables for the L2 52-byte compact R0 -> R1 -> R2 bridge
    /// (`launch_compact_r1_device` / `launch_compact_r2_device`).
    pub fn router_bridge_compact(
        &mut self,
        cycles: usize,
        factor_len: usize,
    ) -> Result<(), ScheduleError> {
        if self.routers.bridge_compact.is_some() {
            return Err(ScheduleError::Declared("router.bridge.compact"));
        }
        self.routers.bridge_compact =
            Some(self.declaring(|shape| CompactBridgeLayout::declare(shape, cycles, factor_len))?);
        Ok(())
    }

    /// Declares compact L2 bridge tables and, when its dense cycle-length
    /// outputs fit within `MAX_DENSE_BRIDGE_PROJECTION_BYTES`, also declares
    /// dense [`BridgeProjectionLayout`] tables; larger traces (e.g. `log_T = 26`)
    /// use `HostedCyclesProgram`'s sparse device weights to stay inside 31 GiB VRAM.
    pub(super) fn declare_router_bridge_if_fits(
        &mut self,
        prefix_members: usize,
        projection: Option<BridgeProjectionCapacity>,
    ) -> Result<(), ScheduleError> {
        if prefix_members == 0 {
            return Ok(());
        }
        let cycles = 1_usize
            .checked_shl(self.log_t())
            .ok_or_else(|| ScheduleError::at(0, Failure::TableShape))?;
        if let Some(cap) = projection.filter(|cap| {
            cap.gathers
                .saturating_add(cap.sources)
                .saturating_mul(cycles)
                .saturating_mul(size_of::<F128>())
                <= MAX_DENSE_BRIDGE_PROJECTION_BYTES
        }) {
            self.router_bridge_projection(
                cap.gathers,
                cap.sources,
                cap.terms,
                cap.tables,
                cap.points,
                cap.live_records,
                cycles,
            )?;
        }
        let tile_cycles = cycles.clamp(4, 512);
        self.router_bridge_compact(tile_cycles, 256)?;
        Ok(())
    }
}
