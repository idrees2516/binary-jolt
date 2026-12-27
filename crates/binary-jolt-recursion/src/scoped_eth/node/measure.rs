use std::{cell::RefCell, collections::BTreeMap};

use binary_jolt_verifier::join::{
    group::{AuthenticatedNode, IntervalReceipt, VerifiedInterval},
    union::{encode_output, NodePublicInput, NODE_PHASE_WORD, NODE_SUCCESS},
};
use common::jolt_device::MemoryLayout;
use jolt_riscv::RamAccess;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use super::{
    BigintCounts, HostNode, KeccakTrace, NodeProof, NodeResult, NodeRowsError, ObservedCounts,
    PcProfile, PreparedNodeTrace, RecordCounts, ScopedFrameInput,
};
use crate::{node_rows::TRACE_CAP, recursion_union::Phase};

#[derive(Clone, Copy, Deserialize, Eq, PartialEq, Serialize)]
pub(crate) struct ScopedNodeGeometry {
    pub(crate) executed_rows: usize,
    pub(crate) padded_rows: usize,
    pub(crate) actual_m: RecordCounts,
    pub(crate) bigint: BigintCounts,
    pub(crate) log_ram: u8,
    pub(crate) final_pc: u64,
}

#[derive(Default)]
pub(super) struct Observation<'a> {
    pub(super) counts: Option<&'a RefCell<ObservedCounts>>,
    pub(super) census: Option<&'a RefCell<NodeCensus>>,
    pub(super) track_geometry: bool,
}

#[derive(Default)]
pub(crate) struct NodeCensus {
    phase: Option<Phase>,
    rows: BTreeMap<Option<Phase>, usize>,
    status: Option<u64>,
    phase_start: usize,
    observed_rows: usize,
    profile: Option<PcProfile>,
}

impl NodeCensus {
    pub(super) fn observe(
        &mut self,
        layout: &MemoryLayout,
        access: RamAccess,
        pc: u64,
        row: usize,
    ) {
        self.observed_rows = row + 1;
        if let RamAccess::Write(write) = access {
            if write.address == layout.output_start {
                self.status = Some(write.post_value);
            } else if write.address == layout.output_start + NODE_PHASE_WORD as u64 * 8 {
                *self.rows.entry(self.phase).or_default() += self.observed_rows - self.phase_start;
                self.phase_start = self.observed_rows;
                self.phase = Phase::from_marker(write.post_value);
            }
        }
        if let Some(profile) = &mut self.profile {
            profile.observe(row, pc, self.phase);
        }
    }

    pub(crate) fn report(
        mut self,
        geometry: Option<&ScopedNodeGeometry>,
        counts: &ObservedCounts,
    ) -> Value {
        if self.observed_rows > self.phase_start {
            *self.rows.entry(self.phase).or_default() += self.observed_rows - self.phase_start;
        }
        let phases: Vec<_> = self
            .rows
            .iter()
            .map(|(phase, rows)| json!({"phase": format!("{phase:?}"), "rows": rows}))
            .collect();
        json!({
            "phases": phases,
            "executed_rows": self.observed_rows,
            "natural_rows": self.observed_rows,
            "padded_rows": geometry.map(|geometry| geometry.padded_rows),
            "actual_m": geometry.map(|g| g.actual_m),
            "guest_status": self.status.map(|status| if status == NODE_SUCCESS { 0 } else { status }),
            "bigint_counts": counts.bigint,
            "straddle_counts": [counts.straddle_load, counts.straddle_store],
        })
    }
}

impl HostNode {
    pub(crate) fn census_scoped(
        &self,
        public: &[u8],
        advice: &[u8],
    ) -> (Value, NodeResult<ScopedNodeGeometry>) {
        let (report, result, _) = self.profile_scoped(public, advice, None);
        (report, result)
    }

    /// Executes without proving, optionally charging every row to its ELF symbol.
    pub(crate) fn profile_scoped(
        &self,
        public: &[u8],
        advice: &[u8],
        profile: Option<PcProfile>,
    ) -> (Value, NodeResult<ScopedNodeGeometry>, Option<PcProfile>) {
        let (report, trace, profile) = self.profile_trace(public, advice, profile);
        let geometry = trace.map(|replay| replay.geometry);
        (report, geometry, profile)
    }

    fn profile_trace(
        &self,
        public: &[u8],
        advice: &[u8],
        profile: Option<PcProfile>,
    ) -> (
        Value,
        NodeResult<PreparedNodeTrace<KeccakTrace>>,
        Option<PcProfile>,
    ) {
        let census = RefCell::new(NodeCensus {
            profile,
            ..NodeCensus::default()
        });
        let counts = RefCell::new(ObservedCounts::default());
        let result = self.prepare_trace(
            public,
            advice,
            false,
            Observation {
                counts: Some(&counts),
                census: Some(&census),
                track_geometry: true,
            },
            |_, _| {},
        );
        let geometry = result.as_ref().ok().map(|replay| &replay.geometry);
        let mut census = census.into_inner();
        let profile = census.profile.take();
        (
            census.report(geometry, &counts.into_inner()),
            result,
            profile,
        )
    }

    pub(crate) fn prove_scoped(
        &self,
        public: &[u8],
        advice: &[u8],
        report: Option<&mut Value>,
        phase: impl FnMut(&'static str, f64),
    ) -> NodeResult<(NodeProof, ScopedNodeGeometry)> {
        let census = RefCell::new(NodeCensus::default());
        let counts = RefCell::new(ObservedCounts::default());
        let prepared = self.prepare_witness(
            public,
            advice,
            Observation {
                counts: report.as_ref().map(|_| &counts),
                census: report.as_ref().map(|_| &census),
                track_geometry: true,
            },
            phase,
        );
        if let Some(report) = report {
            let geometry = prepared.as_ref().ok().map(|trace| &trace.geometry);
            *report = census.into_inner().report(geometry, &counts.into_inner());
        }
        let prepared = prepared?;
        let geometry = prepared.geometry;
        let proof = self.frame_proved(self.dispatch(prepared.into_request())?)?;
        let _ = self.verify_scoped_frame(&proof.frame, public, advice, &geometry)?;
        Ok((proof, geometry))
    }

    pub(crate) fn replay_scoped(
        &self,
        public: &[u8],
        advice: &[u8],
        receipt: &IntervalReceipt,
        observed: Option<&RefCell<ObservedCounts>>,
    ) -> NodeResult<ScopedNodeGeometry> {
        let replay = self.prepare_trace(
            public,
            advice,
            false,
            Observation {
                counts: observed,
                census: None,
                track_geometry: true,
            },
            |_, _| {},
        )?;
        if replay.statement.device.outputs != encode_output(receipt)? {
            return Err("node execution produced a different receipt from the proof".into());
        }
        Ok(replay.geometry)
    }

    pub(crate) fn verify_scoped_frame<'a>(
        &self,
        frame: &'a [u8],
        public: &[u8],
        advice: &[u8],
        geometry: &ScopedNodeGeometry,
    ) -> NodeResult<(VerifiedInterval<AuthenticatedNode>, &'a [u8])> {
        let context = NodePublicInput::parse(public)?.context;
        self.verify_frame_using(frame, context, Some(geometry.frame_input(public, advice)?))
    }
}

impl ScopedNodeGeometry {
    pub(crate) fn frame_input<'a>(
        &self,
        public: &'a [u8],
        advice: &'a [u8],
    ) -> NodeResult<ScopedFrameInput<'a>> {
        let counts = self.actual_m;
        let log_trace = u8::try_from(
            self.padded_rows
                .checked_ilog2()
                .ok_or(NodeRowsError::Overflow)?,
        )?;
        if !self.padded_rows.is_power_of_two() || self.padded_rows > TRACE_CAP {
            return Err("invalid Node trace size".into());
        }
        Ok(ScopedFrameInput {
            public,
            advice,
            counts,
            log_trace,
            log_ram: self.log_ram,
            final_pc: self.final_pc,
        })
    }
}
