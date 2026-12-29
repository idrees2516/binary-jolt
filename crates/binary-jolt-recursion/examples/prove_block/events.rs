use std::{
    cell::RefCell,
    collections::BTreeSet,
    fs::File,
    io::{Result as IoResult, Write},
};

use binary_jolt_recursion::NodeAttempt;
use binary_jolt_verifier::join::union::{
    ChildKind, NodeChildren, NODE_ADVICE_BYTES, NODE_TRACE_MAX_LOG,
};
use serde_json::{json, Value};

#[derive(Default, Clone, Copy)]
struct Counts {
    nodes: usize,
    failed: usize,
    initial: usize,
    seconds: f64,
}

#[derive(Default)]
struct BlockMetrics {
    counts: Counts,
    distinct_plan_keys: BTreeSet<[u8; 32]>,
    estimated_vs_actual_rows: Vec<Value>,
}

pub(super) struct Events {
    file: Option<File>,
    metrics: RefCell<BlockMetrics>,
}

impl Events {
    pub fn new(file: Option<File>) -> Self {
        Self {
            file,
            metrics: RefCell::default(),
        }
    }

    pub fn distinct_plan_keys(&self) -> usize {
        self.metrics.borrow().distinct_plan_keys.len()
    }

    pub fn estimated_vs_actual_rows(&self) -> Vec<Value> {
        self.metrics.borrow().estimated_vs_actual_rows.clone()
    }

    pub fn write(&self, event: &Value) -> IoResult<()> {
        if let Some(mut file) = self.file.as_ref() {
            writeln!(file, "{event}")?;
        }
        Ok(())
    }

    pub fn node(&self, attempt: &NodeAttempt) -> IoResult<()> {
        let group_size = attempt.group.map(NodeChildren::get);
        let size = group_size.unwrap_or(0);
        let keys = &attempt.plan_keys[..size];
        let group = if attempt.retry { "retry" } else { "initial" };
        let interval = [attempt.interval.start, attempt.interval.end];
        let group_kind = attempt.group.map(|g| match g.kind() {
            ChildKind::Base => "base",
            ChildKind::Recursive => "recursive",
        });
        let completed = attempt.estimated_vs_actual_rows();
        let ratio = completed.map(|(est, act)| est as f64 / act.max(1) as f64);
        {
            let mut m = self.metrics.borrow_mut();
            m.counts.initial += usize::from(!attempt.retry);
            m.counts.failed += usize::from(attempt.failed_phase.is_some());
            m.counts.nodes += usize::from(attempt.failed_phase.is_none());
            m.counts.seconds += attempt.elapsed_seconds;
            for key in keys.iter().flatten() {
                let _ = m.distinct_plan_keys.insert(*key);
            }
            m.estimated_vs_actual_rows.push(json!({
                "interval": interval, "group": group, "group_kind": group_kind,
                "estimated_rows": attempt.estimated_rows,
                "actual_rows": attempt.expanded_rows.filter(|_| !attempt.rows_lower_bound),
                "expanded_rows": attempt.expanded_rows,
                "rows_lower_bound": attempt.rows_lower_bound,
                "ratio": ratio, "overflow": attempt.overflow,
            }));
        }
        if self.file.is_none() {
            return Ok(());
        }
        let encode =
            |ks: &[Option<[u8; 32]>]| ks.iter().map(|k| k.map(hex::encode)).collect::<Vec<_>>();
        let cold = (!matches!(attempt.failed_phase, Some("pack" | "prepare"))
            && attempt.advice_bytes.is_some())
        .then_some(attempt.distinct_plan_keys)
        .flatten();
        let (cold_builds, cache_hits) = if attempt.failed_phase == Some("pack") {
            (Some(0), Some(0))
        } else {
            (cold, cold.map(|n| size - n))
        };
        self.write(&json!({
            "kind": "node", "route": attempt.route, "interval": interval, "group": group,
            "group_kind": group_kind, "group_size": group_size,
            "child_intervals": &attempt.child_intervals[..size],
            "child_keys": encode(&attempt.child_keys[..size]), "plan_keys": encode(keys),
            "distinct_plan_keys": attempt.distinct_plan_keys,
            "cache_model": "distinct_capacity_plans_per_attempt",
            "cold_plan_builds": cold_builds, "cache_hits": cache_hits,
            "advice_bytes": attempt.advice_bytes, "advice_cap": NODE_ADVICE_BYTES,
            "proof_bytes": attempt.proof_bytes, "frame_bytes": attempt.frame_bytes,
            "estimated_rows": attempt.estimated_rows, "expanded_rows": attempt.expanded_rows,
            "estimated_vs_actual_rows": completed.map(|(estimated, actual)| json!({
                "estimated": estimated, "actual": actual, "ratio": ratio,
            })),
            "rows_lower_bound": attempt.rows_lower_bound,
            "row_cap": 1usize << NODE_TRACE_MAX_LOG,
            "prove_seconds": attempt.prove_seconds, "verify_seconds": attempt.verify_seconds,
            "overflow": attempt.overflow, "failed_phase": attempt.failed_phase,
            "error": attempt.error, "elapsed_seconds": attempt.elapsed_seconds,
        }))
    }

    pub fn summary(&self, chunks: usize) -> IoResult<()> {
        let (counts, distinct_plan_keys) = {
            let metrics = self.metrics.borrow();
            (metrics.counts, metrics.distinct_plan_keys.len())
        };
        self.write(&json!({
            "kind": "tree", "chunks": chunks, "nodes": counts.nodes,
            "failed_attempts": counts.failed,
            "extra_nodes": counts.nodes.saturating_sub(counts.initial),
            "node_seconds": counts.seconds,
            "node.distinct_plan_keys": distinct_plan_keys,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use binary_jolt_recursion::{node_rows::NodeRowsError, PipelineResult};
    use keccak_rv_verifier_guest::aggregator::{node_children, PackError};

    fn emitted(attempt: &NodeAttempt) -> PipelineResult<Value> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("events.jsonl");
        Events::new(Some(File::create(&path)?)).node(attempt)?;
        Ok(serde_json::from_slice(&std::fs::read(path)?)?)
    }

    // keep: (b) a malformed group must produce a failure event before dispatch
    #[test]
    fn malformed_group_event() -> PipelineResult<()> {
        let mut attempt = NodeAttempt::default();
        let code = node_children(&[]).err().ok_or("accepted malformed group")?;
        attempt.record_failure("pack", &PackError::Invalid(code));
        let event = emitted(&attempt)?;
        assert_eq!(event["failed_phase"], "pack");
        assert_eq!(event["overflow"], false);
        assert!(event["group_size"].is_null());
        Ok(())
    }

    // keep: (a) a trace stopped one row beyond budget reports a lower bound and no proof
    #[test]
    fn failed_node_event() -> PipelineResult<()> {
        let mut attempt = NodeAttempt {
            group: Some(NodeChildren::new(ChildKind::Recursive, 4)?),
            advice_bytes: Some(1024),
            retry: true,
            ..NodeAttempt::default()
        };
        attempt.record_failure("prepare", &NodeRowsError::AboveCap { rows: 11, cap: 10 });
        let event = emitted(&attempt)?;
        assert_eq!(event["failed_phase"], "prepare");
        assert_eq!(event["group"], "retry");
        assert_eq!(event["expanded_rows"], 11);
        assert_eq!(event["rows_lower_bound"], true);
        assert_eq!(event["overflow"], true);
        assert!(event["proof_bytes"].is_null());
        Ok(())
    }

    // keep: (a) block metrics aggregate distinct plan keys across nodes and record estimated vs actual rows even without an event file
    #[test]
    fn block_metrics_track_distinct_plan_keys_and_row_estimates() -> PipelineResult<()> {
        let events = Events::new(None);
        let mut first = NodeAttempt {
            interval: 0..2,
            group: Some(NodeChildren::new(ChildKind::Base, 2)?),
            distinct_plan_keys: Some(2),
            estimated_rows: Some(40_000_000),
            expanded_rows: Some(50_000_000),
            ..NodeAttempt::default()
        };
        first.plan_keys[0] = Some([1_u8; 32]);
        first.plan_keys[1] = Some([2_u8; 32]);
        let mut second = NodeAttempt {
            interval: 2..3,
            group: Some(NodeChildren::new(ChildKind::Base, 1)?),
            distinct_plan_keys: Some(1),
            estimated_rows: Some(20_000_000),
            expanded_rows: Some(25_000_000),
            ..NodeAttempt::default()
        };
        second.plan_keys[0] = Some([2_u8; 32]);
        let mut stopped = NodeAttempt {
            interval: 0..3,
            group: Some(NodeChildren::new(ChildKind::Base, 3)?),
            distinct_plan_keys: Some(2),
            estimated_rows: Some(68_000_000),
            ..NodeAttempt::default()
        };
        stopped.record_failure("prepare", &NodeRowsError::AboveCap { rows: 11, cap: 10 });
        events.node(&first)?;
        events.node(&second)?;
        events.node(&stopped)?;
        assert_eq!(events.distinct_plan_keys(), 2);
        let rows = events.estimated_vs_actual_rows();
        assert_eq!(rows.len(), 3);
        assert_eq!(rows[0]["estimated_rows"], 40_000_000);
        assert_eq!(rows[0]["actual_rows"], 50_000_000);
        assert_eq!(rows[0]["rows_lower_bound"], false);
        assert_eq!(rows[0]["ratio"], 0.8);
        assert_eq!(rows[1]["interval"], json!([2, 3]));
        assert_eq!(rows[1]["ratio"], 0.8);
        assert!(rows[2]["actual_rows"].is_null());
        assert_eq!(rows[2]["expanded_rows"], 11);
        assert_eq!(rows[2]["rows_lower_bound"], true);
        assert!(rows[2]["ratio"].is_null());
        Ok(())
    }
}
