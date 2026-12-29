//! Dynamic recursion tree state and budget-retry transitions. Keep the grouping,
//! not the old frames, when a parent consumes its children.

use std::cmp::Reverse;

use binary_jolt_verifier::join::union::MAX_NODE_CHILDREN;

use super::{
    attempt::{AdviceLookup, ChildAdvice},
    budget_midpoint, over_budget, Error, NodeProof, PipelineResult, Plan, PlanError, Range,
    WidePlan,
};

pub(super) type NodeId = usize;

pub(super) struct Output {
    pub(super) proof: NodeProof,
    shape: Shape,
    pub(super) advice: Option<ChildAdvice>,
}

impl Output {
    pub(super) fn resolve_advice(&mut self) -> AdviceLookup {
        self.advice
            .as_mut()
            .map_or(AdviceLookup::NotQueued, ChildAdvice::resolve)
    }
}

enum Shape {
    Base(Range<usize>),
    Join(Vec<Shape>),
}

impl Shape {
    fn group(mut shapes: Vec<Self>) -> PipelineResult<Self> {
        match shapes.len() {
            0 => Err(PlanError::Shape.into()),
            1 => Ok(shapes.pop().ok_or(PlanError::Shape)?),
            _ => Ok(Self::Join(shapes)),
        }
    }

    // Each refinement strictly increases the number of nodes. The largest
    // shape has one base node per chunk and only binary recursive nodes.
    fn refine(&mut self) -> PipelineResult<bool> {
        match self {
            Self::Base(range) if range.len() > 1 => {
                let mid = range.start + range.len() / 2;
                *self = Self::Join(vec![
                    Self::Base(range.start..mid),
                    Self::Base(mid..range.end),
                ]);
            }
            Self::Base(_) => return Ok(false),
            Self::Join(children) if children.len() > 2 => {
                let right = children.split_off(children.len() / 2);
                let left = std::mem::take(children);
                *children = vec![Self::group(left)?, Self::group(right)?];
            }
            Self::Join(children) => {
                let mut changed = false;
                for child in children {
                    changed |= child.refine()?;
                }
                return Ok(changed);
            }
        }
        Ok(true)
    }
}

pub(super) struct DagJob {
    pub(super) interval: Range<usize>,
    pub(super) retry: bool,
    pub(super) children: Vec<Output>,
    pub(super) can_split: bool,
}

enum DagKind {
    Base { collect_into_parent: bool },
    Join { children: Vec<NodeId> },
}

enum DagState {
    Waiting { remaining: usize },
    Ready,
    InFlight,
    Done(Option<Output>),
    Retired,
}

struct DagNode {
    interval: Range<usize>,
    parent: Option<NodeId>,
    kind: DagKind,
    retry: bool,
    state: DagState,
}

impl DagNode {
    fn base(
        interval: Range<usize>,
        parent: Option<NodeId>,
        retry: bool,
        collect_into_parent: bool,
    ) -> Self {
        Self {
            interval,
            parent,
            kind: DagKind::Base {
                collect_into_parent,
            },
            retry,
            state: DagState::Ready,
        }
    }

    fn done(output: Output, parent: Option<NodeId>) -> Self {
        Self {
            interval: output.proof.interval.clone(),
            parent,
            kind: DagKind::Base {
                collect_into_parent: false,
            },
            retry: false,
            state: DagState::Done(Some(output)),
        }
    }

    fn join(
        interval: Range<usize>,
        parent: Option<NodeId>,
        children: Vec<NodeId>,
        retry: bool,
        state: DagState,
    ) -> Self {
        Self {
            interval,
            parent,
            kind: DagKind::Join { children },
            retry,
            state,
        }
    }
}

/// Explicit recursion DAG tracking pending joins, ready leaves, and budget splits.
pub(super) struct TreeDag {
    nodes: Vec<DagNode>,
    root: Option<NodeId>,
}

impl TreeDag {
    pub(super) fn from_plan(plan: Plan) -> Self {
        let nodes = plan
            .into_nodes()
            .into_iter()
            .map(|node| {
                if node.children.is_empty() {
                    DagNode::base(node.interval, node.parent, false, false)
                } else {
                    let remaining = node.children.len();
                    DagNode::join(
                        node.interval,
                        node.parent,
                        node.children,
                        false,
                        DagState::Waiting { remaining },
                    )
                }
            })
            .collect();
        Self { nodes, root: None }
    }

    pub(super) fn from_wide(plan: WidePlan) -> PipelineResult<Self> {
        let intervals: Vec<_> = plan.intervals().collect();
        let planned = intervals.len();
        if planned == 0 {
            return Err(PlanError::Shape.into());
        }
        if planned == 1 {
            let interval = intervals.into_iter().next().ok_or(PlanError::Shape)?;
            return Ok(Self {
                nodes: vec![DagNode::base(interval, None, false, true)],
                root: None,
            });
        }
        let start = intervals.first().ok_or(PlanError::Shape)?.start;
        let end = intervals.last().ok_or(PlanError::Shape)?.end;
        let mut nodes: Vec<_> = intervals
            .into_iter()
            .map(|interval| DagNode::base(interval, Some(planned), false, true))
            .collect();
        nodes.push(DagNode::join(
            start..end,
            None,
            (0..planned).collect(),
            false,
            DagState::Waiting { remaining: planned },
        ));
        Ok(Self { nodes, root: None })
    }

    #[cfg(test)]
    pub(super) fn from_base(interval: Range<usize>, retry: bool) -> Self {
        Self {
            nodes: vec![DagNode::base(interval, None, retry, false)],
            root: None,
        }
    }

    #[cfg(test)]
    pub(super) fn from_join(mut children: Vec<Output>, retry: bool) -> PipelineResult<Self> {
        if children.is_empty() {
            return Err(PlanError::Shape.into());
        }
        if children.len() == 1 {
            let mut node = DagNode::done(children.pop().ok_or(PlanError::Shape)?, None);
            node.retry = retry;
            return Ok(Self {
                nodes: vec![node],
                root: Some(0),
            });
        }
        let start = children
            .first()
            .ok_or(PlanError::Shape)?
            .proof
            .interval
            .start;
        let end = children.last().ok_or(PlanError::Shape)?.proof.interval.end;
        if children
            .windows(2)
            .any(|pair| pair[0].proof.interval.end != pair[1].proof.interval.start)
        {
            return Err(PlanError::Shape.into());
        }
        let root_id = children.len();
        let mut nodes: Vec<_> = children
            .into_iter()
            .map(|child| DagNode::done(child, Some(root_id)))
            .collect();
        nodes.push(DagNode::join(
            start..end,
            None,
            (0..root_id).collect(),
            retry,
            DagState::Ready,
        ));
        Ok(Self { nodes, root: None })
    }

    pub(super) fn interval(&self, id: NodeId) -> &Range<usize> {
        &self.nodes[id].interval
    }

    pub(super) fn is_root_candidate(&self, id: NodeId) -> bool {
        self.nodes[id].parent.is_none()
    }

    pub(super) fn is_complete(&self) -> bool {
        self.root.is_some()
    }

    fn depth(&self, mut id: NodeId) -> usize {
        let mut depth = 0;
        while let Some(parent) = self.nodes[id].parent {
            depth += 1;
            id = parent;
        }
        depth
    }

    /// Picks the highest-priority ready node: merges before leaves, deeper
    /// subtrees before shallower ones, and leftmost intervals first.
    pub(super) fn pick_next_ready(&self) -> Option<NodeId> {
        self.nodes
            .iter()
            .enumerate()
            .filter(|(_, node)| matches!(node.state, DagState::Ready))
            .max_by_key(|&(id, node)| {
                (
                    matches!(node.kind, DagKind::Join { .. }),
                    self.depth(id),
                    Reverse(node.interval.start),
                )
            })
            .map(|(id, _)| id)
    }

    pub(super) fn take_job(&mut self, id: NodeId) -> PipelineResult<DagJob> {
        if !matches!(self.nodes[id].state, DagState::Ready) {
            return Err(PlanError::Order.into());
        }
        self.nodes[id].state = DagState::InFlight;
        let interval = self.nodes[id].interval.clone();
        let retry = self.nodes[id].retry;
        let (children, can_split) = match &self.nodes[id].kind {
            DagKind::Base { .. } => (Vec::new(), interval.len() >= 2),
            DagKind::Join { children } => {
                let ids = children.clone();
                let mut outputs = Vec::with_capacity(ids.len());
                for child_id in ids {
                    let output = match &mut self.nodes[child_id].state {
                        DagState::Done(slot) => slot.take().ok_or(PlanError::Order)?,
                        _ => return Err(PlanError::Order.into()),
                    };
                    outputs.push(output);
                }
                (outputs, true)
            }
        };
        Ok(DagJob {
            interval,
            retry,
            children,
            can_split,
        })
    }

    pub(super) fn restore_job(&mut self, id: NodeId, children: Vec<Output>) {
        if let DagKind::Join { children: ids } = &self.nodes[id].kind {
            let ids = ids.clone();
            for (child_id, output) in ids.into_iter().zip(children) {
                self.nodes[child_id].state = DagState::Done(Some(output));
            }
        }
        self.nodes[id].state = DagState::Ready;
    }

    pub(super) fn complete(
        &mut self,
        id: NodeId,
        proof: NodeProof,
        children: Vec<Output>,
        advice: Option<ChildAdvice>,
    ) -> PipelineResult<()> {
        let interval = self.nodes[id].interval.clone();
        let shape = match &self.nodes[id].kind {
            DagKind::Base { .. } => Shape::Base(interval),
            DagKind::Join { .. } => {
                Shape::Join(children.into_iter().map(|child| child.shape).collect())
            }
        };
        self.nodes[id].state = DagState::Done(Some(Output {
            proof,
            shape,
            advice,
        }));
        match self.nodes[id].parent {
            None => self.root = Some(id),
            Some(parent) => match &mut self.nodes[parent].state {
                DagState::Waiting { remaining } if *remaining > 0 => {
                    *remaining -= 1;
                    if *remaining == 0 {
                        self.nodes[parent].state = DagState::Ready;
                    }
                }
                _ => return Err(PlanError::Order.into()),
            },
        }
        Ok(())
    }

    pub(super) fn fail_and_retry(
        &mut self,
        id: NodeId,
        mut children: Vec<Output>,
        error: Box<dyn Error>,
    ) -> PipelineResult<()> {
        let interval = self.nodes[id].interval.clone();
        match self.nodes[id].kind {
            DagKind::Base {
                collect_into_parent,
            } => {
                let mid = budget_midpoint(&interval, error.as_ref()).ok_or(error)?;
                let left_range = interval.start..mid;
                let right_range = mid..interval.end;
                if collect_into_parent {
                    if let Some(parent_id) = self.nodes[id].parent {
                        self.nodes[id].state = DagState::Retired;
                        let left_id = self.push_base(left_range, Some(parent_id), true, true);
                        let right_id = self.push_base(right_range, Some(parent_id), true, true);
                        if let DagKind::Join {
                            children: parent_children,
                        } = &mut self.nodes[parent_id].kind
                        {
                            let position = parent_children
                                .iter()
                                .position(|&child| child == id)
                                .ok_or(PlanError::Order)?;
                            let _ =
                                parent_children.splice(position..=position, [left_id, right_id]);
                        } else {
                            return Err(PlanError::Order.into());
                        }
                        self.nodes[parent_id].retry = true;
                        match &mut self.nodes[parent_id].state {
                            DagState::Waiting { remaining } => *remaining += 1,
                            _ => return Err(PlanError::Order.into()),
                        }
                        return Ok(());
                    }
                }
                // All split leaves can share one parent if even singletons fit its arity.
                let collect_children = interval.len() <= MAX_NODE_CHILDREN;
                let left_id = self.push_base(left_range, Some(id), true, collect_children);
                let right_id = self.push_base(right_range, Some(id), true, collect_children);
                self.nodes[id].kind = DagKind::Join {
                    children: vec![left_id, right_id],
                };
                self.nodes[id].retry = true;
                self.nodes[id].state = DagState::Waiting { remaining: 2 };
                Ok(())
            }
            DagKind::Join { .. } => {
                if !over_budget(error.as_ref()) {
                    return Err(error);
                }
                if children.len() > 2 {
                    let right = children.split_off(children.len() / 2);
                    let (left_id, left_wait) = self.install_group(children, id)?;
                    let (right_id, right_wait) = self.install_group(right, id)?;
                    self.nodes[id].kind = DagKind::Join {
                        children: vec![left_id, right_id],
                    };
                    self.nodes[id].retry = true;
                    self.nodes[id].state = DagState::Waiting {
                        remaining: left_wait + right_wait,
                    };
                    return Ok(());
                }
                let mut changed = false;
                let mut plan = Vec::with_capacity(children.len());
                for mut child in children {
                    if child.shape.refine()? {
                        changed = true;
                        drop(child.proof);
                        plan.push(Err(child.shape));
                    } else {
                        plan.push(Ok(child));
                    }
                }
                if !changed {
                    let mut outputs = plan.into_iter().filter_map(Result::ok);
                    let left = outputs.next().ok_or(PlanError::Shape)?;
                    let right = outputs.next().ok_or(PlanError::Shape)?;
                    return Err(format!(
                        "irreducible node overflow joining {:?} and {:?}: {error}",
                        left.proof.interval, right.proof.interval
                    )
                    .into());
                }
                let mut child_ids = Vec::with_capacity(plan.len());
                let mut remaining = 0;
                for entry in plan {
                    match entry {
                        Ok(output) => child_ids.push(self.push_done(output, Some(id))),
                        Err(shape) => {
                            child_ids.push(self.install_shape(shape, Some(id))?);
                            remaining += 1;
                        }
                    }
                }
                self.nodes[id].kind = DagKind::Join {
                    children: child_ids,
                };
                self.nodes[id].retry = true;
                self.nodes[id].state = DagState::Waiting { remaining };
                Ok(())
            }
        }
    }

    pub(super) fn root(mut self) -> PipelineResult<Output> {
        let root = self.root.ok_or(PlanError::Order)?;
        match &mut self.nodes[root].state {
            DagState::Done(output) => output.take().ok_or_else(|| PlanError::Order.into()),
            _ => Err(PlanError::Order.into()),
        }
    }

    fn push_node(&mut self, node: DagNode) -> NodeId {
        let id = self.nodes.len();
        self.nodes.push(node);
        id
    }

    fn push_base(
        &mut self,
        interval: Range<usize>,
        parent: Option<NodeId>,
        retry: bool,
        collect_into_parent: bool,
    ) -> NodeId {
        self.push_node(DagNode::base(interval, parent, retry, collect_into_parent))
    }

    fn push_done(&mut self, output: Output, parent: Option<NodeId>) -> NodeId {
        self.push_node(DagNode::done(output, parent))
    }

    fn install_group(
        &mut self,
        mut group: Vec<Output>,
        parent: NodeId,
    ) -> PipelineResult<(NodeId, usize)> {
        if group.len() == 1 {
            let output = group.pop().ok_or(PlanError::Shape)?;
            return Ok((self.push_done(output, Some(parent)), 0));
        }
        let start = group.first().ok_or(PlanError::Shape)?.proof.interval.start;
        let end = group.last().ok_or(PlanError::Shape)?.proof.interval.end;
        let join_id = self.push_node(DagNode::join(
            start..end,
            Some(parent),
            Vec::new(),
            true,
            DagState::Ready,
        ));
        let child_ids = group
            .into_iter()
            .map(|output| self.push_done(output, Some(join_id)))
            .collect();
        self.nodes[join_id].kind = DagKind::Join {
            children: child_ids,
        };
        Ok((join_id, 1))
    }

    fn install_shape(&mut self, shape: Shape, parent: Option<NodeId>) -> PipelineResult<NodeId> {
        match shape {
            Shape::Base(interval) => Ok(self.push_base(interval, parent, true, false)),
            Shape::Join(children) => {
                if children.len() < 2 {
                    return Err(PlanError::Shape.into());
                }
                let join_id = self.push_node(DagNode::join(
                    0..0,
                    parent,
                    Vec::new(),
                    true,
                    DagState::Waiting {
                        remaining: children.len(),
                    },
                ));
                let mut child_ids = Vec::with_capacity(children.len());
                for child in children {
                    child_ids.push(self.install_shape(child, Some(join_id))?);
                }
                let start = self.nodes[child_ids[0]].interval.start;
                let end = self.nodes[*child_ids.last().ok_or(PlanError::Shape)?]
                    .interval
                    .end;
                self.nodes[join_id].interval = start..end;
                self.nodes[join_id].kind = DagKind::Join {
                    children: child_ids,
                };
                Ok(join_id)
            }
        }
    }

    #[cfg(test)]
    pub(super) fn run_sync(
        mut self,
        mut attempt: impl FnMut(Range<usize>, &[Output], bool) -> PipelineResult<NodeProof>,
    ) -> PipelineResult<Output> {
        while !self.is_complete() {
            let id = self.pick_next_ready().ok_or(PlanError::Order)?;
            let job = self.take_job(id)?;
            match attempt(job.interval, &job.children, job.retry) {
                Ok(proof) => self.complete(id, proof, job.children, None)?,
                Err(error) => self.fail_and_retry(id, job.children, error)?,
            }
        }
        self.root()
    }
}

#[cfg(test)]
pub(super) use tests::ValidChildFrame;

#[cfg(test)]
mod tests {
    use std::collections::VecDeque;

    use super::{
        super::{Driver, Nodes, ProofEvent},
        *,
    };
    use crate::{
        aggregator::PackError,
        guest::GuestImage,
        node::{NodeImage, NodeProver, NodeResult},
        node_rows::{host_row_cap, node_exponent, ram_exponent, NodeRowsError},
        recursion_union::{encode_child, Child},
    };
    use binary_jolt_arith::TraceExponent;
    use binary_jolt_arith_test_support::{asm, harness, interp::Machine};
    use binary_jolt_isa::DecodeMode;
    use binary_jolt_prover::{
        backend::BinaryJoltBackend,
        plane::BinaryJoltWitness,
        prover::{prove_with_untrusted_advice, ProverPreprocessing},
    };
    use binary_jolt_verifier::{
        admission::{
            descriptor::{rows, RegistrationDescriptor},
            Admission, DescriptorPolicy,
        },
        advice::AdviceRegion,
        join::{
            group::{IntervalReceipt, NodeKind, Port},
            union::{encode_output, ChildKind, NodeChildren, NODE_OUTPUT_BYTES},
        },
        statement::{CheckedInputs, Statement},
        whir::WhirBits,
    };
    use common::{
        constants::RAM_START_ADDRESS,
        jolt_device::{JoltDevice, MemoryConfig, MemoryLayout},
    };
    use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

    #[derive(Default)]
    struct Budget {
        attempts: Vec<(Range<usize>, usize, bool)>,
        refuse: usize,
        max_base: Option<usize>,
        rows_per_chunk: Option<usize>,
        rows: bool,
        malformed: bool,
    }

    impl Budget {
        fn attempt(
            &mut self,
            interval: Range<usize>,
            children: &[Output],
            retry: bool,
        ) -> PipelineResult<NodeProof> {
            assert_ne!(children.len(), 1);
            self.attempts
                .push((interval.clone(), children.len(), retry));
            if self.malformed {
                return Err(PackError::Invalid(1).into());
            }
            if let Some(rows) = self.rows_per_chunk.filter(|_| children.is_empty()) {
                let _ = node_exponent(interval.len() * rows, host_row_cap())?;
            }
            let wide = children.is_empty() && self.max_base.is_some_and(|n| interval.len() > n);
            if wide || self.attempts.len() <= self.refuse {
                if self.rows {
                    return Err(NodeRowsError::AboveCap { rows: 11, cap: 10 }.into());
                }
                return Err(PackError::AboveCap { bytes: 1 << 23 }.into());
            }
            Ok(NodeProof {
                interval,
                frame: Vec::new(),
                context: Vec::new(),
                expanded_rows: 1,
            })
        }

        fn wide_root(&mut self, plan: WidePlan) -> PipelineResult<Output> {
            TreeDag::from_wide(plan)?
                .run_sync(|interval, children, retry| self.attempt(interval, children, retry))
        }

        fn base(&mut self, interval: Range<usize>, retry: bool) -> PipelineResult<Output> {
            TreeDag::from_base(interval, retry)
                .run_sync(|interval, children, retry| self.attempt(interval, children, retry))
        }

        fn join(&mut self, children: Vec<Output>, retry: bool) -> PipelineResult<Output> {
            TreeDag::from_join(children, retry)?
                .run_sync(|interval, children, retry| self.attempt(interval, children, retry))
        }
    }

    // keep: (a) a wide leaf can be the root, and split leaves share one ordered merge
    #[test]
    fn wide_root_routes_four_chunks() -> PipelineResult<()> {
        for flag in [None, Some("0"), Some("1"), Some("bad"), Some("13")] {
            assert!(WidePlan::new(4, flag).is_none());
        }
        assert!(WidePlan::new(5, Some("4")).is_none());
        let plan = |width| WidePlan::new(4, Some(width)).ok_or(PlanError::Shape);
        let mut direct = Budget::default();
        assert_eq!(direct.wide_root(plan("4")?)?.proof.interval, 0..4);
        assert_eq!(direct.attempts, [(0..4, 0, false)]);

        let mut pairs = Budget::default();
        assert_eq!(pairs.wide_root(plan("2")?)?.proof.interval, 0..4);
        assert_eq!(
            pairs.attempts,
            [(0..2, 0, false), (2..4, 0, false), (0..4, 2, false)]
        );

        for (limit, arity, attempts) in [(2, 2, 4), (1, 4, 8)] {
            let mut driver = Budget {
                max_base: Some(limit),
                rows: limit == 2,
                ..Budget::default()
            };
            assert_eq!(driver.wide_root(plan("4")?)?.proof.interval, 0..4);
            assert_eq!(driver.attempts.len(), attempts);
            assert_eq!(driver.attempts.last(), Some(&(0..4, arity, true)));
        }
        let mut mixed = Budget {
            refuse: 2,
            ..Budget::default()
        };
        assert_eq!(mixed.wide_root(plan("4")?)?.proof.interval, 0..4);
        assert_eq!(mixed.attempts.last(), Some(&(0..4, 3, true)));

        let mut invalid = Budget {
            malformed: true,
            ..Budget::default()
        };
        assert!(invalid.wide_root(plan("4")?).is_err());
        assert_eq!(invalid.attempts, [(0..4, 0, false)]);
        Ok(())
    }

    // keep: (b) overflow splits contiguous base intervals, while malformed advice is final
    #[test]
    fn base_budget() -> PipelineResult<()> {
        for rows in [false, true] {
            let mut driver = Budget {
                refuse: 1,
                rows,
                ..Budget::default()
            };
            assert_eq!(driver.base(3..8, false)?.proof.interval, 3..8);
            assert_eq!(
                driver.attempts,
                [
                    (3..8, 0, false),
                    (3..5, 0, true),
                    (5..8, 0, true),
                    (3..8, 2, true)
                ]
            );
        }
        let mut driver = Budget {
            malformed: true,
            ..Budget::default()
        };
        assert!(driver.base(0..4, false).is_err());
        assert_eq!(driver.attempts.len(), 1);
        let mut driver = Budget {
            rows_per_chunk: Some(host_row_cap() / 2 + 1),
            ..Budget::default()
        };
        assert_eq!(driver.base(0..4, false)?.proof.interval, 0..4);
        assert_eq!(driver.attempts.len(), 8);
        assert_eq!(driver.attempts.last(), Some(&(0..4, 4, true)));
        driver.rows_per_chunk = Some(host_row_cap() + 1);
        assert!(driver.base(0..1, false).is_err());
        Ok(())
    }

    // keep: (a) recursive retry respects child boundaries and carries singletons
    #[test]
    fn recursive_splits() -> PipelineResult<()> {
        for (intervals, middle) in [
            (vec![0..12, 12..24, 24..36, 36..44], 24),
            (vec![0..12, 12..24, 24..36], 12),
        ] {
            let children = intervals
                .into_iter()
                .map(|r| Budget::default().base(r, false))
                .collect::<PipelineResult<_>>()?;
            let mut driver = Budget {
                refuse: 1,
                rows: middle == 12,
                ..Budget::default()
            };
            let root = driver.join(children, false)?;
            assert_eq!(
                driver.attempts[1].0,
                if middle == 12 { 12..36 } else { 0..24 }
            );
            assert_eq!(
                driver.attempts.last(),
                Some(&(root.proof.interval, 2, true))
            );
        }
        Ok(())
    }

    // keep: (a) an overflowing pair is regrouped until neither child can shrink
    #[test]
    fn replan_pair() -> PipelineResult<()> {
        let children = vec![
            Budget::default().base(0..2, false)?,
            Budget::default().base(2..3, false)?,
        ];
        let mut driver = Budget {
            refuse: 1,
            ..Budget::default()
        };
        assert_eq!(driver.join(children, false)?.proof.interval, 0..3);
        assert_eq!(driver.attempts[1], (0..1, 0, true));
        let pair = vec![driver.base(0..1, true)?, driver.base(1..2, true)?];
        driver.refuse = usize::MAX;
        let error = driver
            .join(pair, false)
            .err()
            .ok_or("unexpected success")?
            .to_string();
        assert!(error.contains("0..1 and 1..2"));
        Ok(())
    }

    pub(in crate::tree) struct ValidChildFrame {
        preprocessing: ProverPreprocessing<WhirBits>,
        memory_layout: MemoryLayout,
        program: Vec<(u64, u32)>,
        log_ram: u8,
    }

    impl ValidChildFrame {
        const ADVICE: &[u8] = &[0; 8];

        pub(in crate::tree) fn new(
            row: &RegistrationDescriptor,
            admission: &Admission,
        ) -> PipelineResult<Self> {
            let memory_config = MemoryConfig {
                max_input_size: NODE_OUTPUT_BYTES as u64 + 16,
                max_output_size: NODE_OUTPUT_BYTES as u64,
                max_trusted_advice_size: 0,
                max_untrusted_advice_size: 256,
                stack_size: 0,
                heap_size: 8192,
                program_size: Some(0),
            };
            let pre_layout = MemoryLayout::try_new(&memory_config)?;
            let mut words = Vec::new();
            let mut push_addr = |reg: u8, address: u64| {
                let pc = RAM_START_ADDRESS + 4 * words.len() as u64;
                let offset = i32::try_from(address as i64 - pc as i64).unwrap_or(0);
                let pages = (offset + 0x800) >> 12;
                words.extend([
                    asm::auipc(reg, pages),
                    asm::addi(reg, reg, offset - (pages << 12)),
                ]);
            };
            // 8-cycle setup (even), 6 cycles/word copy loop, 2 cycles/iter pad loop.
            push_addr(19, pre_layout.input_start);
            push_addr(20, pre_layout.output_start);
            words.extend([
                asm::ld(23, 19, 0),
                asm::ld(22, 19, 8),
                asm::addi(19, 19, 16),
                asm::addi(0, 0, 0),
                asm::ld(7, 19, 0),
                asm::sd(20, 7, 0),
                asm::addi(19, 19, 8),
                asm::addi(20, 20, 8),
                asm::addi(23, 23, -1),
                asm::bne(23, 0, -20),
                asm::addi(22, 22, -1),
                asm::bne(22, 0, -4),
                asm::jolt_success(),
            ]);

            let configuration = row.fields().configuration;
            let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
            let (preprocessing, admitted) = ProverPreprocessing::<WhirBits>::new_advice_descriptor(
                &elf,
                memory_config,
                DecodeMode::Strict,
                (),
                false,
                configuration,
                admission,
            )?;
            let memory_layout = MemoryLayout::try_new(&admitted.memory_config())?;
            let key = preprocessing.key().ok_or("missing node key")?;
            let log_ram = ram_exponent(
                &memory_layout,
                key.metadata(),
                AdviceRegion::new(&memory_layout, Self::ADVICE.len() as u64)?,
                None,
            )?;
            let program = words
                .iter()
                .enumerate()
                .map(|(i, &word)| (RAM_START_ADDRESS + 4 * i as u64, word))
                .collect();
            Ok(Self {
                preprocessing,
                memory_layout,
                program,
                log_ram,
            })
        }

        pub(in crate::tree) fn frame(
            &self,
            interval: Range<usize>,
            left: Port,
        ) -> NodeResult<Vec<u8>> {
            let outputs = encode_output(&IntervalReceipt {
                context: vec![1; 5],
                start: u32::try_from(interval.start)?,
                end: u32::try_from(interval.end)?,
                kind: NodeKind::Upper,
                left,
                right: Port::Completion {
                    final_pc: RAM_START_ADDRESS + 4,
                },
            })?;
            let copy_words = outputs.len().div_ceil(8);
            let cycles = (8 + 6 * copy_words + 2).next_power_of_two().max(64);
            let pad_iters = (cycles - 8 - 6 * copy_words) / 2;
            let mut inputs = Vec::with_capacity(16 + outputs.len());
            inputs.extend_from_slice(&(copy_words as u64).to_le_bytes());
            inputs.extend_from_slice(&(pad_iters as u64).to_le_bytes());
            inputs.extend_from_slice(&outputs);
            let statement = Statement {
                device: JoltDevice {
                    memory_layout: self.memory_layout.clone(),
                    inputs,
                    outputs,
                    trusted_advice: Vec::new(),
                    untrusted_advice: Vec::new(),
                    panic: false,
                },
                continuation: None,
            };
            let halt_pc = self.program.last().ok_or("empty program")?.0;
            let log_t = TraceExponent::try_from(u64::from(cycles.trailing_zeros()))?;
            let checked = CheckedInputs::of_statement(
                self.preprocessing.verifier(),
                &statement,
                log_t,
                self.log_ram,
                halt_pc,
            )?;
            let initial_ram = self.preprocessing.initial_ram(&checked);
            let mut machine = Machine::new(
                &self.program,
                checked.entry_pc(),
                self.memory_layout.get_lowest_address(),
                self.log_ram,
                initial_ram.len() + copy_words + 64,
            )
            .map_err(|err| format!("{err:?}"))?;
            for &(word, value) in &initial_ram {
                machine
                    .set_ram_word(word, value)
                    .map_err(|err| format!("{err:?}"))?;
            }
            let bytecode = self.preprocessing.shared_bytecode().bytecode();
            let facts: Vec<_> = (0..cycles)
                .map(|_| {
                    let record = machine.step().map_err(|err| format!("{err:?}"))?;
                    let index = bytecode
                        .index_of_pc(record.pc)
                        .ok_or("pc missing from bytecode")?;
                    Ok(harness::facts(&record, index))
                })
                .collect::<NodeResult<_>>()?;
            let witness = BinaryJoltWitness::from_facts_with_port_records(
                checked.layout().clone(),
                self.preprocessing.shared_bytecode().clone(),
                &facts,
                initial_ram,
                &statement.device.memory_layout,
                &[],
                &[],
                None,
            )?;
            let wire = prove_with_untrusted_advice(
                &self.preprocessing,
                &statement,
                &witness,
                &BinaryJoltBackend::optimized(),
                Self::ADVICE,
            )?;
            let key = self
                .preprocessing
                .key()
                .ok_or("missing node key")?
                .to_bytes();
            let frame = encode_child(&key, &statement, &wire)
                .map_err(|code| format!("encode_child failed ({code})"))?;
            let _ = Child::parse(&frame).map_err(|code| format!("Child::parse failed ({code})"))?;
            Ok(frame)
        }
    }

    // keep: (b) post-prepare dispatch/verify budget refusals keep child frames intact for retry
    #[test]
    fn post_prepare_refusal_keeps_child_frames_for_retry() -> PipelineResult<()> {
        #[derive(Clone, Copy)]
        enum RefuseAt {
            Dispatch,
            Verify,
        }

        struct PostPrepareRefusal {
            refuse_at: RefuseAt,
            intervals: VecDeque<Range<usize>>,
        }

        impl NodeProver for PostPrepareRefusal {
            type Image = Vec<u8>;
            type Request = u64;
            type Proof = (Range<usize>, u64);

            fn load(
                &mut self,
                _image: GuestImage,
                _kind: NodeKind,
                _descriptor: RegistrationDescriptor,
                _key: Option<&[u8]>,
            ) -> PipelineResult<NodeImage<Self::Image>> {
                Err("unused in retry test".into())
            }

            fn prepare(
                _image: &Self::Image,
                _public: &[u8],
                advice: &[u8],
            ) -> NodeResult<Self::Request> {
                let header: [u8; 8] = advice
                    .get(..8)
                    .ok_or("truncated advice")?
                    .try_into()
                    .map_err(|_| "advice header")?;
                Ok(u64::from_le_bytes(header))
            }

            fn dispatch(
                &mut self,
                _image: &Self::Image,
                count: Self::Request,
            ) -> NodeResult<Self::Proof> {
                let interval = self.intervals.pop_front().ok_or("missing interval")?;
                if matches!(self.refuse_at, RefuseAt::Dispatch) && count == 3 {
                    return Err(NodeRowsError::AboveCap { rows: 11, cap: 10 }.into());
                }
                Ok((interval, count))
            }

            fn verify(
                image: &Self::Image,
                (interval, count): Self::Proof,
            ) -> NodeResult<NodeProof> {
                if count == 3 {
                    return Err(NodeRowsError::AboveShape {
                        log_T: 27,
                        largest: 26,
                    }
                    .into());
                }
                Ok(NodeProof {
                    interval,
                    frame: image.clone(),
                    context: Vec::new(),
                    expanded_rows: 1,
                })
            }
        }

        let node_row = rows::node()?;
        let admission = Admission::admit(DescriptorPolicy::release(), &node_row.encode())?;
        let frame = ValidChildFrame::new(&node_row, &admission)?
            .frame(
                0..1,
                Port::Genesis {
                    entry_pc: RAM_START_ADDRESS,
                },
            )
            .map_err(|error| -> Box<dyn Error> { error })?;
        let context = b"retry-context";

        for (refuse_at, expected_phase) in
            [(RefuseAt::Dispatch, "prove"), (RefuseAt::Verify, "verify")]
        {
            let mut log = Vec::new();
            let mut driver = Driver {
                prover: PostPrepareRefusal {
                    refuse_at,
                    intervals: VecDeque::from([0..3, 1..3, 0..3]),
                },
                observe: |event: ProofEvent<'_>| {
                    if let ProofEvent::NodeAttempt(attempt) = event {
                        log.push((
                            attempt.interval.clone(),
                            attempt.group,
                            attempt.retry,
                            attempt.failed_phase,
                        ));
                    }
                    Ok(())
                },
                chunks: Vec::new(),
            };
            let mut nodes = Nodes {
                driver: &mut driver,
                image: &frame,
                context,
                base_admission: &admission,
                node_admission: &admission,
                advice_worker: None,
                chunk_shapes: &[],
            };
            let children = [0..1, 1..2, 2..3]
                .into_iter()
                .map(|interval| Output {
                    proof: NodeProof {
                        interval: interval.clone(),
                        frame: frame.clone(),
                        context: context.to_vec(),
                        expanded_rows: 1,
                    },
                    shape: Shape::Base(interval),
                    advice: None,
                })
                .collect();
            let root = nodes.join(children, false)?;
            assert_eq!(root.proof.interval, 0..3);
            assert_eq!(root.proof.frame, frame);
            assert_eq!(
                log,
                [
                    (
                        0..3,
                        Some(NodeChildren::new(ChildKind::Recursive, 3)?),
                        false,
                        Some(expected_phase),
                    ),
                    (
                        1..3,
                        Some(NodeChildren::new(ChildKind::Recursive, 2)?),
                        true,
                        None,
                    ),
                    (
                        0..3,
                        Some(NodeChildren::new(ChildKind::Recursive, 2)?),
                        true,
                        None,
                    ),
                ]
            );
        }
        Ok(())
    }
}
