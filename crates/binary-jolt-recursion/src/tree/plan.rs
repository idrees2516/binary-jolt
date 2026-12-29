//! The merge tree over a block's chunks. Nothing here depends on the node programs.

use std::{
    error::Error,
    fmt::{Display, Formatter, Result as FmtResult},
    ops::Range,
};

use binary_jolt_verifier::join::union::{MAX_CHUNK_CHILDREN, MAX_NODE_CHILDREN};

use crate::block_stream::CHUNK_CAP;

/// A merge tree over chunk indices.
pub enum Tree {
    Chunk(usize),
    Merge(Vec<Tree>),
}

impl Tree {
    pub fn merge(left: Self, right: Self) -> Self {
        Self::Merge(vec![left, right])
    }

    /// Groups the nodes of each level into runs of `arity` adjacent nodes, level by level. A
    /// trailing run of one node moves up unchanged; a shorter trailing run becomes a smaller merge.
    #[cfg(test)]
    pub(crate) fn balanced(chunks: usize, arity: usize) -> Result<Self, PlanError> {
        check_chunks(chunks)?;
        if arity < 2 {
            return Err(PlanError::Arity(arity));
        }
        Self::balanced_leaves(chunks, arity)
    }

    fn balanced_leaves(leaves: usize, arity: usize) -> Result<Self, PlanError> {
        let mut level: Vec<_> = (0..leaves).map(Self::Chunk).collect();
        while level.len() > 1 {
            let next_len = level.len().div_ceil(arity);
            let mut nodes = level.into_iter().peekable();
            level = Vec::with_capacity(next_len);
            while nodes.peek().is_some() {
                let run: Vec<_> = nodes.by_ref().take(arity).collect();
                level.push(match <[Self; 1]>::try_from(run) {
                    Ok([node]) => node,
                    Err(run) => Self::Merge(run),
                });
            }
        }
        level.pop().ok_or(PlanError::Shape)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum PlanError {
    Chunks(usize),
    #[cfg(test)]
    Arity(usize),
    /// A merge with fewer than two children, children over non-adjacent intervals, or a root
    /// that does not cover every chunk in order.
    Shape,
    /// A node taken, completed, or asked for out of dependency order.
    Order,
}

impl Display for PlanError {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        match self {
            Self::Chunks(count) => {
                write!(f, "recursion requires 2..={CHUNK_CAP} chunks, got {count}")
            }
            #[cfg(test)]
            Self::Arity(arity) => write!(f, "merge arity must be at least 2, got {arity}"),
            Self::Shape => write!(f, "tree must merge adjacent intervals covering every chunk"),
            Self::Order => write!(f, "tree nodes were queued or finished out of order"),
        }
    }
}

impl Error for PlanError {}

pub(crate) fn check_chunks(chunks: usize) -> Result<(), PlanError> {
    if (2..=CHUNK_CAP as usize).contains(&chunks) {
        Ok(())
    } else {
        Err(PlanError::Chunks(chunks))
    }
}

pub(super) struct PlanNode {
    pub(super) interval: Range<usize>,
    pub(super) children: Vec<usize>,
    pub(super) parent: Option<usize>,
}

/// Per-chunk advice and row estimates used to size initial leaf groups without overflows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ChunkBudget {
    pub(crate) advice_bytes: usize,
    pub(crate) estimated_rows: usize,
}

/// Advice and row limits for a single base leaf node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct GroupBudget {
    pub(crate) advice_cap: usize,
    pub(crate) row_cap: usize,
    pub(crate) fixed_advice: usize,
    pub(crate) per_child_advice: usize,
    pub(crate) fixed_rows: usize,
}

/// Try the requested leaf width before estimating rows. Even if every leaf splits
/// into singletons, all their proofs must fit the recursive child count limit.
pub(super) struct WidePlan {
    chunks: usize,
    width: usize,
}

impl WidePlan {
    pub(super) fn new(chunks: usize, flag: Option<&str>) -> Option<Self> {
        if !(2..=MAX_NODE_CHILDREN).contains(&chunks) {
            return None;
        }
        let width = flag?.parse::<usize>().ok()?;
        (2..=MAX_CHUNK_CHILDREN)
            .contains(&width)
            .then_some(Self { chunks, width })
    }

    pub(super) fn intervals(self) -> impl ExactSizeIterator<Item = Range<usize>> {
        (0..self.chunks)
            .step_by(self.width)
            .map(move |start| start..self.chunks.min(start + self.width))
    }
}

/// A checked tree flattened into leaf intervals followed by merges in postorder.
pub(crate) struct Plan {
    leaves: usize,
    nodes: Vec<PlanNode>,
}

impl Plan {
    #[cfg(test)]
    pub(crate) fn new(tree: &Tree, chunks: usize) -> Result<Self, PlanError> {
        check_chunks(chunks)?;
        Self::with_leaves(tree, chunks, (0..chunks).map(|index| index..index + 1))
    }

    pub(crate) fn grouped(chunks: &[ChunkBudget], budget: GroupBudget) -> Result<Self, PlanError> {
        let count = chunks.len();
        check_chunks(count)?;
        let mut intervals = Vec::new();
        let mut start = 0;
        while start < count {
            let mut end = start + 1;
            let mut advice = budget
                .fixed_advice
                .saturating_add(budget.per_child_advice)
                .saturating_add(chunks[start].advice_bytes);
            let mut rows = budget
                .fixed_rows
                .saturating_add(chunks[start].estimated_rows);
            while end < count && end - start < MAX_CHUNK_CHILDREN {
                let next_advice = advice
                    .saturating_add(budget.per_child_advice)
                    .saturating_add(chunks[end].advice_bytes);
                let next_rows = rows.saturating_add(chunks[end].estimated_rows);
                if next_advice > budget.advice_cap || next_rows > budget.row_cap {
                    break;
                }
                advice = next_advice;
                rows = next_rows;
                end += 1;
            }
            intervals.push(start..end);
            start = end;
        }
        let tree = Tree::balanced_leaves(intervals.len(), MAX_NODE_CHILDREN)?;
        Self::with_leaves(&tree, count, intervals.into_iter())
    }

    pub(crate) fn leaf_count(&self) -> usize {
        self.leaves
    }

    pub(super) fn into_nodes(self) -> Vec<PlanNode> {
        self.nodes
    }

    fn with_leaves(
        tree: &Tree,
        chunks: usize,
        intervals: impl Iterator<Item = Range<usize>>,
    ) -> Result<Self, PlanError> {
        let nodes: Vec<_> = intervals
            .map(|interval| PlanNode {
                interval,
                children: Vec::new(),
                parent: None,
            })
            .collect();
        let mut plan = Self {
            leaves: nodes.len(),
            nodes,
        };
        let root = plan.add(tree)?;
        if plan.nodes.get(root).map(|node| &node.interval) != Some(&(0..chunks)) {
            return Err(PlanError::Shape);
        }
        Ok(plan)
    }

    fn add(&mut self, tree: &Tree) -> Result<usize, PlanError> {
        let children = match tree {
            Tree::Chunk(index) if *index < self.leaves => return Ok(*index),
            Tree::Chunk(_) => return Err(PlanError::Shape),
            Tree::Merge(children) if children.len() >= 2 => children
                .iter()
                .map(|child| self.add(child))
                .collect::<Result<Vec<_>, _>>()?,
            Tree::Merge(_) => return Err(PlanError::Shape),
        };
        if children
            .windows(2)
            .any(|pair| self.nodes[pair[0]].interval.end != self.nodes[pair[1]].interval.start)
        {
            return Err(PlanError::Shape);
        }
        let start = self.nodes[children[0]].interval.start;
        let end = self.nodes[children[children.len() - 1]].interval.end;
        let node = self.nodes.len();
        for &child in &children {
            self.nodes[child].parent = Some(node);
        }
        self.nodes.push(PlanNode {
            interval: start..end,
            children,
            parent: None,
        });
        Ok(node)
    }
}

#[cfg(test)]
mod tests;
