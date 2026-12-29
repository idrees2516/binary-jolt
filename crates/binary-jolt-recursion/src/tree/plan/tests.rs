#![expect(clippy::unwrap_used, reason = "a failed plan fails the test")]

use std::ops::Range;

use super::{super::retry::TreeDag, ChunkBudget, GroupBudget, Plan, PlanError, Tree};
use crate::{block_stream::CHUNK_CAP, node::NodeProof};

fn shape(tree: &Tree) -> String {
    match tree {
        Tree::Chunk(index) => index.to_string(),
        Tree::Merge(children) => {
            let children: Vec<_> = children.iter().map(shape).collect();
            format!("({})", children.join(" "))
        }
    }
}

fn balanced(chunks: usize, arity: usize) -> String {
    shape(&Tree::balanced(chunks, arity).unwrap())
}

fn planned_merges(tree: &Tree, out: &mut Vec<(Range<usize>, Vec<Range<usize>>)>) -> Range<usize> {
    match tree {
        Tree::Chunk(index) => *index..index + 1,
        Tree::Merge(children) => {
            let children: Vec<_> = children
                .iter()
                .map(|child| planned_merges(child, out))
                .collect();
            let interval = children[0].start..children[children.len() - 1].end;
            out.push((interval.clone(), children));
            interval
        }
    }
}

// keep: (a) a tree needs two to CHUNK_CAP chunks, arity two or more, and adjacent children
#[test]
fn tree_plan_refuses_one_chunk() {
    for chunks in [0, 1, CHUNK_CAP as usize + 1, usize::MAX] {
        assert_eq!(
            Tree::balanced(chunks, 2).err(),
            Some(PlanError::Chunks(chunks))
        );
    }
    for arity in [0, 1] {
        assert_eq!(
            Tree::balanced(4, arity).err(),
            Some(PlanError::Arity(arity))
        );
    }
    assert_eq!(balanced(4, usize::MAX), "(0 1 2 3)");
    for tree in [
        Tree::Merge(vec![Tree::Chunk(1), Tree::Chunk(0)]),
        Tree::Merge(vec![Tree::Chunk(0), Tree::Chunk(2)]),
        Tree::Merge(vec![Tree::Merge(vec![Tree::Chunk(0), Tree::Chunk(1)])]),
        Tree::Chunk(0),
    ] {
        assert_eq!(Plan::new(&tree, 2).err(), Some(PlanError::Shape));
    }
}

// keep: (a) the default tree over two chunks is the single U over both leaves
#[test]
fn tree_plan_two_chunks_is_one_merge() {
    assert_eq!(balanced(2, 2), "(0 1)");
}

// keep: (a) an odd last node moves up unchanged
#[test]
fn tree_plan_three_chunks() {
    assert_eq!(balanced(3, 2), "((0 1) 2)");
}

// keep: (a) the reference block's nine chunks
#[test]
fn tree_plan_nine_chunks() {
    assert_eq!(balanced(9, 2), "((((0 1) (2 3)) ((4 5) (6 7))) 8)");
}

// keep: (a) the arity sets the children per merge
#[test]
fn tree_plan_arity_three_differs_from_arity_two() {
    assert_eq!(balanced(3, 3), "(0 1 2)");
    assert_eq!(balanced(9, 3), "((0 1 2) (3 4 5) (6 7 8))");
    assert_ne!(balanced(3, 3), balanced(3, 2));
    assert_ne!(balanced(9, 3), balanced(9, 2));
}

// keep: (d) arity 2 gives the tree the deleted shell driver's planner built, so roots do not change
#[test]
fn tree_plan_matches_prove_tree_default_shape() {
    for (chunks, arity, expected) in [
        (2, 2, "(0 1)"),
        (3, 2, "((0 1) 2)"),
        (4, 2, "((0 1) (2 3))"),
        (5, 2, "(((0 1) (2 3)) 4)"),
        (9, 2, "((((0 1) (2 3)) ((4 5) (6 7))) 8)"),
        (3, 3, "(0 1 2)"),
        (9, 3, "((0 1 2) (3 4 5) (6 7 8))"),
    ] {
        assert_eq!(balanced(chunks, arity), expected);
    }
    // The shell planner: nodes = [tuple(nodes[i:i+2]) if i + 1 < len(nodes) else nodes[i] ...]
    for chunks in 2..=16 {
        let mut level: Vec<String> = (0..chunks).map(|index| index.to_string()).collect();
        while level.len() > 1 {
            level = level
                .chunks(2)
                .map(|pair| match pair {
                    [left, right] => format!("({left} {right})"),
                    [node] => node.clone(),
                    _ => unreachable!(),
                })
                .collect();
        }
        assert_eq!(balanced(chunks, 2), level[0], "{chunks} chunks");
    }
}

// keep: (e) a merge is proved only after its children, and only from their outputs in order
#[test]
fn node_waits_for_exactly_its_children() {
    for (chunks, arity) in [(5, 2), (9, 2), (9, 3), (16, 4)] {
        let tree = Tree::balanced(chunks, arity).unwrap();
        let mut planned = Vec::new();
        let _ = planned_merges(&tree, &mut planned);
        let mut completed = Vec::new();
        let root = TreeDag::from_plan(Plan::new(&tree, chunks).unwrap())
            .run_sync(|interval, children, retry| {
                assert!(!retry);
                assert!(!completed.contains(&interval));
                if children.is_empty() {
                    assert_eq!(interval.len(), 1);
                } else {
                    let actual: Vec<_> = children
                        .iter()
                        .map(|child| child.proof.interval.clone())
                        .collect();
                    let (_, expected) = planned.iter().find(|(node, _)| node == &interval).unwrap();
                    assert_eq!(&actual, expected);
                    for child in &actual {
                        assert!(completed.contains(child));
                    }
                }
                completed.push(interval.clone());
                Ok(NodeProof {
                    interval,
                    frame: Vec::new(),
                    context: Vec::new(),
                    expanded_rows: 1,
                })
            })
            .unwrap();
        assert_eq!(root.proof.interval, 0..chunks);
        assert_eq!(completed.len(), chunks + planned.len());
    }
}

// keep: (a) adaptive budget grouping avoids row and advice overflows while keeping small runs together
#[test]
fn adaptive_grouping_respects_row_and_advice_caps() {
    let planned = |chunks: &[ChunkBudget], budget: GroupBudget| {
        let nodes = Plan::grouped(chunks, budget).unwrap().into_nodes();
        assert_eq!(nodes.last().unwrap().interval, 0..chunks.len());
        nodes
            .iter()
            .map(|node| {
                let children: Vec<_> = node
                    .children
                    .iter()
                    .map(|&child| nodes[child].interval.clone())
                    .collect();
                (node.interval.clone(), children)
            })
            .collect::<Vec<_>>()
    };

    let budget = GroupBudget {
        advice_cap: 1 << 22,
        row_cap: 1 << 26,
        fixed_advice: 2_048,
        per_child_advice: 1_056,
        fixed_rows: 300_000,
    };
    let heavy = [
        ChunkBudget {
            advice_bytes: 690_000,
            estimated_rows: 29_800_000,
        },
        ChunkBudget {
            advice_bytes: 867_000,
            estimated_rows: 27_400_000,
        },
        ChunkBudget {
            advice_bytes: 860_000,
            estimated_rows: 31_000_000,
        },
        ChunkBudget {
            advice_bytes: 778_000,
            estimated_rows: 17_600_000,
        },
    ];
    assert_eq!(
        planned(&heavy, budget),
        [
            (0..2, Vec::new()),
            (2..4, Vec::new()),
            (0..4, vec![0..2, 2..4]),
        ]
    );
    for rows in [&[23; 4][..], &[19, 26, 29, 27, 20], &[23; 8]] {
        let n = rows.len();
        let chunks: Vec<_> = rows
            .iter()
            .map(|&millions| ChunkBudget {
                advice_bytes: 880_000,
                estimated_rows: millions * 1_000_000,
            })
            .collect();
        let intervals: Vec<_> = (0..n).step_by(2).map(|i| i..n.min(i + 2)).collect();
        let mut expected: Vec<_> = intervals
            .iter()
            .cloned()
            .map(|interval| (interval, Vec::new()))
            .collect();
        expected.push((0..n, intervals));
        assert_eq!(planned(&chunks, budget), expected);
    }
    let light = [ChunkBudget {
        advice_bytes: 600_000,
        estimated_rows: 15_000_000,
    }; 4];
    assert_eq!(planned(&light, budget), [(0..4, Vec::new())]);
    let wide_advice = [ChunkBudget {
        advice_bytes: 2_200_000,
        estimated_rows: 5_000_000,
    }; 2];
    assert_eq!(
        planned(&wide_advice, budget),
        [
            (0..1, Vec::new()),
            (1..2, Vec::new()),
            (0..2, vec![0..1, 1..2]),
        ]
    );
}
