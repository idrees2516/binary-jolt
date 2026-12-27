use std::error::Error as StdError;

use binary_jolt_verifier::bitz::plan::TreeShape;
use jolt_field::F128;

use crate::device::{DeviceTable, ProofContext, Shape, TableId};

use super::workspace::{equality_offset, root_equality_split, Geometry, LeafStripes};
use super::BitzTreeError;

mod placed;

#[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
pub(crate) use placed::{writer_basis, BatchPlan, ForestLease};
pub(crate) use placed::{PlacedBanks, PlacedForestLayout};

type FieldTable = DeviceTable<F128>;
type Error = Box<dyn StdError + Send + Sync>;

fn address(table: &FieldTable) -> u64 {
    table.device().addr() as u64
}

fn geometry(shape: TreeShape) -> Result<Vec<Geometry>, BitzTreeError> {
    let r = u32::from(shape.row_log());
    let c = u32::from(shape.column_log());
    let mut level = r;
    shape
        .layers_top_down()
        .map(|layer| {
            level -= layer.arity_log();
            Geometry::new(r, c, level, layer)
        })
        .collect()
}
