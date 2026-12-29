//! Device-only symbolic lowering (`PortWitness::family_symbolic`) without
//! tensor expansion or dense `Tile`/`Read` materialization.

use super::{port, port_error, PortWitness, SymbolicFamilyTables, TableKey};
use crate::stages::hosted::device::{
    PortTableSpec, SymbolicPortFactor, SymbolicPortFamily, SymbolicPortMember, SymbolicPortTable,
    SymbolicPtrChunk,
};
use crate::stages::link::ports::pointer::{PointerCache, PointerTable};
use crate::stages::link::RecordPrepareError;
use binary_jolt_kernels::link::{RecordKernelError, RecordProductNode};
use binary_jolt_verifier::stages::reduce::ports::{
    Functional, Pointer, PortColumn, PortError, PortMember, PortReads, Selector,
};
use jolt_field::{One, Zero, F128};
use std::array::from_fn;
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

const MAX_CHUNK_RADIX: usize = 256;
const MAX_MASK_COLUMNS: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
struct Mask([u64; 4]);

impl Mask {
    fn has(self, col: usize) -> bool {
        (self.0[col >> 6] >> (col & 63)) & 1 != 0
    }

    fn set(&mut self, col: usize) {
        self.0[col >> 6] |= 1u64 << (col & 63);
    }

    fn len(self) -> u32 {
        self.0.into_iter().map(u64::count_ones).sum()
    }

    fn and(self, rhs: Self) -> Self {
        Self(from_fn(|i| self.0[i] & rhs.0[i]))
    }

    fn contains(self, part: Self) -> bool {
        self.0.iter().zip(part.0).all(|(&a, b)| (a & b) == b)
    }

    fn diff(self, part: Self) -> Self {
        Self(from_fn(|i| self.0[i] & !part.0[i]))
    }

    fn for_each(self, mut f: impl FnMut(usize)) {
        for (i, mut word) in self.0.into_iter().enumerate() {
            while word != 0 {
                f((i << 6) + word.trailing_zeros() as usize);
                word &= word - 1;
            }
        }
    }

    fn first(self) -> usize {
        for (i, word) in self.0.into_iter().enumerate() {
            if word != 0 {
                return (i << 6) + word.trailing_zeros() as usize;
            }
        }
        0
    }

    fn pair(self) -> (usize, usize) {
        let (mut out, mut n) = ([0; 2], 0);
        self.for_each(|c| {
            out[n] = c;
            n += 1;
        });
        (out[0], out[1])
    }

    fn cols(self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.len() as usize);
        self.for_each(|c| out.push(c));
        out
    }
}

/// Shared unexpanded `RecordProductNode` DAG builder over logical family tables.
struct MaskDag {
    nodes: Vec<RecordProductNode>,
    products: HashMap<Mask, usize>,
    common: Vec<(u32, Mask)>,
}

impl MaskDag {
    fn new(columns: usize, mut unique: Vec<Mask>) -> Self {
        unique.sort_unstable_by_key(|m| m.0);
        unique.dedup();
        let mut common = Vec::new();
        for (i, &a) in unique.iter().enumerate() {
            let mut last = Mask::default();
            for &b in &unique[i + 1..] {
                let part = a.and(b);
                let len = part.len();
                if len > 1 && part != last {
                    last = part;
                    common.push((len, part));
                }
            }
        }
        common.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1 .0.cmp(&b.1 .0)));
        common.dedup();
        let products = HashMap::with_capacity(unique.len() + common.len());
        Self {
            nodes: (0..columns).map(RecordProductNode::Column).collect(),
            products,
            common,
        }
    }

    fn insert(&mut self, mask: Mask) -> usize {
        let len = mask.len();
        if len == 1 {
            return mask.first();
        }
        if let Some(&node) = self.products.get(&mask) {
            return node;
        }
        let node = if len == 2 {
            let (a, b) = mask.pair();
            RecordProductNode::Product2(a, b)
        } else {
            let start = self.common.partition_point(|&(l, _)| l >= len);
            if let Some(&(_, part)) = self.common[start..]
                .iter()
                .find(|&&(_, part)| mask.contains(part))
            {
                let (a, b) = (self.insert(part), self.insert(mask.diff(part)));
                RecordProductNode::Product2(a, b)
            } else {
                RecordProductNode::Product(mask.cols())
            }
        };
        let index = self.nodes.len();
        self.nodes.push(node);
        let _ = self.products.insert(mask, index);
        index
    }
}

fn build_dag(
    columns: usize,
    members: &[&PortMember],
    offsets: &[usize],
    member_columns: Vec<Vec<usize>>,
    const_one: Option<usize>,
) -> Result<(Vec<RecordProductNode>, Vec<SymbolicPortMember>), RecordPrepareError> {
    let mut masked = None;
    if columns <= MAX_MASK_COLUMNS {
        let mut member_masks = Vec::with_capacity(members.len());
        let mut unique = Vec::new();
        let mut square_free = true;
        'mask: for (member, cols) in members.iter().zip(&member_columns) {
            let mut terms = Vec::with_capacity(member.check().terms().len());
            for term in member.check().terms() {
                let mut mask = Mask::default();
                if term.factors.is_empty() {
                    mask.set(const_one.ok_or_else(|| port_error("missing constant one table"))?);
                } else {
                    for &col in &term.factors {
                        let &table = cols
                            .get(col)
                            .ok_or_else(|| port_error("term factor out of bounds"))?;
                        if mask.has(table) {
                            square_free = false;
                            break 'mask;
                        }
                        mask.set(table);
                    }
                }
                if term.factors.len() > 1 {
                    unique.push(mask);
                }
                terms.push((term.coefficient, mask));
            }
            member_masks.push(terms);
        }
        if square_free {
            let mut dag = MaskDag::new(columns, unique);
            let terms: Vec<Vec<(F128, usize)>> = member_masks
                .into_iter()
                .map(|m| {
                    m.into_iter()
                        .map(|(c, mask)| (c, dag.insert(mask)))
                        .collect()
                })
                .collect();
            masked = Some((dag.nodes, terms));
        }
    }
    let (nodes, all_terms) = if let Some(pair) = masked {
        pair
    } else {
        let mut nodes: Vec<_> = (0..columns).map(RecordProductNode::Column).collect();
        let mut products: HashMap<Vec<usize>, usize> = (0..columns).map(|i| (vec![i], i)).collect();
        let mut all_terms = Vec::with_capacity(members.len());
        for (member, cols) in members.iter().zip(&member_columns) {
            let mut terms = Vec::with_capacity(member.check().terms().len());
            for term in member.check().terms() {
                let mut factors: Vec<usize> = term
                    .factors
                    .iter()
                    .map(|&c| {
                        cols.get(c)
                            .copied()
                            .ok_or_else(|| port_error("term factor out of bounds"))
                    })
                    .collect::<Result<_, _>>()?;
                if factors.is_empty() {
                    factors
                        .push(const_one.ok_or_else(|| port_error("missing constant one table"))?);
                } else {
                    factors.sort_unstable();
                }
                let node = *products.entry(factors.clone()).or_insert_with(|| {
                    let idx = nodes.len();
                    nodes.push(match factors.as_slice() {
                        &[a, b] => RecordProductNode::Product2(a, b),
                        _ => RecordProductNode::Product(factors),
                    });
                    idx
                });
                terms.push((term.coefficient, node));
            }
            all_terms.push(terms);
        }
        (nodes, all_terms)
    };
    let built = members
        .iter()
        .zip(offsets)
        .zip(member_columns)
        .zip(all_terms)
        .map(|(((&member, &offset), cols), terms)| SymbolicPortMember {
            relation: member.check().relation(),
            degrees: member.check().degrees(),
            offset,
            columns: cols,
            terms,
        })
        .collect();
    Ok((nodes, built))
}

impl PortWitness<'_> {
    pub(in super::super) fn family_symbolic_inner(
        &self,
        members: &[&PortMember],
        live: usize,
        lane0: Option<&PortReads>,
    ) -> Result<SymbolicFamilyTables, RecordPrepareError> {
        let lanes = self.family.lane_bits();
        let records = self.family.records;
        let variables =
            lanes
                .checked_add(records)
                .filter(|&v| v < 64)
                .ok_or(RecordKernelError::Rounds {
                    rounds: lanes.saturating_add(records),
                })?;
        let calls = 1usize << records;
        if live > calls {
            return Err(port(PortError::Geometry(
                "more records than the record cube",
            )));
        }
        if self.points.r_bit.len() != 6 {
            return Err(port_error("r_bit must have 6 coordinates"));
        }
        let compiled = lane0.is_none().then(|| self.compile_lane0()).transpose()?;
        let lane0 = lane0
            .or(compiled.as_ref())
            .ok_or_else(|| port_error("missing lane-0 reads"))?;
        let (keys, sent) = {
            let _span = tracing::debug_span!("mext.ports.symbolic.collect_keys").entered();
            self.collect_keys(members, lane0)?
        };
        let mut all_keys: Vec<&TableKey> = keys.iter().flatten().chain(&sent).collect();
        all_keys.sort_unstable();
        all_keys.dedup();

        let mut cache = PointerCache::default();
        let mut symbolic_tables = Vec::with_capacity(all_keys.len() + 1);
        let mut table_specs = Vec::with_capacity(all_keys.len());
        {
            let _span = tracing::debug_span!("mext.ports.symbolic.lower_tables").entered();
            for &key in &all_keys {
                let table =
                    self.lower_symbolic_table(key, lane0, &mut cache, lanes, records, calls)?;
                table_specs.push(PortTableSpec {
                    column: key.column,
                    lane_start: table.lane_start,
                    lane_end: table.lane_end,
                });
                symbolic_tables.push(table);
            }
        }

        let mut offsets = Vec::with_capacity(members.len());
        let mut member_columns = Vec::with_capacity(members.len());
        for (member, member_keys) in members.iter().zip(&keys) {
            offsets.push(
                lanes
                    .checked_sub(member.check().geometry().slots())
                    .ok_or_else(|| port_error("a member wider than its family's lanes"))?,
            );
            let columns: Vec<usize> = member_keys
                .iter()
                .map(|key| {
                    all_keys
                        .binary_search(&key)
                        .map_err(|_| port_error("missing port table key"))
                })
                .collect::<Result<_, _>>()?;
            member_columns.push(columns);
        }
        if variables > 0 && !members.is_empty() && offsets.iter().all(|&offset| offset > 0) {
            return Err(RecordKernelError::Schedule.into());
        }

        let needs_const_one = members
            .iter()
            .any(|m| m.check().terms().iter().any(|t| t.factors.is_empty()));
        let const_one = needs_const_one.then(|| {
            symbolic_tables
                .iter()
                .position(|t| matches!(t.factor, SymbolicPortFactor::ConstOne))
                .unwrap_or_else(|| {
                    let idx = symbolic_tables.len();
                    symbolic_tables.push(SymbolicPortTable {
                        column: None,
                        slots: 0,
                        lane_start: 0,
                        lane_end: 0,
                        records: false,
                        factor: SymbolicPortFactor::ConstOne,
                    });
                    idx
                })
        });

        let (nodes, built_members) = {
            let _span = tracing::debug_span!("mext.ports.symbolic.dag_build").entered();
            build_dag(
                symbolic_tables.len(),
                members,
                &offsets,
                member_columns,
                const_one,
            )?
        };

        let mut opened: BTreeMap<Functional, (usize, usize)> = BTreeMap::new();
        for (table, &key) in all_keys.iter().enumerate() {
            if let PortColumn::Read(functional) = key.column {
                let entry = opened.entry(functional).or_insert((key.width(), table));
                if key.width() > entry.0 {
                    *entry = (key.width(), table);
                }
            }
        }
        let opened: BTreeMap<Functional, usize> =
            opened.into_iter().map(|(f, (_, t))| (f, t)).collect();

        let family = Arc::new(SymbolicPortFamily::new(
            lanes,
            records,
            live,
            symbolic_tables,
            nodes,
            opened.clone(),
            built_members,
        ));
        Ok(SymbolicFamilyTables {
            family,
            opened,
            tables: table_specs,
        })
    }

    fn lower_symbolic_table(
        &self,
        key: &TableKey,
        reads: &PortReads,
        cache: &mut PointerCache,
        lanes: usize,
        records: usize,
        calls: usize,
    ) -> Result<SymbolicPortTable, RecordPrepareError> {
        let has_records = records > 0;
        let check_lanes =
            |(start, end): (usize, usize)| -> Result<(usize, usize), RecordPrepareError> {
                if start > end || end > lanes {
                    return Err(port_error("port table lane window exceeds family lanes"));
                }
                Ok((start, end))
            };
        let mk = |lane_start, lane_end, records, factor| SymbolicPortTable {
            column: Some(key.column),
            slots: 0,
            lane_start,
            lane_end,
            records,
            factor,
        };
        match key.column {
            PortColumn::Equality => {
                if key.slots != 0 || key.point.len() != records {
                    return Err(port_error("an equality outside the member point"));
                }
                if !has_records {
                    return Ok(mk(0, 0, false, SymbolicPortFactor::ConstOne));
                }
                let record_point = key.point.iter().map(|&v| F128::from_raw(v)).collect();
                Ok(mk(
                    0,
                    0,
                    true,
                    SymbolicPortFactor::SplitEq {
                        record_point,
                        lane_weights: None,
                    },
                ))
            }
            PortColumn::Mask { words } => {
                let (lane_start, lane_end) = check_lanes(key.lanes)?;
                let values: Vec<F128> = (0..1usize << (lane_end - lane_start))
                    .map(|idx| {
                        if (idx << lane_start) < words {
                            F128::one()
                        } else {
                            F128::zero()
                        }
                    })
                    .collect();
                if values.iter().all(|&v| v == F128::one()) {
                    Ok(mk(0, 0, false, SymbolicPortFactor::ConstOne))
                } else {
                    Ok(mk(
                        lane_start,
                        lane_end,
                        false,
                        SymbolicPortFactor::ConstLane { values },
                    ))
                }
            }
            PortColumn::Tile { class } | PortColumn::JointTile { class } => {
                let tile_live = match &self.family.selector {
                    Selector::Tiles(tiles) => {
                        let count = usize::try_from(tiles.live())
                            .map_err(|_| port_error("tile live count overflows usize"))?;
                        if count > calls {
                            return Err(port(PortError::Geometry(
                                "more records than the record cube",
                            )));
                        }
                        if tiles.class() == class {
                            count
                        } else {
                            0
                        }
                    }
                    Selector::Flags => 0,
                };
                let factor = if matches!(key.column, PortColumn::JointTile { .. }) {
                    if key.point.len() != records {
                        return Err(port_error("a joint tile outside the record cube"));
                    }
                    SymbolicPortFactor::JointTile {
                        record_point: key.point.iter().copied().map(F128::from_raw).collect(),
                        live: tile_live,
                    }
                } else {
                    SymbolicPortFactor::Tile {
                        class,
                        live: tile_live,
                    }
                };
                Ok(mk(0, 0, has_records, factor))
            }
            PortColumn::Codes => Err(port_error("straddle codes on the device")),
            PortColumn::TraceWeight => {
                let kind = self
                    .family
                    .lowering
                    .straddle_family()
                    .ok_or_else(|| port_error("a trace weight outside a scalar family"))?;
                let weight = self
                    .points
                    .straddle
                    .as_ref()
                    .and_then(|points| points.trace_weight(kind))
                    .cloned()
                    .unwrap_or_default();
                Ok(mk(
                    0,
                    0,
                    has_records,
                    SymbolicPortFactor::TraceWeight {
                        weight,
                        r_bit: self.points.r_bit.clone(),
                        records,
                    },
                ))
            }
            PortColumn::Pushed { port, view } => {
                let (lane_start, lane_end) = check_lanes(key.lanes)?;
                if key.slots > lanes {
                    return Err(port_error("pushed column slot width exceeds family lanes"));
                }
                Ok(SymbolicPortTable {
                    column: Some(key.column),
                    slots: key.slots,
                    lane_start,
                    lane_end,
                    records: has_records,
                    factor: SymbolicPortFactor::Pushed { port, view },
                })
            }
            PortColumn::Read(Functional::Flag(flavour)) => {
                let (lane_start, lane_end) = check_lanes(key.lanes)?;
                Ok(mk(
                    lane_start,
                    lane_end,
                    has_records,
                    SymbolicPortFactor::Flag { flavour },
                ))
            }
            PortColumn::Read(Functional::Word(form)) => {
                let (lane_start, lane_end) = check_lanes(key.lanes)?;
                Ok(mk(
                    lane_start,
                    lane_end,
                    has_records,
                    SymbolicPortFactor::Word { form },
                ))
            }
            PortColumn::Read(functional) => {
                let (lane_start, lane_end) = check_lanes(key.lanes)?;
                let pointer = functional
                    .pointer()
                    .ok_or_else(|| port_error("a pointer read outside its table"))?;
                let layout = match pointer {
                    Pointer::Cycle => &self.family.cycle,
                    Pointer::Base(port) => self
                        .family
                        .bases
                        .get(port)
                        .ok_or_else(|| port_error("a read of an absent pointer"))?,
                };
                let table = PointerTable::new(
                    layout,
                    key,
                    self.family,
                    self.points,
                    functional,
                    reads,
                    cache,
                )?;
                if table.constant_row().is_some() {
                    let values = table.into_constant();
                    return Ok(mk(
                        lane_start,
                        lane_end,
                        false,
                        SymbolicPortFactor::ConstLane { values },
                    ));
                }
                if let Some((shift, mask, radix, _)) = table.single_chunk() {
                    let bits = table.bits();
                    let dict = table.into_digits();
                    return Ok(mk(
                        lane_start,
                        lane_end,
                        has_records,
                        SymbolicPortFactor::DictPtr {
                            pointer,
                            bits,
                            shift,
                            mask,
                            radix,
                            dict,
                        },
                    ));
                }
                let raw_chunks = table.chunks();
                if raw_chunks.len() < 2 {
                    return Err(port_error("pointer chunk radix exceeds 256"));
                }
                let mut chunks = Vec::with_capacity(raw_chunks.len());
                for (shift, mask, radix, dict) in raw_chunks {
                    if radix == 0 || radix > MAX_CHUNK_RADIX {
                        return Err(port_error("pointer chunk radix exceeds 256"));
                    }
                    chunks.push(SymbolicPtrChunk {
                        shift,
                        mask,
                        radix,
                        dict: dict.to_vec(),
                    });
                }
                Ok(mk(
                    lane_start,
                    lane_end,
                    has_records,
                    SymbolicPortFactor::MultiPtr {
                        pointer,
                        bits: table.bits(),
                        chunks,
                    },
                ))
            }
        }
    }
}
