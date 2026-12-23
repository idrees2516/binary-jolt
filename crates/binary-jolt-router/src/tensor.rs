//! The BinaryRouter's sparse routing tensor of the fixed netlist.
//!
//! The flat netlist's wiring is a sparse tensor: one entry per term of a gate
//! form, routing a source — a boundary bit or a shallower wire — to the
//! destination form that reads it. Two families cover every entry:
//!
//! - **`R_st`, the subword-storage family**: the boundary terms. The source
//!   address is the boundary's low-order address `word·32 + bit`, and the
//!   word level's packing keys the same address space by `Inc`: one packed
//!   word holds a coordinate's bit for the sixteen instances of a segment,
//!   the low-order four address bits select the subword, and `Inc` walks
//!   them, carrying into the segment when they overflow
//!   ([`SubwordWalk`]). The packed kernel's round-zero products ride this
//!   addressing.
//! - **`R_sh`, the shift-extension family**: the wire terms. The source
//!   address is the wire's flat coordinate — the boundary address extended
//!   by the layer's base, the bus widths of every shallower layer, plus the
//!   slot — so routing a wire is a fixed shift of the address space.
//!
//! The destination space is the stages' gate cubes: the check stage's cube
//! (every check gate, in netlist order) and, per layer, the wire gates' cube
//! (a wire slot is its gate's index). The tensor's evaluation at a bound
//! gate point — each entry weighted by `eq(r_row, ·)` at its destination —
//! is the decomposition the routed reduction consumes: a stage's claims fall
//! on the source coordinates and on the shallower wires, the claims the next
//! stages certify.

use binary_jolt_sha256_gkr::netlist::{Netlist, Term};

/// Instances one word-level segment covers: the RMFE packing width.
pub const SEGMENT: usize = binary_jolt_sha256_gkr::packed::PACK;

/// The routing families of the tensor's entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Family {
    /// `R_sh`: a wire term, routed by the shift extension of the flat
    /// address space.
    ShiftExtension,
    /// `R_st`: a boundary term, stored by the boundary's low-order address
    /// and keyed by `Inc` in the packed view.
    SubwordStorage,
}

impl Family {
    /// The family of a term: wires are shift-extension entries, boundary
    /// bits subword-storage entries.
    #[must_use]
    pub fn of(term: &Term) -> Self {
        match term {
            Term::Wire { .. } => Self::ShiftExtension,
            Term::Boundary { .. } => Self::SubwordStorage,
        }
    }
}

/// One destination of the routing tensor: a form of one gate of one stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Stage {
    /// The check stage: the cube of every check gate, in netlist order.
    Check,
    /// The layer stage `layer`: the cube of layer `layer`'s wire gates; a
    /// wire slot is its gate's index within the layer.
    Layer(usize),
}

/// The `Inc`-keyed subword walk of the packed view.
///
/// The packing holds one coordinate's bit for the [`SEGMENT`] instances of a
/// segment; the low-order `log(SEGMENT)` bits of the instance index select
/// the subword, and `Inc` — the increment — walks them, carrying into the
/// segment when they overflow. The walk is the storage addressing the
/// subword-storage family's entries ride in the packed kernel.
#[derive(Clone, Copy, Debug)]
pub struct SubwordWalk;

impl SubwordWalk {
    /// The bits of the low-order address one walk step flips.
    pub const LOG: usize = SEGMENT.ilog2() as usize;

    /// The subword of an instance: its low-order address bits.
    #[must_use]
    pub fn offset(instance: usize) -> usize {
        instance & (SEGMENT - 1)
    }

    /// The segment of an instance: the address above the subword bits.
    #[must_use]
    pub fn segment(instance: usize) -> usize {
        instance >> Self::LOG
    }

    /// The `Inc` step: one increment of the low-order address, carrying
    /// into the segment when the subword overflows.
    #[must_use]
    pub fn inc(instance: usize) -> usize {
        instance + 1
    }

    /// The walk of one segment: the [`SEGMENT`] instances `Inc` visits, the
    /// low-order address of each its subword cell.
    #[must_use]
    pub fn walk(segment: usize) -> Vec<usize> {
        (segment * SEGMENT..(segment + 1) * SEGMENT).collect()
    }

    /// The packed storage of one coordinate over a segment: the sixteen
    /// bits the walk visits, each stored at its low-order address. This is
    /// the `R_st` storage view of the source table — the packed kernel's
    /// products ride it.
    #[must_use]
    pub fn store(bits: &[bool]) -> u16 {
        debug_assert_eq!(bits.len(), SEGMENT);
        bits.iter()
            .enumerate()
            .fold(0u16, |acc, (i, bit)| acc | u16::from(*bit) << i)
    }
}

/// One sparse entry of the routing tensor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Entry {
    /// The destination stage.
    pub stage: Stage,
    /// The destination gate's index in the stage's cube.
    pub gate: usize,
    /// The destination form: `0` is `a`, `1` is `b`, `2` is `c`.
    pub form: usize,
    /// The routed source term.
    pub term: Term,
}

impl Entry {
    /// The entry's routing family.
    #[must_use]
    pub fn family(&self) -> Family {
        Family::of(&self.term)
    }
}

/// The sparse routing tensor of the fixed netlist.
#[derive(Clone, Debug)]
pub struct RoutingTensor {
    net: Netlist,
    /// Flat offset of each layer's bus, `wire_bases[layer - 1]`.
    wire_bases: Vec<usize>,
    /// Total wire bits across the layers.
    wires_total: usize,
    /// The tensor's entries.
    entries: Vec<Entry>,
}

impl Default for RoutingTensor {
    fn default() -> Self {
        Self::new()
    }
}

impl RoutingTensor {
    /// The routing tensor of the fixed SHA-256 compression netlist.
    #[must_use]
    pub fn new() -> Self {
        Self::from_netlist(&binary_jolt_sha256_gkr::sha256::netlist())
    }

    /// The routing tensor of any layered netlist of the same model.
    ///
    /// Every gate form's every term is one entry: check gates join the check
    /// stage's cube by their netlist order, and a layer's wire gates join
    /// their layer's cube by their gate index — which, wire gates sorting
    /// first, is the wire slot they drive.
    #[must_use]
    pub fn from_netlist(net: &Netlist) -> Self {
        let boundary_bits = net.boundary_words * 32;
        let mut wire_bases = Vec::with_capacity(net.layers.len());
        let mut offset = boundary_bits;
        for layer in &net.layers {
            wire_bases.push(offset);
            offset += layer.wires;
        }
        let wires_total = offset - boundary_bits;

        let mut entries = Vec::new();
        let mut check_index = 0;
        for layer in &net.layers {
            for (gate_index, gate) in layer.gates.iter().enumerate() {
                let stage = if gate.out.is_some() {
                    Stage::Layer(gate.layer)
                } else {
                    check_index += 1;
                    Stage::Check
                };
                let stage_gate = match stage {
                    Stage::Check => check_index - 1,
                    Stage::Layer(_) => gate_index,
                };
                for (form, term) in [&gate.a.terms, &gate.b.terms, &gate.c.terms]
                    .iter()
                    .enumerate()
                    .flat_map(|(form, terms)| terms.iter().map(move |term| (form, *term)))
                {
                    entries.push(Entry {
                        stage,
                        gate: stage_gate,
                        form,
                        term,
                    });
                }
            }
        }

        Self {
            net: net.clone(),
            wire_bases,
            wires_total,
            entries,
        }
    }

    /// The netlist the tensor routes.
    #[must_use]
    pub fn netlist(&self) -> &Netlist {
        &self.net
    }

    /// Total wire bits the tensor routes across the layers.
    #[must_use]
    pub fn wires_total(&self) -> usize {
        self.wires_total
    }

    /// The boundary bits the tensor reads: its source address space.
    #[must_use]
    pub fn boundary_bits(&self) -> usize {
        self.net.boundary_words * 32
    }

    /// Every entry of the tensor, destination stage first.
    #[must_use]
    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }

    /// The `R_st` entries: the boundary terms, stored by the low-order
    /// address and keyed by `Inc` in the packed view.
    #[must_use]
    pub fn entries_st(&self) -> usize {
        self.entries
            .iter()
            .filter(|entry| matches!(entry.family(), Family::SubwordStorage))
            .count()
    }

    /// The `R_sh` entries: the wire terms, routed by the shift extension.
    #[must_use]
    pub fn entries_sh(&self) -> usize {
        self.entries
            .iter()
            .filter(|entry| matches!(entry.family(), Family::ShiftExtension))
            .count()
    }

    /// The source address of a term: the boundary's low-order address for
    /// `R_st` entries, the shift-extended flat coordinate for `R_sh`
    /// entries.
    #[must_use]
    pub fn source(&self, term: &Term) -> usize {
        match *term {
            Term::Boundary { word, bit } => word * 32 + bit,
            Term::Wire { layer, slot } => self.boundary_bits() + self.wire_bases[layer - 1] + slot,
        }
    }

    /// The check gates' count: the check stage's cube before padding.
    #[must_use]
    pub fn check_gates(&self) -> usize {
        self.net
            .layers
            .iter()
            .flat_map(|layer| layer.gates.iter())
            .filter(|gate| gate.out.is_none())
            .count()
    }

    /// The layer stages to run, deepest first: the layers whose buses some
    /// gate reads. A layer whose wires no gate reads has no stage — its
    /// outputs are read by nothing, so nothing needs them certified.
    #[must_use]
    pub fn stage_layers(&self) -> Vec<usize> {
        let mut claimed = vec![false; self.net.layers.len()];
        for layer in &self.net.layers {
            for gate in &layer.gates {
                for term in gate
                    .a
                    .terms
                    .iter()
                    .chain(&gate.b.terms)
                    .chain(&gate.c.terms)
                {
                    if let Term::Wire { layer: m, .. } = *term {
                        claimed[m - 1] = true;
                    }
                }
            }
        }
        (1..=self.net.layers.len())
            .rev()
            .filter(|m| claimed[m - 1])
            .collect()
    }
}
