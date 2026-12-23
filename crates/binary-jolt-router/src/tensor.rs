//! The sparse routing tensors of the BinaryRouter.
//!
//! One routing tensor maps every target bit to where it reads from: a source
//! bit, or a public extension constant. The two families of the Magnetar
//! router are constructors of this one shape:
//!
//! - [`RoutingTable::shift`] is the shift extension `R_sh`: the word
//!   rotations and shifts the fixed netlist's forms ride — the σ and Σ
//!   rotations of the SHA-256 message schedule and round — as one sparse
//!   map from each target bit to the source bit it reads, the
//!   shifted-out targets reading the extension constant.
//! - [`RoutingTable::store`] is the sub-word store `R_st`: the addressed
//!   word's stored span reads the store's data bits, the rest of the memory
//!   reads the old cell bits, and the store's address carries an increment
//!   counter — [`IncTimeline`] — so a later store to the same word
//!   supersedes an earlier one and the routing stays keyed by the low
//!   address plus the counter.
//!
//! The routing is public and verifier-constructible: both sides build the
//! same table from the public word shape, the public store plan or the
//! public endpoint constants, and the routing check of
//! [`crate::routing`] then proves the target table is the routing of the
//! source table.

/// One target bit's route: a source bit or a public constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Rout {
    /// The target reads source bit `index`.
    Source(usize),
    /// The target reads the public constant `bit`.
    Const(bool),
}

/// The kind of a word shift or rotation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShiftKind {
    /// Rotate right: the word's low bits wrap to the top.
    RotateRight,
    /// Rotate left: the word's high bits wrap to the bottom.
    RotateLeft,
    /// Shift left with zero extension.
    ShiftLeft,
    /// Shift right with zero extension.
    ShiftRight,
}

/// A sparse routing tensor: every target bit's read.
///
/// Targets and sources are bit positions in two separate tables, both a
/// power of two long, least significant bit of the least word first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoutingTable {
    route: Vec<Rout>,
    sources: usize,
}

impl RoutingTable {
    /// An all-constant routing of `targets` target bits from `sources`
    /// source bits: every target reads the extension constant false.
    #[must_use]
    pub fn with_constants(targets: usize, sources: usize) -> Self {
        Self {
            route: vec![Rout::Const(false); targets],
            sources,
        }
    }

    /// The shift-extension routing `R_sh` of one word operation.
    ///
    /// The routing of `words` words of `width` bits each: every word's
    /// target bits read the same word's source bits under the shift or
    /// rotation, the shifted-out targets reading the extension constant
    /// false. A rotation is a permutation of the word's bits; a shift
    /// with zero extension is injective with constant tails.
    #[must_use]
    pub fn shift(words: usize, width: u32, amount: u32, kind: ShiftKind) -> Self {
        let bits = words * width as usize;
        let width = width as usize;
        let amount = amount as usize % (width.max(1));
        let mut route = vec![Rout::Const(false); bits];
        for word in 0..words {
            let base = word * width;
            for bit in 0..width {
                let target = base + bit;
                let routed = match kind {
                    ShiftKind::RotateRight => Some(base + (bit + amount) % width),
                    ShiftKind::RotateLeft => Some(base + (bit + width - amount) % width),
                    ShiftKind::ShiftLeft if bit >= amount => Some(base + (bit - amount)),
                    ShiftKind::ShiftLeft => None,
                    ShiftKind::ShiftRight if bit + amount < width => {
                        Some(base + bit + amount)
                    }
                    ShiftKind::ShiftRight => None,
                };
                route[target] = match routed {
                    Some(source) if source < bits => Rout::Source(source),
                    _ => Rout::Const(false),
                };
            }
        }
        Self {
            route,
            sources: bits,
        }
    }

    /// The sub-word store routing `R_st` of one store into a word memory.
    ///
    /// The memory is `words` words of `width` bits. The store writes `span`
    /// bits of data at bit offset `offset` of the word at `address`: the
    /// addressed span's targets read the store's data bits — appended after
    /// the old memory bits in the source table — and every other target
    /// reads the old cell bit at its own position. The store's address keys
    /// the low bits of the word's counter in the store plan's
    /// [`IncTimeline`]; this table is the value routing of one store step.
    #[must_use]
    pub fn store(words: usize, width: u32, address: usize, offset: u32, span: u32) -> Self {
        let bits = words * width as usize;
        let data_bits = span as usize;
        let mut route = vec![Rout::Source(0); bits];
        for target in 0..bits {
            route[target] = Rout::Source(target);
        }
        let in_range = address < words && offset + span <= width;
        if in_range {
            let base = address * width as usize + offset as usize;
            for k in 0..span as usize {
                route[base + k] = Rout::Source(bits + k);
            }
        }
        Self {
            route,
            sources: (bits + data_bits).next_power_of_two(),
        }
    }

    /// Set one target's route from a source bit.
    ///
    /// The builder for the flat chains: the caller lays out one routing over
    /// a cube and sets the sourced targets; unset targets read the
    /// extension constant false.
    pub fn set_source(&mut self, target: usize, source: usize) {
        if let Some(rout) = self.route.get_mut(target) {
            *rout = Rout::Source(source);
        }
    }

    /// Set one target's route from a public constant bit.
    pub fn set_constant(&mut self, target: usize, bit: bool) {
        if let Some(rout) = self.route.get_mut(target) {
            *rout = Rout::Const(bit);
        }
    }

    /// The target count.
    #[must_use]
    pub fn targets(&self) -> usize {
        self.route.len()
    }

    /// The source count.
    #[must_use]
    pub fn sources(&self) -> usize {
        self.sources
    }

    /// The source bit a target reads, or `None` for the extension constant.
    #[must_use]
    pub fn source_of(&self, target: usize) -> Option<usize> {
        match self.route.get(target) {
            Some(Rout::Source(source)) => Some(*source),
            _ => None,
        }
    }

    /// The extension constant a target reads when unrouted.
    #[must_use]
    pub fn constant_of(&self, target: usize) -> bool {
        match self.route.get(target) {
            Some(Rout::Const(bit)) => *bit,
            _ => false,
        }
    }

    /// How many targets read a source bit.
    #[must_use]
    pub fn routed_targets(&self) -> usize {
        self.route
            .iter()
            .filter(|rout| matches!(rout, Rout::Source(_)))
            .count()
    }

    /// Apply the routing to a source table: the routed target bits.
    ///
    /// The source table holds the routing's `sources` bits (zero beyond the
    /// caller's data); the routing's length bounds the targets.
    #[must_use]
    pub fn routed(&self, source_bits: &[bool]) -> Vec<bool> {
        self.route
            .iter()
            .map(|rout| match rout {
                Rout::Source(source) => source_bits.get(*source).copied().unwrap_or(false),
                Rout::Const(bit) => *bit,
            })
            .collect()
    }

    /// The routing's shape is a cube on both sides.
    #[must_use]
    pub fn is_cube(&self) -> bool {
        self.route.len().is_power_of_two() && self.sources.is_power_of_two()
    }

    /// The routing's fold weight: for each source bit, the sum of the
    /// equality weights of the targets that read it.
    ///
    /// The argument is the equality table `eq(r, ·)` of the outer
    /// sum-check's bound point over the target cube; the returned weight
    /// row drives the source fold's sum-check over the source cube.
    #[must_use]
    pub fn fold_weight(&self, target_eq: &[crate::F128]) -> Vec<crate::F128> {
        let zero = crate::F128::from_raw(0);
        let mut weight = vec![zero; self.sources];
        for (target, rout) in self.route.iter().enumerate() {
            if let Rout::Source(source) = rout {
                weight[*source] += target_eq[target];
            }
        }
        weight
    }
}

/// The increment timeline of the sub-word stores: the `Inc` marks.
///
/// One sixty-four-bit mark row per memory word: bit `t` of a word's row
/// is set when the `t`-th store hit that word — the exact
/// characteristic-two form of the `Inc` counter, whose popcount the
/// [`IncTimeline::counters`] derivation exposes. The store's address keys
/// the low bits of the word's index, so the routing of the `t`-th store
/// is bound to the memory state after `t` increments — a later store
/// supersedes an earlier one at the same word — and the timeline's
/// residual check of [`crate::routing`] forces the marks to advance one
/// one-hot row at a time. The integer carry relation a numeric counter
/// view would need stays the netlist's own job, its adders'.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncTimeline {
    /// The memory's word count.
    pub words: usize,
    /// The addresses of the stores, in store order.
    pub stores: Vec<usize>,
}

impl IncTimeline {
    /// A fresh timeline of `words` words with no stores yet.
    #[must_use]
    pub fn new(words: usize) -> Self {
        Self {
            words,
            stores: Vec::new(),
        }
    }

    /// Push one store at `address`.
    ///
    /// Out-of-range addresses are recorded but never increment a mark;
    /// the timeline's residual check then fails, as it should.
    pub fn push(&mut self, address: usize) {
        self.stores.push(address);
    }

    /// The one-hot row of one store step: bit `step` set in the hit
    /// word's row, zero everywhere else.
    #[must_use]
    pub fn hit_row(&self, step: usize) -> Vec<bool> {
        let mut row = vec![false; self.words * 64];
        if let Some(&address) = self.stores.get(step) {
            if address < self.words && step < 64 {
                row[address * 64 + step] = true;
            }
        }
        row
    }

    /// The mark rows after `steps` stores: the XOR of the one-hot rows of
    /// the stores that have landed, one sixty-four-bit row per word.
    #[must_use]
    pub fn marks_bits(&self, steps: usize) -> Vec<bool> {
        let mut marks = vec![false; self.words * 64];
        for step in 0..steps {
            let row = self.hit_row(step);
            for (mark, hit) in marks.iter_mut().zip(row) {
                *mark ^= hit;
            }
        }
        marks
    }

    /// The `Inc` counters after every store: the popcount of each word's
    /// mark row.
    #[must_use]
    pub fn counters(&self) -> Vec<usize> {
        let marks = self.marks_bits(self.stores.len());
        (0..self.words)
            .map(|word| {
                marks[word * 64..(word + 1) * 64]
                    .iter()
                    .filter(|&&bit| bit)
                    .count()
            })
            .collect()
    }
}
