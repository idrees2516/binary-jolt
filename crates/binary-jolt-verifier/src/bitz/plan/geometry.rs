//! BitZ level geometry: the one owner of the partial width, the
//! implementation limits, the P5 level transition, the product-tree layer shape and the
//! auxiliary layout. The planner prices these shapes and the exponent prover and verifier
//! iterate them, so neither restates a size.
//!
//! Candidate sizing and execution levels use the same checked P5 transition.

use serde::{Deserialize, Serialize};

use super::{BitzVersion, PlanError};
use crate::bitz::exponent::batch::Batch;
#[cfg(test)]
use crate::bitz::exponent::batch::BatchGeometry;
use crate::bitz::piop::IntegerPads;

/// Row exponent of a nonterminal level's partial table: a partial is a 128-bit integer, so its
/// bit table has seven bit-position coordinates below its column coordinates.
pub const PARTIAL_ROW_LOG: u8 = 7;
/// Record-round bound used by the sparse proof codec and prover.
pub const LOG_N_LIMIT: u8 = 32;
/// Largest logical-bit exponent in a P1 layout and the keyed P5 frontier.
pub(super) const P1_LOG_N_LIMIT: u8 = 36;
/// Implementation maximum of the row exponent: the Proth prime table has one row per value. A
/// version's `r_log_cap` lies in `1..=R_LOG_LIMIT` and is what caps a schedule.
pub const R_LOG_LIMIT: u8 = 12;
/// A nonterminal level must shrink the next table, `n - r + 7 < n` (P5).
pub const NONTERMINAL_R_MIN: u8 = PARTIAL_ROW_LOG + 1;
/// Each nonterminal level decreases the starting exponent by at least one.
pub(super) const fn max_levels(n: u8) -> usize {
    n.saturating_sub(NONTERMINAL_R_MIN) as usize + 1
}
/// The pad block of `specs/zk-bitz.md` ("Reduction to one column"): `L` pads of `b + 136` bits,
/// the pad index on the low axis, both axes rounded up to powers of two. The first split keeps
/// the whole pad index in its rows.
#[cfg(any(test, feature = "test-utils"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct PadBlock {
    pub start: u8,
    pub least_split: u8,
}

#[cfg(any(test, feature = "test-utils"))]
impl PadBlock {
    pub(super) fn new(pads: &IntegerPads) -> Result<Self, PlanError> {
        let [least_split, bits] = pads.block_logs();
        let start = least_split.checked_add(bits).ok_or(PlanError::Overflow)?;
        Ok(Self { start, least_split })
    }
}

/// The merged terminal column's row exponent `ceil(log2(2^t_X + 2^t_Y))`.
#[cfg(any(test, feature = "test-utils"))]
pub(super) fn merged_rows(witness: u8, pad: u8) -> Result<u8, PlanError> {
    let terms = |t: u8| 1u128.checked_shl(u32::from(t)).ok_or(PlanError::Overflow);
    ceil_log2(
        terms(witness)?
            .checked_add(terms(pad)?)
            .ok_or(PlanError::Overflow)?,
    )
}

#[cfg(any(test, feature = "test-utils"))]
pub(super) fn ceil_log2(x: u128) -> Result<u8, PlanError> {
    x.checked_next_power_of_two()
        .and_then(|p| u8::try_from(p.trailing_zeros()).ok())
        .ok_or(PlanError::Overflow)
}

/// The shared root value a nonterminal level sends before its forests.
const ROOT_VALUES: u64 = 1;

/// One BitZ level over `2^n` bits with `2^r` rows and `C = 2^(n-r)` columns. A terminal level
/// discloses its C column partials, or for a chain with a pad block commits the quotient of its
/// one partial; a nonterminal level commits them as the next level's input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Level {
    n: u8,
    r: u8,
    terminal: bool,
    quotient: bool,
}

impl Level {
    /// A level of the planner's search, with `1 <= r <= n`; a nonterminal one has a
    /// [`Self::continuation`].
    pub(super) const fn new(n: u8, r: u8, terminal: bool) -> Self {
        Self {
            n,
            r,
            terminal,
            quotient: false,
        }
    }

    /// The merged terminal of a chain with a pad block: one column whose forest also holds the
    /// `r` digits of the committed quotient.
    #[cfg(any(test, feature = "test-utils"))]
    const fn with_quotient(r: u8) -> Self {
        Self {
            quotient: true,
            ..Self::new(r, r, true)
        }
    }

    /// P5: the next level's `n`, `n - r + 7`, when a level of `2^n` bits and `2^r` rows may be
    /// nonterminal (`r >= 8` and `n > r`).
    pub(super) const fn continuation(n: u8, r: u8) -> Option<u8> {
        if r >= NONTERMINAL_R_MIN && n > r {
            Some(n - r + PARTIAL_ROW_LOG)
        } else {
            None
        }
    }

    /// A zero-knowledge block split (`specs/zk-bitz.md`, step 2): row exponent `s` with
    /// `least <= s <= r_max` on a block of `2^t` terms continues by the P5 transition.
    #[cfg(any(test, feature = "test-utils"))]
    pub(super) fn split(t: u8, s: u8, least: u8, r_max: u8) -> Option<u8> {
        if (least..=r_max).contains(&s) {
            Self::continuation(t, s)
        } else {
            None
        }
    }

    /// P5 and the version's row cap.
    const fn admitted(self, r_cap: u8) -> bool {
        self.r >= 1
            && self.r <= r_cap
            && self.r <= self.n
            && (self.terminal || Self::continuation(self.n, self.r).is_some())
    }

    pub const fn n(self) -> u8 {
        self.n
    }

    pub const fn r(self) -> u8 {
        self.r
    }

    pub const fn is_terminal(self) -> bool {
        self.terminal
    }

    pub const fn column_log(self) -> u8 {
        self.n - self.r
    }

    pub const fn rows(self) -> usize {
        1 << self.r
    }

    pub const fn columns(self) -> usize {
        1 << self.column_log()
    }

    pub const fn has_quotient(self) -> bool {
        self.quotient
    }

    /// The partials a terminal level discloses: none when the committed quotient replaces them.
    pub const fn disclosed_columns(self) -> usize {
        if self.quotient {
            0
        } else {
            self.columns()
        }
    }

    /// The forest over `L(i,j) = 1 + (beta_i + 1) x_ij`. The quotient digits follow the `2^r`
    /// rows, and since `r < 2^r` the `2^(r+1)` leaves hold both.
    pub const fn left(self) -> TreeShape {
        let rows = if self.quotient { self.r + 1 } else { self.r };
        TreeShape::quaternary(rows, self.column_log())
    }

    /// The forest over the partial bits `t_kj`, absent at the terminal level.
    pub const fn right(self) -> Option<TreeShape> {
        if self.terminal {
            None
        } else {
            Some(TreeShape::quaternary(PARTIAL_ROW_LOG, self.column_log()))
        }
    }

    /// `log2` of the partial table a nonterminal level commits, which is the next level's `n`.
    pub const fn partial_log(self) -> Option<u8> {
        if self.terminal {
            None
        } else {
            Self::continuation(self.n, self.r)
        }
    }

    /// H values for this level with isolated forests, excluding terminal partials.
    pub fn sent_values(self) -> u64 {
        self.left().sent_values()
            + self
                .right()
                .map_or(0, |right| right.sent_values() + ROOT_VALUES)
    }
}

/// One product layer: `arity_log` child bits under `parent_vars` sumcheck variables, the column
/// variables first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layer {
    arity_log: u8,
    parent_vars: u8,
}

impl Layer {
    pub const fn arity_log(self) -> u32 {
        self.arity_log as u32
    }

    pub const fn arity(self) -> usize {
        1 << self.arity_log
    }

    pub const fn parent_vars(self) -> usize {
        self.parent_vars as usize
    }

    /// The normalized round cofactor's degree: `arity` linear factors.
    pub const fn quotient_degree(self) -> usize {
        self.arity()
    }

    /// `A` values per round and the `A` child values.
    pub const fn sent_values(self) -> u64 {
        let arity = 1u64 << self.arity_log;
        arity * self.parent_vars as u64 + arity
    }
}

/// A forest of `2^column_log` product trees with `2^row_log` leaves each: arity-four layers, and
/// a binary top layer when `row_log` is odd.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(
    clippy::struct_field_names,
    reason = "every field is a base-two logarithm, so every name ends in `_log`"
)]
pub struct TreeShape {
    row_log: u8,
    column_log: u8,
    /// 2 for every schedule; 1 only in the all-binary shape of the arity comparison.
    max_arity_log: u8,
}

impl TreeShape {
    const fn quaternary(row_log: u8, column_log: u8) -> Self {
        Self {
            row_log,
            column_log,
            max_arity_log: 2,
        }
    }

    /// The all-binary forest, the baseline of the arity comparison. No schedule uses it.
    #[cfg(any(test, feature = "test-utils"))]
    pub const fn binary(row_log: u8, column_log: u8) -> Self {
        Self {
            row_log,
            column_log,
            max_arity_log: 1,
        }
    }

    pub const fn row_log(self) -> u8 {
        self.row_log
    }

    pub const fn column_log(self) -> u8 {
        self.column_log
    }

    /// Layers from the root down; the leaf point has `row_log + column_log` coordinates.
    pub fn layers_top_down(self) -> impl Iterator<Item = Layer> {
        let top = self.row_log % self.max_arity_log;
        let arity_logs =
            std::iter::repeat_n(top, usize::from(top != 0)).chain(std::iter::repeat_n(
                self.max_arity_log,
                usize::from(self.row_log / self.max_arity_log),
            ));
        arity_logs.scan(self.column_log, |parent_vars, arity_log| {
            let layer = Layer {
                arity_log,
                parent_vars: *parent_vars,
            };
            *parent_vars += arity_log;
            Some(layer)
        })
    }

    /// Child-bit counts from the leaves up, as the witness is built.
    pub fn arity_logs_bottom_up(self) -> Vec<u32> {
        let mut arity_logs = self
            .layers_top_down()
            .map(Layer::arity_log)
            .collect::<Vec<_>>();
        arity_logs.reverse();
        arity_logs
    }

    /// The forest's compressed round and child values.
    pub fn sent_values(self) -> u64 {
        self.layers_top_down().map(Layer::sent_values).sum()
    }

    /// GKR rounds: one per parent variable of every layer.
    pub fn rounds(self) -> u64 {
        self.layers_top_down()
            .map(|layer| u64::from(layer.parent_vars))
            .sum()
    }

    /// GKR layers, `ceil(row_log / 2)` at arity four.
    pub fn layer_count(self) -> u64 {
        u64::from(self.row_log.div_ceil(self.max_arity_log))
    }
}

/// A level chain that P5 admitted under a version: each nonterminal level's partial table is
/// the next level's input, and only the last level is terminal. The empty chain is an absent
/// integer family, which skips the whole prelude. A chain with a pad block
/// (`Self::blocks`) starts its pad block on the pad bits, and the remainders of both
/// blocks form its terminal; the serialized form carries only a single chain.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "(u8, Vec<u8>)", into = "(u8, Vec<u8>)")]
pub struct Levels {
    levels: Vec<Level>,
    pad: Option<PadSplit>,
}

/// The pad block of a zero-knowledge chain: its first level's index, the
/// logs of the terms that each block leaves to the merged terminal, and its pads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PadSplit {
    first: usize,
    stops: [u8; 2],
    shape: IntegerPads,
}

impl From<Levels> for (u8, Vec<u8>) {
    fn from(levels: Levels) -> Self {
        let n = levels.first().map_or(0, |level| level.n());
        let rows = levels.levels.into_iter().map(|level| level.r()).collect();
        (n, rows)
    }
}

impl TryFrom<(u8, Vec<u8>)> for Levels {
    type Error = PlanError;

    fn try_from((n, rows): (u8, Vec<u8>)) -> Result<Self, Self::Error> {
        if rows.is_empty() {
            return if n == 0 {
                Ok(Self::absent())
            } else {
                Err(PlanError::NoSchedule)
            };
        }
        Self::chain(n, &rows, &BitzVersion::DEFAULT)
    }
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "tests use fixed registered geometry")]
mod serialization_tests {
    use super::{Level, Levels};

    // keep: (e) Registered level encodings reject invalid chains
    #[test]
    fn registered_levels_preserve_chain_admission() {
        let levels: Levels = serde_json::from_str("[9,[8,8]]").unwrap();
        assert_eq!(
            levels.as_slice(),
            &[Level::new(9, 8, false), Level::new(8, 8, true)]
        );
        assert_eq!(serde_json::to_string(&levels).unwrap(), "[9,[8,8]]");
        for invalid in ["[9,[7,8]]", "[37,[12]]", "[9,[0]]", "[1,[]]"] {
            assert!(serde_json::from_str::<Levels>(invalid).is_err());
        }
        assert!(serde_json::from_str::<Levels>("[0,[]]").unwrap().is_empty());
    }
}

impl Levels {
    /// The chain from a first level of `2^n` bits with the row exponents `rows`, or
    /// [`PlanError::NoSchedule`] when a level breaks P5 or the version's row cap, and
    /// [`PlanError::LayoutTooLarge`] when `n` exceeds the version's `log_n_max`.
    pub(super) fn chain(n: u8, rows: &[u8], version: &BitzVersion) -> Result<Self, PlanError> {
        let levels = checked_levels(n, rows.iter().copied(), version)?.collect::<Result<_, _>>()?;
        Ok(Self { levels, pad: None })
    }

    /// A chain for tests and benchmarks that need a given schedule rather than the planner's
    /// choice, under the same admission as the planner's output.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn checked(n: u8, rows: &[u8], version: &BitzVersion) -> Result<Self, PlanError> {
        version.check()?;
        Self::chain(n, rows, version)
    }

    /// A zero-knowledge chain (`specs/zk-bitz.md`, "Reduction to one column"): the witness
    /// block's splits `witness` from `2^n` terms, the pad block's splits `pads` from the pad
    /// rectangle of `shape`, then the merged terminal. The pad block splits at least once,
    /// first with at least `ceil(log2 L)` rows, and every row exponent, the terminal's
    /// included, is at most `r_log_cap_for(n)`.
    #[cfg(any(test, feature = "test-utils"))]
    pub(crate) fn blocks(
        n: u8,
        (witness, pads): (&[u8], &[u8]),
        shape: &IntegerPads,
        version: &BitzVersion,
    ) -> Result<Self, PlanError> {
        version.check()?;
        if n > version.log_n_max {
            return Err(PlanError::LayoutTooLarge {
                needed: n,
                limit: version.log_n_max,
            });
        }
        let cap = version.r_log_cap_for(n);
        let PadBlock { start, least_split } = PadBlock::new(shape)?;
        let (mut levels, mut stops) = (Vec::new(), [n, start]);
        let [witness_stop, pad_stop] = &mut stops;
        for (stop, rows, least) in [(witness_stop, witness, 1), (pad_stop, pads, least_split)] {
            for (index, &r) in rows.iter().enumerate() {
                let least = if index == 0 { least } else { 1 };
                let next = Level::split(*stop, r, least, cap);
                levels.push(Level::new(*stop, r, false));
                *stop = next.ok_or(PlanError::NoSchedule)?;
            }
        }
        let r = merged_rows(stops[0], stops[1])?;
        if pads.is_empty() || r > cap {
            return Err(PlanError::NoSchedule);
        }
        levels.push(Level::with_quotient(r));
        let first = witness.len();
        let shape = *shape;
        let pad = Some(PadSplit {
            first,
            stops,
            shape,
        });
        Ok(Self { levels, pad })
    }

    /// The table level `index` reads: table 0 holds the input bits, table `k + 1` the
    /// partial bits of level k, and table [`Self::len`] the pad bits of a pad block. The
    /// merged terminal reads [`Self::merged`] instead.
    pub fn input_table(&self, index: usize) -> usize {
        match self.pad {
            Some(pad) if index == pad.first => self.levels.len(),
            _ => index,
        }
    }

    /// The merged terminal's inputs, each a table and the log of its terms: the witness
    /// block's remaining terms, then the pad block's.
    pub fn merged(&self) -> Option<[(usize, u8); 2]> {
        let pad = self.pad?;
        let terminal = self.levels.len().checked_sub(1)?;
        Some([(pad.first, pad.stops[0]), (terminal, pad.stops[1])])
    }

    /// The term exponents of the input tables: the witness block's, then the pad block's for
    /// a chain with a pad block.
    pub fn input_logs(&self) -> [Option<u8>; 2] {
        let witness = match self.pad {
            Some(pad) if pad.first == 0 => Some(pad.stops[0]),
            _ => self.first().map(Level::n),
        };
        let pads = self
            .pad
            .and_then(|pad| self.levels.get(pad.first))
            .map(|level| level.n);
        [witness, pads]
    }

    /// The committed quotient of a chain with a pad block: its bit table, the one after the pad
    /// bits, and its `r` digits.
    pub fn quotient(&self) -> Option<(usize, u8)> {
        let terminal = self.terminal().filter(|level| level.quotient)?;
        Some((self.levels.len() + 1, terminal.r))
    }

    /// The index of the pad block's first level; none for a chain without a pad block.
    pub fn pad_first(&self) -> Option<usize> {
        self.pad.map(|pad| pad.first)
    }

    /// The pads whose bits the pad block reads, with their table [`Self::len`].
    pub fn pads(&self) -> Option<(usize, &IntegerPads)> {
        Some((self.levels.len(), &self.pad.as_ref()?.shape))
    }

    /// Whether level `index` starts a block or is the merged terminal, so its row
    /// coefficients are not the doubled bits of a previous partial.
    pub fn starts_block(&self, index: usize) -> bool {
        index == 0
            || self
                .pad
                .is_some_and(|pad| index == pad.first || index + 1 == self.levels.len())
    }

    /// The absent integer family.
    pub const fn absent() -> Self {
        Self {
            levels: Vec::new(),
            pad: None,
        }
    }

    pub fn as_slice(&self) -> &[Level] {
        &self.levels
    }

    pub fn len(&self) -> usize {
        self.levels.len()
    }

    pub fn is_empty(&self) -> bool {
        self.levels.is_empty()
    }

    pub fn first(&self) -> Option<Level> {
        self.levels.first().copied()
    }

    pub fn terminal(&self) -> Option<Level> {
        self.levels.last().copied()
    }

    /// Whether every level's partials fit 128 bits: `q < 2^(128 - r_max)` (5), so
    /// `R lift(a) < 2^128` for every row.
    pub fn admits_modulus(&self, q: u128) -> bool {
        let r_max = self.levels.iter().map(|level| level.r).max();
        r_max.is_none_or(|r| q >> (128 - u32::from(r)) == 0)
    }

    /// H values of the whole exponent proof, excluding nonces and disclosed partials.
    pub fn sent_values(&self) -> u64 {
        Batch::new(self).sent_values()
    }

    /// The auxiliary payload: nonterminal partial tables in level order, each `2^(c+7)`
    /// bits with the bit position as its low seven coordinates, then the quotient's digits, in
    /// one power-of-two capacity (P6).
    pub fn aux_layout(&self) -> AuxLayout {
        let mut offset = 0u64;
        let mut tables = self
            .levels
            .iter()
            .filter_map(|level| level.partial_log())
            .map(|log_bits| {
                let table = AuxTable { offset, log_bits };
                offset += 1 << log_bits;
                table
            })
            .collect::<Vec<_>>();
        let quotient = self.quotient().map(|(table, digits)| {
            let log_bits = digits.next_power_of_two().trailing_zeros() as u8;
            tables.push(AuxTable { offset, log_bits });
            offset += u64::from(digits);
            table
        });
        let capacity_log = match self.pad {
            None => {
                (tables.first()).map(|first| aux_log_capacity(first.log_bits, tables.len() > 1))
            }
            Some(_) => (offset > 0).then(|| offset.next_power_of_two().trailing_zeros() as u8),
        };
        AuxLayout {
            tables,
            quotient,
            live_bits: offset,
            capacity_log,
        }
    }
}

fn checked_levels(
    n: u8,
    rows: impl ExactSizeIterator<Item = u8>,
    version: &BitzVersion,
) -> Result<impl Iterator<Item = Result<Level, PlanError>>, PlanError> {
    if n > version.log_n_max {
        return Err(PlanError::LayoutTooLarge {
            needed: n,
            limit: version.log_n_max,
        });
    }
    let len = rows.len();
    if len > max_levels(n) {
        return Err(PlanError::NoSchedule);
    }
    let r_cap = version.r_log_cap;
    Ok(rows.enumerate().scan(n, move |next, (index, r)| {
        let level = Level::new(*next, r, index + 1 == len);
        if !level.admitted(r_cap) {
            return Some(Err(PlanError::NoSchedule));
        }
        *next = level.partial_log().unwrap_or(*next);
        Some(Ok(level))
    }))
}

/// Auxiliary capacity key for a candidate's strictly decreasing partial tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct AuxTables {
    pub first: u8,
    pub multi: bool,
}

impl AuxTables {
    pub(super) const fn log_capacity(self) -> u8 {
        aux_log_capacity(self.first, self.multi)
    }
}

/// P5 geometry for the exhaustive schedule test.
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct CandidateGeometry {
    pub max_r: u8,
    pub aux: Option<AuxTables>,
    pub live_bits: u64,
}

#[cfg(test)]
impl CandidateGeometry {
    pub(super) fn new(
        n: u8,
        rows: impl ExactSizeIterator<Item = u8>,
        version: &BitzVersion,
    ) -> Result<Self, PlanError> {
        let levels = u8::try_from(rows.len()).map_err(|_| PlanError::Overflow)?;
        if levels == 0 {
            return Err(PlanError::NoSchedule);
        }
        let mut geometry = Self {
            max_r: 0,
            aux: None,
            live_bits: 0,
        };
        let mut max_columns = 0;
        for level in checked_levels(n, rows, version)? {
            let level = level?;
            let columns = level.column_log();
            geometry.max_r = geometry.max_r.max(level.r());
            max_columns = max_columns.max(columns);
            if let Some(partial) = level.partial_log() {
                let tables = geometry.aux.get_or_insert(AuxTables {
                    first: partial,
                    multi: false,
                });
                tables.multi |= partial != tables.first;
                let bits = 1u64
                    .checked_shl(u32::from(partial))
                    .ok_or(PlanError::Overflow)?;
                geometry.live_bits = geometry
                    .live_bits
                    .checked_add(bits)
                    .ok_or(PlanError::Overflow)?;
            }
        }
        let batch = BatchGeometry::new(geometry.max_r, max_columns, usize::from(levels));
        if batch.variables() >= u64::BITS as usize {
            return Err(PlanError::Overflow);
        }
        Ok(geometry)
    }
}

/// P6's capacity of the auxiliary root: the partial tables strictly decrease, so the first
/// table's `2^first` bits fill it alone, and more than one table fits in `2^(first+1)`.
pub(super) const fn aux_log_capacity(first: u8, more: bool) -> u8 {
    if more {
        first + 1
    } else {
        first
    }
}

/// One nonterminal level's partial bits inside the auxiliary payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuxTable {
    offset: u64,
    log_bits: u8,
}

impl AuxTable {
    /// Bit offset in the payload.
    pub const fn offset(self) -> u64 {
        self.offset
    }

    pub const fn log_bits(self) -> u8 {
        self.log_bits
    }
}

/// Bit offsets of every nonterminal table and of the quotient, and the payload capacity; no
/// capacity when every partial is disclosed and nothing is committed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuxLayout {
    tables: Vec<AuxTable>,
    /// The quotient's bit table, held by the last auxiliary table.
    quotient: Option<usize>,
    live_bits: u64,
    capacity_log: Option<u8>,
}

impl AuxLayout {
    pub fn tables(&self) -> &[AuxTable] {
        &self.tables
    }

    /// The nonterminal partial tables, without the quotient.
    pub fn partials(&self) -> &[AuxTable] {
        let count = self.tables.len() - usize::from(self.quotient.is_some());
        self.tables.get(..count).unwrap_or_default()
    }

    /// The auxiliary table of bit table `index`: table `k + 1` holds level k's partials, and
    /// the quotient's table holds its digits.
    pub fn table(&self, index: usize) -> Option<AuxTable> {
        if self.quotient == Some(index) {
            return self.tables.last().copied();
        }
        self.partials().get(index.checked_sub(1)?).copied()
    }

    /// The committed bits before padding: every partial table and the quotient's digits.
    pub const fn live_bits(&self) -> u64 {
        self.live_bits
    }

    pub const fn capacity_log(&self) -> Option<u8> {
        self.capacity_log
    }
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "literal schedules")]
mod tests {
    use super::{AuxTable, Levels, TreeShape, P1_LOG_N_LIMIT};
    use crate::bitz::plan::{BitzVersion, PlanError};

    fn chain(n: u8, rows: &[u8]) -> Result<Levels, PlanError> {
        Levels::checked(n, rows, &BitzVersion::DEFAULT)
    }

    // keep: (e) P5 rejects invalid level chains and exponents
    #[test]
    fn chains_follow_rule_p5_and_the_version_caps() {
        let levels = chain(20, &[10, 9]).unwrap();
        let ns = levels.as_slice().iter().map(|l| l.n()).collect::<Vec<_>>();
        assert_eq!(ns, [20, 17]);
        assert!(levels.terminal().unwrap().is_terminal());
        assert!(!levels.first().unwrap().is_terminal());
        // A nonterminal level must shrink the next table.
        assert_eq!(chain(20, &[7, 10]), Err(PlanError::NoSchedule));
        // r above the version cap, and above the implementation maximum.
        let capped = BitzVersion {
            r_log_cap: 10,
            ..BitzVersion::DEFAULT
        };
        assert_eq!(
            Levels::checked(20, &[11], &capped),
            Err(PlanError::NoSchedule)
        );
        assert!(Levels::checked(20, &[10], &capped).is_ok());
        assert_eq!(chain(20, &[13]), Err(PlanError::NoSchedule));
        // n above the version's (and the implementation's) maximum.
        assert_eq!(
            chain(37, &[12]),
            Err(PlanError::LayoutTooLarge {
                needed: 37,
                limit: 36
            })
        );
        assert!(matches!(
            Levels::checked(
                P1_LOG_N_LIMIT + 1,
                &[12],
                &BitzVersion {
                    log_n_max: P1_LOG_N_LIMIT + 1,
                    ..BitzVersion::DEFAULT
                }
            ),
            Err(PlanError::InvalidVersion(_))
        ));
        assert!(chain(20, &[]).unwrap().is_empty());
    }

    // keep: (d) Auxiliary table offsets follow exponent-level order
    #[test]
    fn aux_layout_concatenates_nonterminal_tables() {
        let layout = chain(24, &[10, 10, 9]).unwrap().aux_layout();
        assert_eq!(
            layout.tables(),
            [
                AuxTable {
                    offset: 0,
                    log_bits: 21
                },
                AuxTable {
                    offset: 1 << 21,
                    log_bits: 18
                }
            ]
        );
        assert_eq!(layout.capacity_log(), Some(22));
        assert_eq!(chain(16, &[8]).unwrap().aux_layout().capacity_log(), None);
        assert_eq!(
            chain(16, &[8, 9]).unwrap().aux_layout().capacity_log(),
            Some(15)
        );
    }

    // keep: (e) The largest row exponent bounds the admissible modulus
    #[test]
    fn modulus_bound_follows_the_largest_row_exponent() {
        let levels = chain(24, &[10, 12]).unwrap();
        assert!(levels.admits_modulus((1 << 116) - 1));
        assert!(!levels.admits_modulus(1 << 116));
    }

    // keep: (c) Binary trees have one layer per row bit and one round per parent variable
    #[test]
    fn binary_tree_layers_and_rounds_match_the_geometry() {
        let shape = TreeShape::binary(5, 8);
        assert_eq!(
            (shape.layer_count(), shape.rounds()),
            (5, (8..13).sum::<u64>())
        );
    }
}
