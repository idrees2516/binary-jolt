//! Lane dimensions of a level's code and the layout law of a private code
//! (`specs/zk-whir.md`, "Lane geometry and encoding").

use super::code::Domain;
use super::error::{try_vec, WhirError, WhirPart};
use super::mask::MaskWeight;
use super::params::{shrinks, Level, LevelKind, Queries, Schedule};
use crate::bitz::piop::{IntegerPads, RESIDUAL_SLOTS};
use crate::bitz::plan::{BitzVersion, IntegerClass, NONTERMINAL_R_MIN};
use crate::commitment::StaticGeometry;
use crate::grinding::GrindBits;
use crate::stages::link::binary::descriptor::KeccakRecordShape;
use crate::stages::memory::records;
use binary_jolt_arith::family::capacity::RecordType;
use binary_jolt_arith::layout::{chunk_counts, MAX_LOG_K_BYTECODE, MAX_LOG_K_RAM};
use binary_jolt_keccak::Shape;

/// What each level's lanes hold besides their messages, and on which domain.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Lanes {
    /// Each lane holds its `2^c` message coefficients, on the clear domain.
    #[default]
    Clear,
    /// A synthetic code for encoder and opening fixtures: lanes on the shifted
    /// domain without the layout law.
    #[cfg(any(test, feature = "test-utils"))]
    Shifted,
    /// A private code: level 0's lanes carry `carry` public fields after their
    /// main rows, and every level's `D` follows from the layout law. `entry`
    /// is the difficulty of level 0's entry site, after its mask claim, `base`
    /// that of the last level's base site, and `finalizer` those of level 0's
    /// finalizer sites.
    Private {
        carry: usize,
        entry: Option<GrindBits>,
        base: Option<GrindBits>,
        finalizer: FinalizerSites,
    },
}

/// The difficulties of a private level 0's finalizer sites before the bridge
/// (`specs/zk-whir.md`, "Opening event order", steps 1 and 2): the point of
/// the padding run in whole cells and of the run in one cell's bits, the same
/// two of an advice source, the joint weights and `δ`. A zero-bit site carries
/// no nonce.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FinalizerSites {
    pub cells: Option<GrindBits>,
    pub bits: Option<GrindBits>,
    pub advice_cells: Option<GrindBits>,
    pub advice_bits: Option<GrindBits>,
    pub joint: Option<GrindBits>,
    pub delta: Option<GrindBits>,
}

impl FinalizerSites {
    /// The difficulty of the site of `run`'s point, on the trace or on an `advice` source.
    pub fn padding(mut self, run: &PaddingRun, advice: bool) -> Option<GrindBits> {
        *self.padding_mut(run, advice)
    }

    pub fn padding_mut(&mut self, run: &PaddingRun, advice: bool) -> &mut Option<GrindBits> {
        match (advice, run.bits) {
            (false, false) => &mut self.cells,
            (false, true) => &mut self.bits,
            (true, false) => &mut self.advice_cells,
            (true, true) => &mut self.advice_bits,
        }
    }
}

/// The bytecode exponent `n_bc` at which the private trace rows price the shape stream:
/// every admitted `n_bc` fills the same shape cells with the same padding sites, and
/// `n_bc = 1` leaves the longest padding-bit run.
pub const PRICED_BYTECODE_EXPONENT: usize = 1;

/// The largest advice capacity `A`, in bytes, that the advised private trace rows price.
/// An advised ZK row whose statement cap exceeds it is refused.
pub const PRICED_ADVICE_BYTES: u64 = 1 << 12;

/// The fields of the private packing message: `U_0, …, U_127` and `A`.
pub const PACKING_FIELDS: usize = 129;

/// A nonempty padding run of a private trace (`specs/zk-whir.md`, "Physical padding"):
/// `len` whole cells from cell `start`, or, when `bits`, `len` bits of one cell from the
/// absolute bit `start`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PaddingRun {
    pub bits: bool,
    pub start: u64,
    pub len: u64,
}

impl PaddingRun {
    /// `h = ceil(log2 len)`, the draws of the run's point. A run of one takes none.
    pub fn draws(&self) -> u32 {
        self.len.saturating_sub(1).bit_width()
    }
}

/// The nonempty padding runs of a private trace of `2^log_rows` committed rows, `2^t`
/// cycles on each of its sheets, at a level 0 of `mu` variables whose shape stream of
/// `stream_bits` bits starts at cell `2^mu`, in increasing bit address: the whole cells
/// `[C, 2^mu)` after the clear prefix of `C = 2^(log_rows + 1)` cells, then the unused high
/// bits of the stream's last cell.
pub fn padding_runs(log_rows: u32, mu: u32, stream_bits: u64) -> Option<Vec<PaddingRun>> {
    let clear = 1u64.checked_shl(log_rows.checked_add(1)?)?;
    let main = 1u64.checked_shl(mu)?;
    let cells = PaddingRun {
        bits: false,
        start: clear,
        len: main.checked_sub(clear)?,
    };
    let bits = PaddingRun {
        bits: true,
        start: main.checked_mul(128)?.checked_add(stream_bits)?,
        len: (128 - stream_bits % 128) % 128,
    };
    let runs = [cells, bits].into_iter().filter(|run| run.len > 0);
    Some(runs.collect())
}

/// The least advice capacity in bytes. Its padding runs draw the most of each kind, so the
/// advised private trace rows price its [`advice_padding_runs`].
pub const LEAST_ADVICE_BYTES: u64 = 8;

/// The nonempty padding runs of an advice source of `capacity` bytes on its main block of
/// `2^ADVICE_MU` cells (`specs/zk-whir.md`, "Physical padding"), from the source's start
/// in increasing bit address: the unused high bits of the last cell that the capacity
/// fills, then the whole cells after it.
pub fn advice_padding_runs(capacity: u64) -> Option<Vec<PaddingRun>> {
    let bits = capacity.checked_mul(8)?;
    let cells = bits.div_ceil(128);
    let partial = PaddingRun {
        bits: true,
        start: bits,
        len: cells.checked_mul(128)?.checked_sub(bits)?,
    };
    let whole = PaddingRun {
        bits: false,
        start: cells,
        len: (1u64 << Schedule::ADVICE_MU).checked_sub(cells)?,
    };
    let runs = [partial, whole].into_iter().filter(|run| run.len > 0);
    Some(runs.collect())
}

/// The padding runs that a private trace row of `mode` prices at `log_T` on `2^log_sheets`
/// committed sheets and a level 0 of `mu` variables, each with whether it is an advice
/// source's: the trace's at [`PRICED_BYTECODE_EXPONENT`], whose shape stream on an advised
/// row ends with the prefix column `z` of the capacity whose runs draw the most and on a
/// BitZ row with integer pad bits that leave the most unused bits, then on an advised row those of
/// [`LEAST_ADVICE_BYTES`].
pub fn priced_padding_runs(
    (log_T, log_sheets): (u32, u32),
    mu: u32,
    mode: CarryMode,
) -> Option<Vec<(bool, PaddingRun)>> {
    let log_rows = log_T.checked_add(log_sheets)?;
    let stream = single_shape_bits(log_T, PRICED_BYTECODE_EXPONENT)?;
    let (prefixes, advice) = match mode {
        CarryMode::Public | CarryMode::Committed => (vec![0], Vec::new()),
        // The integer pad bits may end the stream at any bit of a cell; one bit into a cell
        // leaves the longest run.
        CarryMode::BitzPublic | CarryMode::BitzCommitted => {
            (vec![(129 - stream % 128) % 128], Vec::new())
        }
        CarryMode::Advised => {
            let capacities = LEAST_ADVICE_BYTES.ilog2()..=PRICED_ADVICE_BYTES.ilog2();
            let prefixes = capacities.map(|a| 1 << a).collect();
            (prefixes, advice_padding_runs(LEAST_ADVICE_BYTES)?)
        }
    };
    let runs = prefixes
        .into_iter()
        .map(|z: u64| padding_runs(log_rows, mu, stream + z));
    let trace = runs
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .max_by_key(|runs| runs.iter().map(PaddingRun::draws).sum::<u32>())?
        .into_iter()
        .map(|run| (false, run));
    Some(
        trace
            .chain(advice.into_iter().map(|run| (true, run)))
            .collect(),
    )
}

impl Lanes {
    pub fn domain(self) -> Domain {
        match self {
            Lanes::Clear => Domain::Clear,
            #[cfg(any(test, feature = "test-utils"))]
            Lanes::Shifted => Domain::Shifted,
            Lanes::Private { .. } => Domain::Shifted,
        }
    }
}

/// The difficulties of a private join's shared sites (`specs/zk-whir.md`,
/// "Opening event order"): `η`, the entry after every private source's mask claim,
/// and each of the `k` common rounds. A zero-bit site carries no nonce.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct JoinSites {
    pub bridge: Option<GrindBits>,
    pub entry: Option<GrindBits>,
    pub rounds: Vec<Option<GrindBits>>,
}

/// Where a source's `D` folded rows land in the level 0 of a join's tail: its
/// `K` message rows from `main`, the rest from `extra`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slots {
    pub message: usize,
    pub main: usize,
    pub extra: usize,
}

impl Slots {
    /// The tail row of folded row `r`.
    pub fn row(&self, r: usize) -> usize {
        match r.checked_sub(self.message) {
            None => self.main + r,
            Some(extra) => self.extra + extra,
        }
    }
}

/// A synchronized entrance of private sources and the trusted static table
/// into one tail (`specs/zk-whir.md`, "Joint entrance for several sources").
/// Each private source's level 0 is nonfinal, and every source folds the
/// common `k`. The tail's level 0 holds the sources' message rows in source
/// order, zeros up to its `2^μ` main rows, then their extra rows in the same
/// order as its carry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrivateJoin {
    sources: Vec<Schedule>,
    lanes: Vec<SourceLanes>,
    slots: Vec<Slots>,
    sites: JoinSites,
    tail: Schedule,
}

/// A join source's level 0: a private code's lanes, or the static table's
/// `2^k` lanes of `K = D = 2^c` coefficients on the clear domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceLanes {
    Private(LaneDimensions),
    Static { k: usize, c: usize },
}

impl SourceLanes {
    /// `D`.
    pub fn coefficients(&self) -> usize {
        match self {
            Self::Private(lanes) => lanes.coefficients(),
            Self::Static { c, .. } => 1 << c,
        }
    }

    /// `E = D − K`, none for the static table.
    pub fn extra(&self) -> usize {
        self.private().map_or(0, LaneDimensions::extra)
    }

    /// `l·D`.
    pub fn values(&self) -> usize {
        match self {
            Self::Private(lanes) => lanes.values(),
            Self::Static { k, c } => 1 << (k + c),
        }
    }

    /// The flat coefficients a packing weight may weigh: `N` of a private
    /// code, every coefficient of the static table.
    pub fn weighed(&self) -> usize {
        match self {
            Self::Private(lanes) => usize::try_from(lanes.prefix().get()).unwrap_or(usize::MAX),
            Self::Static { .. } => self.values(),
        }
    }

    /// `log2 pow2ceil(D)`.
    pub fn transform_log(&self) -> usize {
        match self {
            Self::Private(lanes) => lanes.transform_log(),
            Self::Static { c, .. } => *c,
        }
    }

    pub fn domain(&self) -> Domain {
        match self {
            Self::Private(_) => Domain::Shifted,
            Self::Static { .. } => Domain::Clear,
        }
    }

    pub fn private(&self) -> Option<&LaneDimensions> {
        match self {
            Self::Private(lanes) => Some(lanes),
            Self::Static { .. } => None,
        }
    }
}

impl PrivateJoin {
    /// Refuses fewer than two sources, a one-level private source or one on
    /// another domain than the tail, a clear source other than one static
    /// entrance ([`Schedule::static_entrance`]) of at least 5 variables, a fold
    /// count of zero or other than the sites' rounds, and a tail with a bridge
    /// site or whose level 0 is not the least power of two of main rows over
    /// the sources' messages with their extra rows as carry.
    pub fn new(
        sources: Vec<Schedule>,
        sites: JoinSites,
        tail: Schedule,
    ) -> Result<Self, WhirError> {
        let invalid = WhirError::InvalidSchedule { level: 0 };
        let lanes = tail.private_level(0)?.ok_or(invalid.clone())?;
        let main = lanes.main();
        let (mut at, mut extra) = (0usize, main);
        let (mut slots, mut entering) = (Vec::with_capacity(sources.len()), Vec::new());
        for source in &sources {
            let Some(first) = source.levels().first() else {
                return Err(invalid);
            };
            let statics =
                Schedule::static_entrance(source.mu(), first.k, first.queries, first.grind_bits);
            let source_lanes = match source.private_level(0)? {
                Some(lanes) if source.levels().len() > 1 && source.domain() == tail.domain() => {
                    SourceLanes::Private(lanes)
                }
                None if source.mu() >= 5 && statics.ok().as_ref() == Some(source) => {
                    SourceLanes::Static {
                        k: first.k,
                        c: first.c,
                    }
                }
                _ => return Err(invalid),
            };
            if first.k != sites.rounds.len() {
                return Err(invalid);
            }
            let message = source_lanes.coefficients() - source_lanes.extra();
            slots.push(Slots {
                message,
                main: at,
                extra,
            });
            entering.push(source_lanes);
            at = at.checked_add(message).ok_or(invalid.clone())?;
            extra = extra
                .checked_add(source_lanes.extra())
                .ok_or(invalid.clone())?;
        }
        let exact = at.checked_next_power_of_two() == Some(main) && extra - main == lanes.carry();
        let bridged = tail.parameters().bridge_grind_bits.is_some();
        let statics = entering.iter().filter(|lanes| lanes.private().is_none());
        if sources.len() < 2 || sites.rounds.is_empty() || !exact || bridged || statics.count() > 1
        {
            return Err(invalid);
        }
        Ok(Self {
            sources,
            lanes: entering,
            slots,
            sites,
            tail,
        })
    }

    /// Each source's level-0 lanes, in source order.
    pub fn lanes(&self) -> &[SourceLanes] {
        &self.lanes
    }

    /// The mask claims of the entrance, one per private source.
    pub fn masks(&self) -> usize {
        self.lanes.iter().filter_map(SourceLanes::private).count()
    }

    pub fn sources(&self) -> &[Schedule] {
        &self.sources
    }

    /// Each source's level 0, which [`Self::new`] requires.
    pub fn entrances(&self) -> impl Iterator<Item = &Level> {
        self.sources
            .iter()
            .filter_map(|source| source.levels().first())
    }

    /// Each source's [`Slots`], in source order.
    pub fn slots(&self) -> &[Slots] {
        &self.slots
    }

    pub fn sites(&self) -> &JoinSites {
        &self.sites
    }

    pub fn tail(&self) -> &Schedule {
        &self.tail
    }
}

/// The rows of one private lane: the `K` main rows, `carry` fields spread
/// over the `A_used` rows from row `K`, `p` mask rows at `M` and `r` seed rows
/// at `B`, so the lane holds `D = B + r` coefficients.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LaneRows {
    pub a_used: usize,
    pub m: usize,
    pub p: usize,
    pub b: usize,
    pub r: usize,
    /// `D`.
    pub coefficients: usize,
}

impl LaneRows {
    /// The layout law of `2^k` lanes of `2^c` main rows with `q` position
    /// draws: `A_used = ⌈(carry + 2)/l⌉`, `r = up(q + [last] + k,
    /// pow2ceil(k))`, and the mask block and seed start of an ordinary or a
    /// last level. `None` when an extent overflows.
    pub fn new(k: usize, c: usize, carry: usize, q: usize, last: bool) -> Option<Self> {
        let l = 1usize.checked_shl(u32::try_from(k).ok()?)?;
        let a_used = carry.checked_add(2)?.div_ceil(l);
        let main = 1usize
            .checked_shl(u32::try_from(c).ok()?)?
            .checked_add(a_used)?;
        let r = q
            .checked_add(usize::from(last))?
            .checked_add(k)?
            .checked_next_multiple_of(k.checked_next_power_of_two()?)?;
        let rk = r.checked_add(k)?;
        let (m, p, b) = if last {
            let h = rk
                .max(k.checked_add(2)?.checked_mul(4)?)
                .checked_next_power_of_two()?;
            let b = main.checked_add(h / 2)?.checked_next_multiple_of(h)?;
            (b.checked_sub(h / 2)?, h / 2, b)
        } else {
            let p = k
                .checked_add(1)?
                .checked_mul(2)?
                .checked_next_power_of_two()?;
            let m = main.checked_next_multiple_of(p.checked_mul(2)?)?;
            let b = m
                .checked_add(p)?
                .checked_next_multiple_of(rk.checked_next_power_of_two()?)?;
            (m, p, b)
        };
        Some(Self {
            a_used,
            m,
            p,
            b,
            r,
            coefficients: b.checked_add(r)?,
        })
    }
}

/// `μ` of the version-1 private single trace of `2^log_rows` committed rows: the
/// `t_enc + 1` variables of the cutoff `t_enc = max(log_rows, 16)` (`specs/zk-whir.md`,
/// "Version 1 trace cutoff"). A trace of `2^log_T` cycles on `2^s` sheets has
/// `log_rows = log_T + s`.
pub const fn private_trace_mu(log_rows: u32) -> u32 {
    if log_rows > 16 {
        log_rows + 1
    } else {
        17
    }
}

/// The most committed sheets, as a power of two, that a private trace row prices beyond
/// the one-sheet rows.
pub const PRICED_LOG_SHEETS: u32 = 1;

/// The sheets, as a power of two, of the private trace rows that a Single at `log_T` whose
/// placement takes `2^log_sheets` committed sheets opens (`specs/zk-whir.md`, "Committed
/// sheets"): the one-sheet row while its level 0 holds the `2^(log_T + log_sheets + 1)`
/// cells of the committed trace, else the row of `log_sheets` up to [`PRICED_LOG_SHEETS`].
pub fn private_trace_sheets(log_T: u32, log_sheets: u32) -> Option<u32> {
    let log_rows = log_T.checked_add(log_sheets)?;
    if private_trace_mu(log_rows) == private_trace_mu(log_T) {
        Some(0)
    } else {
        (log_sheets <= PRICED_LOG_SHEETS).then_some(log_sheets)
    }
}

/// The pads and intermediate slots `G + I` of the public RV64I front's plan at `log_T`
/// and the given bytecode and RAM exponents, or `None` when no chunk layout admits the
/// pair (`specs/zk-whir.md`, "Ordinary layout").
pub fn front_pads(log_T: u32, log_K_bytecode: usize, log_K_ram: usize) -> Option<u64> {
    let (d_bytecode, d_ram) = chunk_counts(log_K_bytecode, log_K_ram)?;
    let wide = |x: usize| u64::try_from(x).ok();
    let (b, a) = (wide(log_K_bytecode)?, wide(log_K_ram)?);
    let (d_b, d_a) = (wide(d_bytecode)?, wide(d_ram)?);
    let degree = 3.max(d_b + 1).max(d_a + 1);
    let pads = (18 + degree) * u64::from(log_T) + 3 * a + 5 * b + 414;
    let chains = b.saturating_sub(2) + 5 * d_b.saturating_sub(2) + 2 * d_a.saturating_sub(2);
    Some(pads + 17 + chains + b.saturating_sub(1) + u64::from(d_b >= 2))
}

/// The pads that a committed program's front adds to [`front_pads`] with `2^m` image words
/// and `d_bc` bytecode chunks (`specs/zk-whir.md`, "Ordinary layout"): the bytecode face's
/// 256 columns; the image batch's input claim, 256 columns and `2m` round fields; the
/// lookup's private `H(r)` with the product it adds to the `E(h, r)` chain; and, when
/// `d_bc ≥ 2`, a product of the chunk product of `reduce.cycles` with each of the four
/// bytecode folds that only a committed program keeps private. It is an upper bound, exact
/// when the bytecode has `n_bc ≥ 2` variables: below that the lookup adds no product, and
/// the row prices at the maximum.
pub fn committed_pads(m: usize, d_bc: usize) -> Option<u64> {
    let m = u64::try_from(m).ok()?;
    Some(515 + 2 * m + 4 * u64::from(d_bc >= 2))
}

/// `A_t`, the crossing records that a private trace row at `log_T` prices:
/// `2^(log_T − 4)`, and at least the least power of two that admits one record
/// per crossing class (`specs/zk-whir.md`, "Ordinary layout").
pub fn classes_allowance(log_T: u32) -> Option<u64> {
    let floor = u64::try_from(RecordType::STRADDLE_CLASSES).ok()?;
    let allowance = 1u64.checked_shl(log_T.saturating_sub(4))?;
    Some(allowance.max(floor.checked_next_power_of_two()?))
}

/// The most pads that the reserved crossing classes of a private front at `log_T` add:
/// the [`records::pads`] of the records host over the [`classes_allowance`] `A`, and the growth of the family
/// stages with both straddle kinds present. The straddle pointer has `d_c = ceil(log_T / 4)`
/// cycle digits and `d_b = ceil(log_K_ram / 4)` base digits, and its table takes at most
/// `r = log₂ A + 1` rounds, in which the bytecode batch rises from degree 2 to
/// `d_c + d_b + 2`, and two more fields for each of those rounds beyond the bytecode's
/// `log_K_bytecode ≥ 1` rounds, and [`ACTIVITY_PADS`] (`specs/zk-whir.md`, "Ordinary layout").
pub fn crossing_pads(log_T: u32) -> Option<u64> {
    let t = u64::from(log_T);
    let host = u64::try_from(records::pads(usize::try_from(log_T).ok()?, 0)?).ok()?;
    let r = u64::from(classes_allowance(log_T)?.ilog2()) + 1;
    let digits = t.div_ceil(4) + u64::try_from(MAX_LOG_K_RAM.div_ceil(4)).ok()?;
    let stages = 13 * t.div_ceil(4) + 146 + t + digits * r + 2 * (r - 1);
    Some(host + stages + ACTIVITY_PADS)
}

/// The pads that the straddle family hosts add when they read the records host's private
/// activity in place of their public tiles, with both straddle kinds present.
pub const ACTIVITY_PADS: u64 = 11;

/// The most pads that the Keccak classes of a private front at `log_T` add to the
/// [`crossing_pads`] (`specs/zk-whir.md`, "Ordinary layout"): the records host's flag lanes,
/// the GKR proof of a batch of at most [`classes_allowance`] permutations, at least
/// `Shape::MIN_LOG_INSTANCES`, and `1100 + 16 log_T` for the other Keccak stages of both
/// partitions (the bytecode batch, output lanes, splits and router sends, with their slots
/// and residual cells, and a second committed sheet's `open.columns`). That last term bounds
/// the counted plans of public fronts up to `log_T = 28` and bytecode exponent 24, with Keccak
/// classes alone or beside every crossing class and full Zbc and Xgf128 classes, by at least
/// 130 cells.
pub fn keccak_pads(log_T: u32) -> Option<u64> {
    let t = usize::try_from(log_T).ok()?;
    let flags = records::pads(t, records::flag_width(true))? - records::pads(t, 0)?;
    let instances = usize::try_from(classes_allowance(log_T)?.ilog2()).ok()?;
    let shape = Shape::new(
        instances.max(Shape::MIN_LOG_INSTANCES),
        KeccakRecordShape::GKR_DEPTH,
    );
    let gkr = u64::try_from(flags + shape.ok()?.proof_len()).ok()?;
    gkr.checked_add(1100 + 16 * u64::from(log_T))
}

/// The first bit of the Classes range in the shape stream of a public Single:
/// after the endpoint `f, h` of `64 + n_bc` bits and the halt-stall column `p`
/// of `2^log_T` bits (`specs/zk-whir.md`, "Ordinary layout").
pub fn classes_start(log_T: u32, n_bc: usize) -> Option<u64> {
    1u64.checked_shl(log_T)?
        .checked_add(64)?
        .checked_add(u64::try_from(n_bc).ok()?)
}

/// The cells priced for an advised genesis of capacity `capacity` bytes, `2^a`, at level 0
/// (`specs/zk-hidden-shape.md`, "Private halt and advice"), `A/128 + 6a + 251`. The genesis
/// uses the `A / 128` cells of the prefix `z`, the advice host's `a` rounds of 3 fields and
/// its 3 exit lanes, and the advice reduction's claim, 256 columns and `max(5, a − 3)`
/// rounds of 2 fields: 346 of the 355 cells at the 4 KiB cap.
pub fn advice_cells(capacity: u64) -> Option<u64> {
    let a = u64::from(capacity.checked_ilog2()?);
    Some(capacity / 128 + 6 * a + 251)
}

/// `W`, the shape bits of a public Single without advice: the Classes range
/// of `1 + log_T` columns of [`classes_allowance`] bits after [`classes_start`].
/// The reserved crossing classes fill a prefix of each column. A BitZ front's
/// integer pad bits `J_bits` follow these bits separately and are not counted here;
/// the BitZ rows price them with [`bitz_pad_bits`].
pub fn single_shape_bits(log_T: u32, n_bc: usize) -> Option<u64> {
    let classes = classes_allowance(log_T)?.checked_mul(u64::from(log_T) + 1)?;
    classes_start(log_T, n_bc)?.checked_add(classes)
}

/// The public fields a version-1 private single of a public program carries at level 0:
/// the shape cells of its `shape_bits` shape bits, the [`front_pads`] at the largest
/// bytecode and RAM exponents that descriptor validation admits, the [`crossing_pads`], an
/// assumed allowance of 70 residual cells and the 129 bridge fields (`specs/zk-whir.md`,
/// "Ordinary layout"). A smaller program or front zero-fills the pads it does not use.
pub fn private_carry(log_T: u32, shape_bits: u64) -> Option<u64> {
    let pads = front_pads(log_T, MAX_LOG_K_BYTECODE, MAX_LOG_K_RAM)? + crossing_pads(log_T)?;
    shape_bits.div_ceil(128).checked_add(pads + 70 + 129)
}

/// The private trace rows a carry prices: those of a public program; those of a committed
/// program, which also carry the [`committed_pads`] at the largest admitted image; the
/// advised rows of a committed single with advice, which carry the [`advice_cells`] at
/// [`PRICED_ADVICE_BYTES`] as well; or the rows of either program kind under an M or
/// Xbigint configuration, whose BitZ front also stores [`bitz_pad_bits`] in its shape stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum CarryMode {
    Public,
    Committed,
    Advised,
    BitzPublic,
    BitzCommitted,
}

impl CarryMode {
    pub const ALL: [CarryMode; 5] = [
        CarryMode::Public,
        CarryMode::Committed,
        CarryMode::Advised,
        CarryMode::BitzPublic,
        CarryMode::BitzCommitted,
    ];

    pub fn name(self) -> &'static str {
        match self {
            CarryMode::Public => "public",
            CarryMode::Committed => "committed",
            CarryMode::Advised => "advised",
            CarryMode::BitzPublic => "bitz_public",
            CarryMode::BitzCommitted => "bitz_committed",
        }
    }
}

/// The pricing allowance for the integer pad bits `J_bits = L(b + 136)` that a BitZ front at
/// `log_T` stores after its shape bits (`specs/zk-bitz.md`, "Integer pads"): the pads of
/// `2^(log_T + 5)` records, [`RESIDUAL_SLOTS`] equations and the largest `log_N` at the least
/// split row exponent. It is not attained: admission caps the records of all classes at
/// `2^log_T`, a class has at most four equations and no selected pad chain has `r_max < 9`,
/// so an admitted front has `J_bits <= (2 log_T + 95) 255`.
pub fn bitz_pad_bits(log_T: u32) -> Option<u64> {
    let classes = IntegerClass::COUNT
        .checked_next_power_of_two()?
        .trailing_zeros();
    let records = usize::try_from(log_T.checked_add(classes)?).ok()?;
    let log_N = usize::from(BitzVersion::DEFAULT.log_n_max);
    let pads = IntegerPads::new(records, RESIDUAL_SLOTS, log_N, NONTERMINAL_R_MIN);
    pads.ok().map(|pads| pads.bits())
}

/// [`private_carry`] at the [`single_shape_bits`] of a public RV64I trace with bytecode
/// exponent [`PRICED_BYTECODE_EXPONENT`], and on a BitZ row the [`bitz_pad_bits`] after
/// them, plus the committed and advice cells of `mode` and, on a row of a configuration with
/// Xkeccak, the [`keccak_pads`].
pub fn private_trace_carry(log_T: u32, mode: CarryMode, keccak: bool) -> Option<u64> {
    let mut shape_bits = single_shape_bits(log_T, PRICED_BYTECODE_EXPONENT)?;
    if matches!(mode, CarryMode::BitzPublic | CarryMode::BitzCommitted) {
        shape_bits = shape_bits.checked_add(bitz_pad_bits(log_T)?)?;
    }
    let carry = private_carry(log_T, shape_bits)?;
    let carry = if keccak {
        carry.checked_add(keccak_pads(log_T)?)?
    } else {
        carry
    };
    let (d_bc, _) = chunk_counts(MAX_LOG_K_BYTECODE, MAX_LOG_K_RAM)?;
    let committed = committed_pads(StaticGeometry::MAX_LOG_IMAGE_WORDS, d_bc)?;
    match mode {
        CarryMode::Public | CarryMode::BitzPublic => Some(carry),
        CarryMode::Committed | CarryMode::BitzCommitted => carry.checked_add(committed),
        CarryMode::Advised => carry.checked_add(committed + advice_cells(PRICED_ADVICE_BYTES)?),
    }
}

/// `pow2ceil(D)`: the span a transform zero-extends a lane of `D`
/// coefficients to, or `None` when it overflows.
pub fn transform_span(coefficients: usize) -> Option<usize> {
    coefficients.checked_next_power_of_two()
}

/// Whether the sampled flat indices `t < N = l·K + carry` fit the sample
/// evaluator's 33 variables.
pub fn prefix_fits(k: usize, c: usize, carry: usize) -> bool {
    sampled_prefix(k, c, carry).is_some()
}

/// `N = l·K + carry` of a level whose samples weigh the flat coefficients
/// `t < N`, at most `2^33`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SamplePrefix(u64);

impl SamplePrefix {
    /// `N`.
    pub fn get(self) -> u64 {
        self.0
    }
}

/// `N = l·K + carry` when it fits the sample evaluator's 33 variables.
fn sampled_prefix(k: usize, c: usize, carry: usize) -> Option<SamplePrefix> {
    let sampled = k
        .checked_add(c)
        .and_then(|bits| u32::try_from(bits).ok())
        .and_then(|bits| 1u64.checked_shl(bits))?;
    sampled
        .checked_add(u64::try_from(carry).ok()?)
        .filter(|&prefix| prefix <= 1 << 33)
        .map(SamplePrefix)
}

/// One private level's code: `l = 2^k` lanes of `D` coefficients each, of
/// which the first `K = 2^c` are the message, evaluated at the `n = 2^d`
/// points of the shifted domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LaneDimensions {
    message: usize,
    carry: usize,
    prefix: SamplePrefix,
    rows: LaneRows,
    values: usize,
    span_log: usize,
    mask: MaskWeight,
}

impl LaneDimensions {
    /// Every level's dimensions under a level-0 `carry`, each later level
    /// carrying the previous level's `E`, after the layout checks. Level 0
    /// keeps the initial lane cap, and each later level continues the chain
    /// `c_i + k_i = c_(i−1)` and shrinks.
    pub(crate) fn private(levels: &[Level], carry: usize) -> Result<Vec<Self>, WhirError> {
        let mut out = try_vec(WhirPart::Levels, levels.len())?;
        Self::chain(levels, carry, |lanes| out.push(lanes))?;
        Ok(out)
    }

    /// Level `i`'s dimensions in [`Self::private`]'s checked chain, without
    /// allocating.
    pub(crate) fn private_level(
        levels: &[Level],
        carry: usize,
        i: usize,
    ) -> Result<Self, WhirError> {
        let mut found = None;
        let mut j = 0;
        Self::chain(levels, carry, |lanes| {
            if j == i {
                found = Some(lanes);
            }
            j += 1;
        })?;
        found.ok_or(WhirError::InvalidSchedule { level: i })
    }

    /// Visits every level's dimensions in order after its layout checks.
    fn chain(levels: &[Level], carry: usize, mut visit: impl FnMut(Self)) -> Result<(), WhirError> {
        if levels.is_empty() {
            return Err(WhirError::InvalidSchedule { level: 0 });
        }
        let mut carry = carry;
        let mut previous: Option<&Level> = None;
        for (i, level) in levels.iter().enumerate() {
            let follows = previous.map_or(level.initial_lanes().is_ok(), |prev| {
                shrinks((prev.d, prev.k), (level.d, level.k))
                    && level.c.checked_add(level.k) == Some(prev.c)
            });
            let lanes = follows
                .then(|| Self::laid_out(level, carry, i + 1 == levels.len()))
                .flatten()
                .ok_or(WhirError::InvalidSchedule { level: i })?;
            carry = lanes.extra();
            previous = Some(level);
            visit(lanes);
        }
        Ok(())
    }

    /// The level's [`LaneRows`] when it folds `3 ≤ k ≤ min(8, K)` variables
    /// with `c ≥ 2` at a Johnson level, samples `0 < Q < n` positions, and
    /// `D + k < n`, with `pow2ceil(k)` dividing `D` and the prefix bound
    /// ([`prefix_fits`]). `D < n` makes the transform span fit `n`.
    fn laid_out(level: &Level, carry: usize, last: bool) -> Option<Self> {
        let (k, c, d) = (level.k, level.c, level.d);
        let Queries::Count(q) = level.queries else {
            return None;
        };
        let rows = LaneRows::new(k, c, carry, usize::try_from(q).ok()?, last)?;
        let coefficients = rows.coefficients;
        let n = u32::try_from(d).ok().and_then(|d| 1u64.checked_shl(d))?;
        let fits = (3..=8).contains(&k)
            && c >= 2
            && k <= 1 << c.min(3)
            && level.kind == LevelKind::Johnson
            && 0 < q
            && u64::from(q) < n
            && d <= 32
            && u64::try_from(coefficients).is_ok_and(|len| len.saturating_add(k as u64) < n)
            && coefficients.is_multiple_of(k.next_power_of_two());
        fits.then_some(Self {
            message: 1usize.checked_shl(u32::try_from(c).ok()?)?,
            carry,
            prefix: sampled_prefix(k, c, carry)?,
            rows,
            values: 1usize
                .checked_shl(u32::try_from(k).ok()?)?
                .checked_mul(coefficients)?,
            span_log: transform_span(coefficients)?.ilog2() as usize,
            mask: MaskWeight::new(k, rows.m, rows.p, last)?,
        })
    }

    /// `l·K`, the flat coefficients before the carry.
    pub fn main(&self) -> usize {
        self.values / self.rows.coefficients * self.message
    }

    /// The public fields after the main rows: level 0's carry, then the
    /// previous level's `E`.
    pub fn carry(&self) -> usize {
        self.carry
    }

    /// `N = l·K + carry`: the flat coefficients the level's samples weigh.
    pub fn prefix(&self) -> SamplePrefix {
        self.prefix
    }

    /// `D`.
    pub fn coefficients(&self) -> usize {
        self.rows.coefficients
    }

    /// The level's row layout.
    pub fn rows(&self) -> LaneRows {
        self.rows
    }

    /// `l·D`, the level's coefficients over all its lanes.
    pub fn values(&self) -> usize {
        self.values
    }

    /// `E = D − K`, the coefficients past the message in each lane.
    pub fn extra(&self) -> usize {
        self.coefficients().saturating_sub(self.message)
    }

    /// The weight `ω` of the level's mask claim.
    pub fn mask(&self) -> &MaskWeight {
        &self.mask
    }

    /// `log2 pow2ceil(D)`, the transform span of the level's lanes.
    pub fn transform_log(&self) -> usize {
        self.span_log
    }
}
