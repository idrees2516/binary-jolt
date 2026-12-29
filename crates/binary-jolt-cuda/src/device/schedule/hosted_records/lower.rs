//! Lowers a hosted record descriptor into the device image: one leaf per
//! distinct compact table and bind order, every leaf's fold levels, the column
//! views of each round, the flattened product terms and each round's folds.

use std::collections::BTreeMap;
use std::ops::Range;

use binary_jolt_kernels::link::{
    FusedRecordSpec, RecordColumnSpec, RecordColumnView, RecordKernel, RecordProductNode,
    SharedLevelStorage, SharedLevelView,
};
use binary_jolt_kernels::round::ProductNodeView;
use binary_jolt_prover::stages::hosted::device::{
    BigintRecordSpec, BigintRecordTerminal, BinaryRecordSpec, BridgeCertificateSpec,
    HostedDeviceSpec, KeccakLinkSpec,
};
use binary_jolt_verifier::points::equality_table;
use binary_jolt_verifier::stages::hosted::gf;
use jolt_field::F128;
use jolt_sumcheck::ProveRounds;
use jolt_transcript::ClearDomain;
use rayon::prelude::*;

use super::{HostedRecordError, GROUP, INDICATOR_BLOCKS, MAX_BLOCKS};

const ZERO: F128 = F128::from_raw(0);
const PAR_COPY_FIELDS: usize = 32_768;
/// The widest round message a device round writes, in coefficients.
pub const MAX_WIDTH: usize = 16;
/// Tensor factors per column, after flattening nested tensors.
const MAX_FACTORS: usize = 4;
/// Variables a round may bind; the indicator kernel reads one draw per variable.
pub const MAX_ROUNDS: usize = 32;
pub(super) const NONE: u32 = u32::MAX;
/// Values an indexed prefix's lookup may hold: one per index byte.
pub(super) const MAX_LOOKUP: usize = 256;
/// `HostedLevel` in `cuda/device/hosted_records.cu`.
pub(super) const LEVEL_WORDS: usize = 8;
/// `HostedView` in `cuda/device/hosted_records.cu`.
pub(super) const VIEW_WORDS: usize = 4 + 2 * MAX_FACTORS;
pub(super) const TERM_WORDS: usize = 4;
pub(super) const JOB_WORDS: usize = 4;

const _: () = assert!(MAX_ROUNDS == 32 && MAX_FACTORS == 4 && VIEW_WORDS == 12);
const _: () = assert!(MAX_WIDTH == 16 && LEVEL_WORDS == 8 && GROUP == 8);

/// Which table a level's fields live in.
#[derive(Clone, Copy)]
enum Store {
    Inputs = 0,
    Levels = 1,
}

/// A leaf level: a prefix, then a power-of-two periodic tail. A level-0
/// indexed prefix reads `lookup + byte[indices + row]` instead.
#[derive(Clone, Copy)]
struct Level {
    store: Store,
    prefix: u32,
    len: u32,
    period: u32,
    period_len: u32,
    indexed: Option<(u32, u32)>,
}

impl Level {
    fn words(self) -> [u32; LEVEL_WORDS] {
        let (lookup, indices) = self.indexed.unwrap_or((NONE, NONE));
        [
            self.store as u32,
            self.prefix,
            self.len,
            self.period,
            self.period_len - 1,
            lookup,
            indices,
            0,
        ]
    }
}

/// Arena field counts `[inputs, meta, levels, scratch]` for one lowered
/// hosted record member.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecordCaps {
    pub inputs: usize,
    pub meta: usize,
    pub levels: usize,
    pub scratch: usize,
}

impl RecordCaps {
    pub fn fits(self, actual: Self) -> bool {
        actual.inputs <= self.inputs
            && actual.meta <= self.meta
            && actual.levels <= self.levels
            && actual.scratch <= self.scratch
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LeafShape {
    pub binds: usize,
    pub prefix: usize,
    pub period: usize,
    pub lookup: usize,
    pub index_bytes: usize,
}

impl LeafShape {
    pub(crate) const fn dense(binds: usize, prefix: usize) -> Self {
        Self {
            binds,
            prefix,
            period: 1,
            lookup: 0,
            index_bytes: 0,
        }
    }
}

/// Terminal output sizing for [`MemberShape::caps`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OutputShape {
    Columns(usize),
    Indicators { count: usize, words: usize },
}

/// Lowering inputs of one hosted record member, sufficient to derive its exact
/// arena field counts without materializing field values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MemberShape {
    pub rounds: usize,
    pub leaves: Vec<LeafShape>,
    pub columns: usize,
    pub terms: usize,
    pub term_factors: usize,
    pub outputs: OutputShape,
}

fn next_fold_step(len: usize, period_len: usize) -> (usize, usize) {
    (len.div_ceil(2), (period_len / 2).max(1))
}

fn scratch_fields(indicators: usize) -> Result<usize, HostedRecordError> {
    let partials = indicators
        .div_ceil(GROUP)
        .checked_mul(GROUP * INDICATOR_BLOCKS)
        .ok_or(HostedRecordError::Shape("the indicator partials overflow"))?;
    Ok((MAX_BLOCKS * MAX_WIDTH).max(partials))
}

/// Disjoint low-first coordinate ranges factoring a binary record equality
/// table into at most `MAX_FACTORS` chunks.
pub(super) fn binary_equality_chunks(rounds: usize) -> impl ExactSizeIterator<Item = Range<usize>> {
    let chunk_bits = MAX_ROUNDS.div_ceil(MAX_FACTORS);
    (0..rounds)
        .step_by(chunk_bits)
        .map(move |low| low..(low + chunk_bits).min(rounds))
}

impl MemberShape {
    pub(crate) fn caps(&self) -> Result<RecordCaps, HostedRecordError> {
        if self.rounds > MAX_ROUNDS {
            return Err(HostedRecordError::Shape("hosted record exceeds 32 rounds"));
        }
        let ovf = || HostedRecordError::Shape("an offset exceeds u32");
        let add = |a: usize, b: usize| a.checked_add(b).ok_or_else(ovf);
        let mul = |a: usize, b: usize| a.checked_mul(b).ok_or_else(ovf);
        let (mut inputs, mut levels, mut total_levels, mut total_binds, mut index_bytes) =
            (self.terms, 0, 0, 0, 0);
        for leaf in &self.leaves {
            inputs = add(add(add(inputs, leaf.prefix)?, leaf.period)?, leaf.lookup)?;
            let (mut len, mut period_len) = (leaf.prefix.max(leaf.index_bytes), leaf.period);
            for _ in 0..leaf.binds {
                (len, period_len) = next_fold_step(len, period_len);
                levels = add(add(levels, len)?, period_len)?;
            }
            total_levels = add(add(total_levels, 1)?, leaf.binds)?;
            total_binds = add(total_binds, leaf.binds)?;
            index_bytes = add(index_bytes, leaf.index_bytes)?;
        }
        let mut meta_words = mul(total_levels, LEVEL_WORDS)?;
        meta_words = add(
            meta_words,
            mul(mul(self.rounds + 1, self.columns)?, VIEW_WORDS)?,
        )?;
        meta_words = add(
            meta_words,
            add(mul(self.terms, TERM_WORDS)?, self.term_factors)?,
        )?;
        if self.rounds > 0 {
            meta_words = meta_words
                .checked_next_multiple_of(JOB_WORDS)
                .ok_or_else(ovf)?;
            meta_words = add(meta_words, mul(total_binds, JOB_WORDS)?)?;
        }
        meta_words = meta_words.checked_next_multiple_of(2).ok_or_else(ovf)?;
        let (output_words, indicators) = match self.outputs {
            OutputShape::Columns(count) => (count, 0),
            OutputShape::Indicators { count, words } => {
                let records = 1_usize.checked_shl(self.rounds as u32).ok_or_else(ovf)?;
                (mul(mul(words, records)?, 2)?, count)
            }
        };
        let before_bytes = add(meta_words, output_words)?;
        check_span(before_bytes, index_bytes)?;
        let _ = offset(inputs)?;
        let _ = offset(levels)?;
        let meta = add(before_bytes, index_bytes.div_ceil(4))?.div_ceil(4);
        Ok(RecordCaps {
            inputs: inputs.max(1),
            meta: meta.max(1),
            levels: levels.max(1),
            scratch: scratch_fields(indicators)?,
        })
    }
}

/// A distinct table bound in a fixed order: level `k` follows its `k`-th bind.
struct Leaf {
    binds: Vec<usize>,
    levels: Vec<usize>,
    shape: LeafShape,
}

struct Factor {
    leaf: usize,
    bits: usize,
}

struct Column {
    varies: u64,
    factors: Vec<Factor>,
}

/// A flattened product term: its coefficient and column factors.
struct Term {
    coefficient: F128,
    factors: Vec<usize>,
}

/// The fields a terminal computed absorb writes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordOutputs {
    /// Endpoint values of these columns, in wire order.
    Columns(Vec<u32>),
    /// The indicator bank's multilinear extensions at the member point.
    Indicators { count: usize, words: usize },
}

impl RecordOutputs {
    pub fn len(&self) -> usize {
        match self {
            Self::Columns(columns) => columns.len(),
            Self::Indicators { count, .. } => *count,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// The folds bound by one challenge: a range of fold jobs. The fold launch
/// strides its grid rows over the jobs, so the count has no grid limit.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Jobs {
    /// Word offset of the first job in the metadata.
    pub(super) at: u32,
    pub(super) count: u32,
    /// The most fields any one job writes.
    pub(super) widest: u32,
}

enum InputSpan<'a> {
    Slice(&'a [F128]),
    Owned(Vec<F128>),
    Scalar(F128),
}

impl InputSpan<'_> {
    fn as_slice(&self) -> &[F128] {
        match self {
            Self::Slice(slice) => slice,
            Self::Owned(vec) => vec,
            Self::Scalar(value) => std::slice::from_ref(value),
        }
    }
}

#[derive(Default)]
pub(super) struct InputSlices<'a> {
    spans: Vec<(usize, InputSpan<'a>)>,
    len: usize,
}

impl<'a> InputSlices<'a> {
    fn push(&mut self, span: InputSpan<'a>) {
        let len = span.as_slice().len();
        if len != 0 {
            self.spans.push((self.len, span));
            self.len += len;
        }
    }

    pub(super) fn len(&self) -> usize {
        self.len
    }

    pub(super) fn copy_into(&self, first: usize, dst: &mut [F128]) {
        if dst.len() <= PAR_COPY_FIELDS {
            self.copy_range(first, dst);
        } else {
            dst.par_chunks_mut(PAR_COPY_FIELDS)
                .enumerate()
                .for_each(|(chunk, out)| self.copy_range(first + chunk * PAR_COPY_FIELDS, out));
        }
    }

    fn copy_range(&self, first: usize, mut dst: &mut [F128]) {
        if dst.is_empty() {
            return;
        }
        let mut idx = self.spans.partition_point(|&(start, _)| start <= first) - 1;
        let mut pos = first;
        while !dst.is_empty() {
            let (start, span) = &self.spans[idx];
            let src = span.as_slice();
            let off = pos - start;
            let take = (src.len() - off).min(dst.len());
            let (head, tail) = dst.split_at_mut(take);
            head.copy_from_slice(&src[off..off + take]);
            dst = tail;
            pos += take;
            idx += 1;
        }
    }

    pub(super) fn materialize(&self) -> Vec<F128> {
        let mut out = vec![ZERO; self.len];
        self.copy_into(0, &mut out);
        out
    }
}

/// The device image of one hosted record member. The word offsets address
/// [`Self::meta`], four little-endian `u32` words per field. Lowering checks
/// that the whole metadata in words, the end of any index bytes in byte units
/// and the uploaded fields stay addressable by the kernels' `u32` offsets.
#[derive(Debug)]
pub struct RecordImage {
    pub(super) rounds: usize,
    pub(super) degrees: Vec<usize>,
    pub(super) singleton_claim: Option<F128>,
    /// Coefficients each round message has before padding to its degree.
    pub(super) width: usize,
    pub(super) inputs: Vec<F128>,
    pub(super) inputs_len: usize,
    pub(super) meta: Vec<F128>,
    pub(super) levels: usize,
    pub(super) scratch: usize,
    pub(super) level_at: u32,
    /// Column views per round, then the endpoint views.
    pub(super) views: Vec<u32>,
    pub(super) terms_at: u32,
    pub(super) terms: u32,
    /// The folds each round's challenge performs.
    pub(super) jobs: Vec<Jobs>,
    pub(super) outputs: RecordOutputs,
    /// Word offset of the output columns or of the indicator bank.
    pub(super) outputs_at: u32,
}

impl RecordImage {
    pub(crate) fn outer_product_caps(
        rounds: usize,
        capacity: usize,
    ) -> Result<RecordCaps, HostedRecordError> {
        if rounds > MAX_ROUNDS || capacity > 1_usize << rounds {
            return Err(HostedRecordError::Shape("outer product capacity"));
        }
        let mut leaves: Vec<_> = binary_equality_chunks(rounds)
            .map(|range| LeafShape::dense(range.len(), 1_usize << range.len()))
            .collect();
        leaves.resize(leaves.len() + 4, LeafShape::dense(rounds, capacity));
        MemberShape {
            rounds,
            leaves,
            columns: 5,
            terms: 3,
            term_factors: 7,
            outputs: OutputShape::Columns(4),
        }
        .caps()
    }

    pub(crate) fn outer_product(
        tau: &[F128],
        rows: &[[F128; 4]],
    ) -> Result<Self, HostedRecordError> {
        let rounds = tau.len();
        if rounds > MAX_ROUNDS || rows.len() > 1_usize << rounds {
            return Err(HostedRecordError::Shape("outer product domain"));
        }
        let mut builder = Builder::new(rounds, None);
        builder.domain(rounds, |_| {
            let [a, b, p, h] = rows.first().copied().unwrap_or_default();
            Ok(a * b + p + h)
        })?;
        builder.equality(tau)?;
        for column in 0..4 {
            let prefix = rows.iter().map(|row| row[column]).collect();
            builder.full_span(column, InputSpan::Owned(prefix), ZERO)?;
        }
        for factors in [vec![0, 1, 2], vec![0, 3], vec![0, 4]] {
            builder.term(F128::from_raw(1), factors)?;
        }
        let (mut image, inputs) = builder.finish_parts(
            &gf::degrees(rounds),
            RecordOutputs::Columns(vec![1, 2, 3, 4]),
        )?;
        image.inputs = inputs.materialize();
        Ok(image)
    }

    pub fn lower(
        spec: &HostedDeviceSpec<'_>,
        degrees: &[usize],
    ) -> Result<Self, HostedRecordError> {
        Self::lower_strict(spec, degrees)
    }

    pub(crate) fn lower_strict(
        spec: &HostedDeviceSpec<'_>,
        degrees: &[usize],
    ) -> Result<Self, HostedRecordError> {
        Self::lower_with_inputs(
            spec,
            degrees,
            |e| e,
            |mut image, inputs| {
                image.inputs = inputs.materialize();
                Ok(image)
            },
        )
    }

    /// Lowers a hosted member while keeping dense leaf inputs borrowed until `consume`
    /// stages or materializes them.
    pub(super) fn lower_with_inputs<T, E>(
        spec: &HostedDeviceSpec<'_>,
        degrees: &[usize],
        mut map_err: impl FnMut(HostedRecordError) -> E,
        consume: impl FnOnce(Self, &InputSlices<'_>) -> Result<T, E>,
    ) -> Result<T, E> {
        let rounds = degrees.len();
        if rounds > MAX_ROUNDS {
            return Err(map_err(HostedRecordError::Shape(
                "hosted record exceeds 32 rounds",
            )));
        }
        let finish = |builder: Builder<'_>,
                      outputs: Result<RecordOutputs, HostedRecordError>,
                      map_err: &mut dyn FnMut(HostedRecordError) -> E| {
            let outputs = outputs.map_err(&mut *map_err)?;
            let (image, inputs) = builder.finish_parts(degrees, outputs).map_err(map_err)?;
            consume(image, &inputs)
        };
        match spec {
            HostedDeviceSpec::BinaryRecord(spec) => {
                let kernel = spec.kernel;
                let unavailable = |_| {
                    HostedRecordError::Shape("binary record group already bound or unavailable")
                };
                if kernel.num_rounds() != rounds {
                    return Err(map_err(HostedRecordError::Shape("degrees miss the rounds")));
                }
                let singleton_claim = (rounds == 0)
                    .then(|| kernel.initial_sum().map_err(|e| map_err(unavailable(e))))
                    .transpose()?;
                kernel
                    .inspect_device(|group| {
                        let mut builder = Builder::new(rounds, singleton_claim);
                        let outputs = builder.binary_group(spec, group);
                        finish(builder, outputs, &mut map_err)
                    })
                    .map_err(|e| map_err(unavailable(e)))?
            }
            HostedDeviceSpec::KeccakLink(spec) => {
                let mut builder = Builder::new(rounds, None);
                let outputs = builder.keccak(spec);
                finish(builder, outputs, &mut map_err)
            }
            HostedDeviceSpec::BigintRecord(spec) => {
                let mut builder = Builder::new(rounds, None);
                let outputs = builder.bigint(spec);
                finish(builder, outputs, &mut map_err)
            }
            _ => Err(map_err(HostedRecordError::Unsupported)),
        }
    }

    /// The fields of the uploaded inputs, metadata, folded levels and scratch.
    pub fn fields(&self) -> [usize; 4] {
        [
            self.inputs_len,
            self.meta.len(),
            self.levels.max(1),
            self.scratch,
        ]
    }

    /// Arena caps required to host this lowered image (minimum one field per table).
    pub fn caps(&self) -> RecordCaps {
        RecordCaps {
            inputs: self.inputs_len.max(1),
            meta: self.meta.len().max(1),
            levels: self.levels.max(1),
            scratch: self.scratch,
        }
    }

    pub fn rounds(&self) -> usize {
        self.rounds
    }

    pub fn degrees(&self) -> &[usize] {
        &self.degrees
    }

    pub fn outputs(&self) -> &RecordOutputs {
        &self.outputs
    }
}

#[derive(Default)]
struct Builder<'a> {
    rounds: usize,
    singleton_claim: Option<F128>,
    inputs: InputSlices<'a>,
    levels: Vec<Level>,
    level_fields: usize,
    leaves: Vec<Leaf>,
    keys: BTreeMap<(usize, Vec<usize>), usize>,
    columns: Vec<Column>,
    terms: Vec<Term>,
    bytes: Vec<u8>,
    /// Borrowed until `finish_parts` has checked that its words fit the metadata.
    bank: &'a [u64],
}

fn variables(rows: usize) -> Result<usize, HostedRecordError> {
    rows.is_power_of_two()
        .then(|| rows.trailing_zeros() as usize)
        .ok_or(HostedRecordError::Shape(
            "a table length is not a power of two",
        ))
}

fn offset(value: usize) -> Result<u32, HostedRecordError> {
    u32::try_from(value).map_err(|_| HostedRecordError::Shape("an offset exceeds u32"))
}

/// Checks that metadata of `words` words followed by `bytes` index bytes stays
/// within the kernels' `u32` offsets. The padded end of every image must fit in
/// words. The kernels use byte offsets only for index bytes, so the end in
/// bytes must fit only when there are some.
pub(super) fn check_span(words: usize, bytes: usize) -> Result<(), HostedRecordError> {
    let end = (words.checked_add(bytes.div_ceil(4)))
        .and_then(|end| end.checked_next_multiple_of(4))
        .ok_or(HostedRecordError::Shape("an offset exceeds u32"))?;
    let _ = offset(end)?;
    if bytes != 0 {
        let _ = offset(4 * words + bytes)?;
    }
    Ok(())
}

impl<'a> Builder<'a> {
    fn new(rounds: usize, singleton_claim: Option<F128>) -> Self {
        Self {
            rounds,
            singleton_claim,
            ..Self::default()
        }
    }

    /// A singleton has no final round message. Its initial sum is already the terminal claim.
    fn domain(
        &mut self,
        rounds: usize,
        initial_sum: impl FnOnce(&Self) -> Result<F128, HostedRecordError>,
    ) -> Result<(), HostedRecordError> {
        if self.rounds != rounds {
            return Err(HostedRecordError::Shape("degrees miss the rounds"));
        }
        if rounds == 0 {
            self.singleton_claim = Some(initial_sum(self)?);
        }
        Ok(())
    }

    fn full(&mut self, view: RecordColumnView<'a>) -> Result<(), HostedRecordError> {
        if view.logical_len != 1 << self.rounds {
            return Err(HostedRecordError::Shape("a full column misses the domain"));
        }
        self.full_span(view.identity, InputSpan::Slice(view.prefix), view.tail)
    }

    fn full_span(
        &mut self,
        identity: usize,
        prefix: InputSpan<'a>,
        tail: F128,
    ) -> Result<(), HostedRecordError> {
        let bits = self.rounds;
        let binds: Vec<_> = (0..bits).collect();
        let leaf = self.leaf((identity, binds.clone()), binds, |this| {
            this.dense_span(prefix, InputSpan::Scalar(tail), bits)
        })?;
        self.columns.push(Column {
            varies: (1 << bits) - 1,
            factors: vec![Factor { leaf, bits }],
        });
        Ok(())
    }

    fn equality(&mut self, point: &[F128]) -> Result<(), HostedRecordError> {
        let mut factors = Vec::new();
        for range in binary_equality_chunks(self.rounds) {
            let bits = range.len();
            let chunk = point
                .get(range.clone())
                .ok_or(HostedRecordError::Shape("binary equality table"))?;
            let binds: Vec<_> = range.collect();
            let leaf = self.add_leaf(binds, |this| {
                let values = equality_table(chunk)
                    .map_err(|_| HostedRecordError::Shape("binary equality table"))?;
                this.dense_span(InputSpan::Owned(values), InputSpan::Scalar(ZERO), bits)
            })?;
            factors.push(Factor { leaf, bits });
        }
        self.columns.push(Column {
            varies: (1 << self.rounds) - 1,
            factors,
        });
        Ok(())
    }

    fn binary_group(
        &mut self,
        spec: &BinaryRecordSpec<'_>,
        group: FusedRecordSpec<'a>,
    ) -> Result<RecordOutputs, HostedRecordError> {
        let (point, scale) = group
            .weight
            .ok_or(HostedRecordError::Shape("missing record weight"))?;
        if point.len() != self.rounds || !(1..=group.columns.len()).contains(&spec.first_output) {
            return Err(HostedRecordError::Shape("invalid binary record columns"));
        }
        self.equality(point)?;
        for column in group.columns.iter().skip(1) {
            self.full(column.device_view())?;
        }
        for &(coefficient, node, weighted) in group.terms {
            for mut factors in products(group.nodes, node)? {
                let mut coefficient = coefficient;
                if weighted {
                    coefficient *= scale;
                    factors.push(0);
                }
                self.term(coefficient, factors)?;
            }
        }
        let end = if spec.kernel.member_index() == 0 {
            group.columns.len()
        } else {
            spec.first_output
        };
        let outputs = (spec.first_output..end)
            .map(offset)
            .collect::<Result<_, _>>()?;
        Ok(RecordOutputs::Columns(outputs))
    }

    fn keccak(&mut self, spec: &KeccakLinkSpec<'a>) -> Result<RecordOutputs, HostedRecordError> {
        let kernel: &RecordKernel = spec.kernel;
        self.domain(kernel.num_rounds(), |_| Ok(kernel.initial_sum()))?;
        for column in kernel.device_columns() {
            match column {
                // A full column carries no variable scope, so the image treats
                // it as varying in every remaining round. A kernel whose
                // declared degrees rely on a full table being constant on
                // excluded coordinates therefore gets `Degree` from `finish`:
                // lowering refuses it rather than truncating a message.
                RecordColumnSpec::Full(view) => self.full(view)?,
                RecordColumnSpec::Scoped { level, variables } => {
                    if variables.len() != self.rounds {
                        return Err(HostedRecordError::Shape("a column scope misses the rounds"));
                    }
                    let rounds: Vec<_> = (variables.iter().enumerate())
                        .filter_map(|(round, &varies)| varies.then_some(round))
                        .collect();
                    let mut flat = Vec::new();
                    flatten(level, &mut flat)?;
                    let mut factors = Vec::with_capacity(flat.len());
                    let mut taken = 0;
                    for view in flat {
                        let bits = variables_of(view)?;
                        let binds = rounds
                            .get(taken..taken + bits)
                            .ok_or(HostedRecordError::Shape("a column scope misses its table"))?
                            .to_vec();
                        taken += bits;
                        let key = (view.identity(), binds.clone());
                        let leaf = self.leaf(key, binds, |this| this.shared(view))?;
                        factors.push(Factor { leaf, bits });
                    }
                    if taken != rounds.len() {
                        return Err(HostedRecordError::Shape("a column scope misses its table"));
                    }
                    let varies = rounds.iter().fold(0, |mask, &round| mask | 1 << round);
                    self.columns.push(Column { varies, factors });
                }
            }
        }
        for term in kernel.device_terms() {
            self.term(term.coefficient, term.factors.clone())?;
        }
        let outputs = (spec.outputs.iter())
            .map(|&column| {
                (column < self.columns.len())
                    .then(|| offset(column))
                    .ok_or(HostedRecordError::Shape("an output outside the columns"))?
            })
            .collect::<Result<_, _>>()?;
        Ok(RecordOutputs::Columns(outputs))
    }

    fn bigint(&mut self, spec: &BigintRecordSpec<'a>) -> Result<RecordOutputs, HostedRecordError> {
        let bank = match spec.terminal() {
            BigintRecordTerminal::Indicators(bank) => bank,
            BigintRecordTerminal::Folded(bridge) => return self.folded_singleton(spec, bridge),
        };
        let rounds = self.rounds;
        let records = 1usize << rounds;
        let (count, words) = (spec.indicator_count, spec.words_per_record);
        if !(words.checked_mul(64).is_some_and(|bits| bits >= count)
            && u32::try_from(count).is_ok()
            && u32::try_from(words).is_ok()
            && words.checked_mul(records) == Some(bank.len()))
        {
            return Err(HostedRecordError::Shape(
                "the indicator bank misses its geometry",
            ));
        }
        for (index, table) in spec.tables.iter().enumerate() {
            if table.len() != records {
                return Err(HostedRecordError::Shape(
                    "a record table misses the records",
                ));
            }
            self.full_span(index, InputSpan::Slice(table), ZERO)?;
        }
        let mut path = Vec::new();
        self.trie(spec.products, &mut path)?;
        self.domain(rounds, |builder| {
            Ok(builder
                .terms
                .iter()
                .map(|term| {
                    term.factors
                        .iter()
                        .fold(term.coefficient, |value, &column| {
                            value * spec.tables[column][0]
                        })
                })
                .sum())
        })?;
        self.bank = bank;
        Ok(RecordOutputs::Indicators { count, words })
    }

    fn folded_singleton(
        &mut self,
        spec: &BigintRecordSpec<'_>,
        bridge: BridgeCertificateSpec<'_>,
    ) -> Result<RecordOutputs, HostedRecordError> {
        let invalid = || HostedRecordError::Shape("invalid singleton Bigint certificate");
        let reduction = spec.reduction.ok_or_else(invalid)?;
        self.domain(0, |_| Ok(reduction.input_claim()))?;
        if !reduction.degrees().is_empty()
            || bridge.tau != reduction.tau()
            || bridge.live != reduction.certificate().live()
            || bridge.digits.checked_add(1) != Some(spec.indicator_count)
            || spec.indicator_count != reduction.read_count::<ClearDomain>()
            || bridge.tables.iter().any(|table| table.values.len() != 1)
        {
            return Err(invalid());
        }
        // The last factor is the masked record weight. Only the preceding
        // reads contribute to the direct digits and combined mirror value.
        let (_, reads) = bridge.tables.split_last().ok_or_else(invalid)?;
        let folded: Vec<_> = reads.iter().map(|table| table.values[0]).collect();
        let values = reduction
            .certificate()
            .bigint_outputs(&[], &folded)
            .map_err(|_| invalid())?;
        let mut outputs = Vec::with_capacity(values.len());
        for value in values {
            let leaf = self.add_leaf(Vec::new(), |this| {
                this.dense_span(InputSpan::Scalar(value), InputSpan::Scalar(ZERO), 0)
            })?;
            outputs.push(offset(self.columns.len())?);
            self.columns.push(Column {
                varies: 0,
                factors: vec![Factor { leaf, bits: 0 }],
            });
        }
        Ok(RecordOutputs::Columns(outputs))
    }

    /// One term per trie node with a nonzero constant: that constant times the
    /// factors on the node's path.
    fn trie(
        &mut self,
        node: ProductNodeView<'_>,
        path: &mut Vec<usize>,
    ) -> Result<(), HostedRecordError> {
        if node.constant() != ZERO {
            self.term(node.constant(), path.clone())?;
        }
        for (factor, child) in node.children() {
            path.push(factor);
            self.trie(child, path)?;
            let _ = path.pop();
        }
        Ok(())
    }

    fn term(&mut self, coefficient: F128, factors: Vec<usize>) -> Result<(), HostedRecordError> {
        if factors.iter().any(|&factor| factor >= self.columns.len()) {
            return Err(HostedRecordError::Shape(
                "a term factor outside the columns",
            ));
        }
        self.terms.push(Term {
            coefficient,
            factors,
        });
        Ok(())
    }

    /// The leaf of `key`, adding it with level 0 from `level0` and its fold
    /// levels on first use.
    fn leaf(
        &mut self,
        key: (usize, Vec<usize>),
        binds: Vec<usize>,
        level0: impl FnOnce(&mut Self) -> Result<(Level, LeafShape), HostedRecordError>,
    ) -> Result<usize, HostedRecordError> {
        if let Some(&leaf) = self.keys.get(&key) {
            return Ok(leaf);
        }
        let leaf = self.add_leaf(binds, level0)?;
        let _ = self.keys.insert(key, leaf);
        Ok(leaf)
    }

    fn add_leaf(
        &mut self,
        binds: Vec<usize>,
        level0: impl FnOnce(&mut Self) -> Result<(Level, LeafShape), HostedRecordError>,
    ) -> Result<usize, HostedRecordError> {
        let (mut level, mut shape) = level0(self)?;
        shape.binds = binds.len();
        let mut levels = vec![self.levels.len()];
        self.levels.push(level);
        for _ in &binds {
            let (len_usize, period_usize) =
                next_fold_step(level.len as usize, level.period_len as usize);
            let len = offset(len_usize)?;
            let period_len = offset(period_usize)?;
            let prefix = offset(self.level_fields)?;
            let period = offset(self.level_fields + len_usize)?;
            self.level_fields += len_usize + period_usize;
            level = Level {
                store: Store::Levels,
                prefix,
                len,
                period,
                period_len,
                indexed: None,
            };
            levels.push(self.levels.len());
            self.levels.push(level);
        }
        let leaf = self.leaves.len();
        self.leaves.push(Leaf {
            binds,
            levels,
            shape,
        });
        Ok(leaf)
    }

    fn dense_span(
        &mut self,
        prefix: InputSpan<'a>,
        period: InputSpan<'a>,
        vars: usize,
    ) -> Result<(Level, LeafShape), HostedRecordError> {
        let prefix_len = prefix.as_slice().len();
        let period_len = period.as_slice().len();
        if prefix_len > 1 << vars || !period_len.is_power_of_two() || period_len > 1 << vars {
            return Err(HostedRecordError::Shape("a level exceeds its domain"));
        }
        let at = offset(self.inputs.len)?;
        self.inputs.push(prefix);
        let period_at = offset(self.inputs.len)?;
        self.inputs.push(period);
        Ok((
            Level {
                store: Store::Inputs,
                prefix: at,
                len: offset(prefix_len)?,
                period: period_at,
                period_len: offset(period_len)?,
                indexed: None,
            },
            LeafShape {
                period: period_len,
                ..LeafShape::dense(0, prefix_len)
            },
        ))
    }

    fn shared(
        &mut self,
        view: SharedLevelView<'a>,
    ) -> Result<(Level, LeafShape), HostedRecordError> {
        let vars = variables_of(view)?;
        match view.storage() {
            SharedLevelStorage::Dense(values) => self.dense_span(
                InputSpan::Slice(values),
                InputSpan::Slice(view.period()),
                vars,
            ),
            SharedLevelStorage::Indexed { indices, lookup } => {
                if indices.len() > 1 << vars {
                    return Err(HostedRecordError::Shape(
                        "an index prefix exceeds its domain",
                    ));
                }
                let out_of_range = lookup.len() < MAX_LOOKUP
                    && if indices.len() > PAR_COPY_FIELDS {
                        indices.par_iter().any(|&i| usize::from(i) >= lookup.len())
                    } else {
                        indices.iter().any(|&i| usize::from(i) >= lookup.len())
                    };
                if lookup.is_empty() || lookup.len() > MAX_LOOKUP || out_of_range {
                    return Err(HostedRecordError::Shape("an index misses its lookup"));
                }
                let (mut level, mut shape) =
                    self.dense_span(InputSpan::Slice(&[]), InputSpan::Slice(view.period()), vars)?;
                let at = offset(self.inputs.len)?;
                self.inputs.push(InputSpan::Slice(lookup));
                level.indexed = Some((at, offset(self.bytes.len())?));
                level.len = offset(indices.len())?;
                self.bytes.extend_from_slice(indices);
                shape.lookup = lookup.len();
                shape.index_bytes = indices.len();
                Ok((level, shape))
            }
            SharedLevelStorage::Tensor { .. } => {
                Err(HostedRecordError::Shape("a nested tensor leaf"))
            }
        }
    }

    fn finish_parts(
        mut self,
        degrees: &[usize],
        outputs: RecordOutputs,
    ) -> Result<(RecordImage, InputSlices<'a>), HostedRecordError> {
        let rounds = self.rounds;
        let mut width = 1;
        for (round, &degree) in degrees.iter().enumerate() {
            let needed = (self.terms.iter())
                .map(|term| {
                    (term.factors.iter())
                        .filter(|&&column| self.columns[column].varies >> round & 1 != 0)
                        .count()
                })
                .max()
                .unwrap_or(0);
            if needed > degree || degree >= MAX_WIDTH {
                return Err(HostedRecordError::Degree {
                    round,
                    needed,
                    degree,
                });
            }
            width = width.max(needed + 1);
        }
        let mut meta = Meta::default();
        let level_at = meta.at()?;
        for level in &self.levels {
            meta.extend(level.words());
        }
        let mut views = Vec::with_capacity(rounds + 1);
        for round in 0..=rounds {
            views.push(meta.at()?);
            for column in &self.columns {
                meta.extend(self.view(column, round)?);
            }
        }
        let terms_at = meta.at()?;
        let mut factor_at = terms_at as usize + TERM_WORDS * self.terms.len();
        for term in &self.terms {
            meta.extend([
                offset(self.inputs.len)?,
                offset(factor_at)?,
                offset(term.factors.len())?,
                0,
            ]);
            self.inputs.push(InputSpan::Scalar(term.coefficient));
            factor_at += term.factors.len();
        }
        for term in &self.terms {
            for &factor in &term.factors {
                meta.words.push(offset(factor)?);
            }
        }
        let mut jobs = Vec::with_capacity(rounds);
        let ovf = || HostedRecordError::Shape("an offset exceeds u32");
        for round in 0..rounds {
            meta.align(JOB_WORDS);
            let mut range = Jobs {
                at: meta.at()?,
                count: 0,
                widest: 0,
            };
            for leaf in &self.leaves {
                if let Some(k) = leaf.binds.iter().position(|&bind| bind == round) {
                    let next = self.levels[leaf.levels[k + 1]];
                    range.count = range.count.checked_add(1).ok_or_else(ovf)?;
                    let written = next.len.checked_add(next.period_len).ok_or_else(ovf)?;
                    range.widest = range.widest.max(written);
                    meta.extend([
                        offset(leaf.levels[k])?,
                        offset(leaf.levels[k + 1])?,
                        next.len,
                        next.period_len,
                    ]);
                }
            }
            jobs.push(range);
        }
        meta.align(2);
        let outputs_at = meta.at()?;
        let output_words = match &outputs {
            RecordOutputs::Columns(columns) => columns.len(),
            RecordOutputs::Indicators { .. } => 2 * self.bank.len(),
        };
        // From the sizes alone, so an oversized bank is refused before its copy.
        check_span(meta.words.len() + output_words, self.bytes.len())?;
        match &outputs {
            RecordOutputs::Columns(columns) => meta.extend(columns.iter().copied()),
            RecordOutputs::Indicators { .. } => {
                meta.extend(
                    self.bank
                        .iter()
                        .flat_map(|&word| [word as u32, (word >> 32) as u32]),
                );
            }
        }
        let bytes_at = meta.at()?;
        meta.extend((self.bytes.chunks(4)).map(|chunk| {
            chunk
                .iter()
                .rev()
                .fold(0, |word, &b| word << 8 | u32::from(b))
        }));
        // The kernels address the index bytes in byte units.
        let level_words = bytes_at as usize * 4;
        let mut levels = self.levels;
        for level in &mut levels {
            if let Some((_, indices)) = &mut level.indexed {
                *indices = offset(level_words + *indices as usize)?;
            }
        }
        for (index, level) in levels.iter().enumerate() {
            let at = level_at as usize + LEVEL_WORDS * index;
            meta.words[at..at + LEVEL_WORDS].copy_from_slice(&level.words());
        }
        let indicators = match outputs {
            RecordOutputs::Indicators { count, .. } => count,
            RecordOutputs::Columns(_) => 0,
        };
        let _ = offset(self.inputs.len)?;
        let expected_caps = MemberShape {
            rounds,
            leaves: self.leaves.iter().map(|leaf| leaf.shape).collect(),
            columns: self.columns.len(),
            terms: self.terms.len(),
            term_factors: self.terms.iter().map(|term| term.factors.len()).sum(),
            outputs: match &outputs {
                RecordOutputs::Columns(columns) => OutputShape::Columns(columns.len()),
                RecordOutputs::Indicators { count, words } => OutputShape::Indicators {
                    count: *count,
                    words: *words,
                },
            },
        }
        .caps()?;
        let image = RecordImage {
            rounds,
            degrees: degrees.to_vec(),
            singleton_claim: self.singleton_claim,
            width,
            inputs: Vec::new(),
            inputs_len: self.inputs.len,
            meta: meta.fields(),
            levels: self.level_fields,
            scratch: scratch_fields(indicators)?,
            level_at,
            views,
            terms_at,
            terms: offset(self.terms.len())?,
            jobs,
            outputs,
            outputs_at,
        };
        if image.caps() != expected_caps {
            return Err(HostedRecordError::Shape("lowered image caps mismatch"));
        }
        Ok((image, self.inputs))
    }

    /// Column `column`'s view before round `round` binds: its remaining
    /// positions relative to the round and each factor's current level.
    fn view(&self, column: &Column, round: usize) -> Result<[u32; VIEW_WORDS], HostedRecordError> {
        if column.factors.len() > MAX_FACTORS {
            return Err(HostedRecordError::Shape(
                "a column has more than four tensor factors",
            ));
        }
        let mask = column.varies.checked_shr(round as u32).unwrap_or(0);
        let count = mask.count_ones();
        let shift = mask.trailing_zeros().min(63);
        let contiguous =
            mask == 0 || (mask >> shift).count_ones() == (mask >> shift).trailing_ones();
        let mut words = [0; VIEW_WORDS];
        words[0] = mask as u32;
        words[1] = (mask >> 32) as u32;
        words[2] = if contiguous {
            shift | count << 16
        } else {
            NONE
        };
        words[3] = column.factors.len() as u32;
        let mut low = 0;
        for (k, factor) in column.factors.iter().enumerate() {
            let leaf = &self.leaves[factor.leaf];
            let bound = leaf.binds.iter().filter(|&&bind| bind < round).count();
            let bits = (factor.bits - bound) as u32;
            words[4 + 2 * k] = offset(leaf.levels[bound])?;
            words[5 + 2 * k] = low | bits << 16;
            low += bits;
        }
        Ok(words)
    }
}

/// Expand the fused plan back into the kernel's flat sums of products.
/// A product of no inputs is the constant one.
fn products(
    nodes: &[RecordProductNode],
    index: usize,
) -> Result<Vec<Vec<usize>>, HostedRecordError> {
    let node = nodes
        .get(index)
        .ok_or(HostedRecordError::Shape("binary product node"))?;
    let inputs = match node {
        RecordProductNode::Column(column) => return Ok(vec![vec![*column]]),
        RecordProductNode::Sum(inputs) => {
            let mut sum = Vec::new();
            for &input in inputs {
                sum.extend(products(&nodes[..index], input)?);
            }
            return Ok(sum);
        }
        RecordProductNode::Product2(a, b) => &[*a, *b][..],
        RecordProductNode::Product(inputs) => inputs.as_slice(),
    };
    let mut terms = vec![Vec::new()];
    for &input in inputs {
        let next = products(&nodes[..index], input)?;
        terms = terms
            .iter()
            .flat_map(|left| {
                next.iter()
                    .map(move |right| left.iter().chain(right).copied().collect())
            })
            .collect();
    }
    Ok(terms)
}

fn variables_of(view: SharedLevelView<'_>) -> Result<usize, HostedRecordError> {
    variables(view.row_count())
}

/// The non-tensor factors of `level`, lowest coordinates first.
fn flatten<'a>(
    level: SharedLevelView<'a>,
    out: &mut Vec<SharedLevelView<'a>>,
) -> Result<(), HostedRecordError> {
    match level.storage() {
        SharedLevelStorage::Tensor { low, high } => {
            flatten(low, out)?;
            flatten(high, out)
        }
        SharedLevelStorage::Dense(_) | SharedLevelStorage::Indexed { .. } => {
            out.push(level);
            if out.len() > MAX_FACTORS {
                return Err(HostedRecordError::Shape(
                    "a column has more than four tensor factors",
                ));
            }
            Ok(())
        }
    }
}

/// `u32` words, four per field.
#[derive(Default)]
struct Meta {
    words: Vec<u32>,
}

impl Meta {
    /// The next word's offset, which must fit the kernels' `u32` offsets.
    fn at(&self) -> Result<u32, HostedRecordError> {
        offset(self.words.len())
    }

    fn align(&mut self, words: usize) {
        self.words
            .resize(self.words.len().next_multiple_of(words), 0);
    }

    fn extend(&mut self, words: impl IntoIterator<Item = u32>) {
        self.words.extend(words);
    }

    fn fields(mut self) -> Vec<F128> {
        self.align(4);
        self.words
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&[w0, w1, w2, w3]| {
                F128::from_raw(
                    u128::from(w0)
                        | u128::from(w1) << 32
                        | u128::from(w2) << 64
                        | u128::from(w3) << 96,
                )
            })
            .collect()
    }
}
