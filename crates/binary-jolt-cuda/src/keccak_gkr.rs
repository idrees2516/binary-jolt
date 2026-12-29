//! The device keeps one sliced state per segment. It seeds the committed
//! boundaries once, walks forward to the first pre-chi layer, then inverts
//! one round per layer and recovers the boundaries for the final opening.
//! The transcript drives each operation through [`ProverBackend`].

mod arena;
#[cfg(feature = "cuda")]
#[expect(unsafe_code, reason = "the CUDA runtime FFI")]
mod cuda;
mod input;
#[cfg(feature = "cuda")]
mod launch;
#[cfg(feature = "cuda")]
mod layer;
#[cfg(all(test, feature = "cuda", feature = "test-utils"))]
mod tests;

#[cfg(not(feature = "cuda"))]
use std::convert::Infallible;

use binary_jolt_keccak::{LayerChallenge, ProverBackend, RoundEvaluations, Shape, Witness};
use jolt_field::F128;

use input::partition_counts;
#[cfg(feature = "cuda")]
pub(crate) use launch::{
    SharedTickPlan, SharedTickReceipt, SHARED_MAX_BITZ, SHARED_MAX_ROUNDS, SHARED_MAX_Y_VARS,
    SHARED_RECEIPT_BYTES, SHARED_RECEIPT_CHALLENGES_OFFSET, SHARED_RECEIPT_SELECTOR_OFFSET,
};
#[cfg(feature = "cuda")]
use {
    crate::device::keccak::{Buffers, BLOCK_WORDS, FIELD_BYTES},
    binary_jolt_arith::records::KeccakRecord,
    binary_jolt_keccak::rmfe_embedding,
    cuda::CudaDriver,
    input::Lanes,
    launch::{
        Address, BuildLaunch, Driver, EqLaunch, Extent, FoldLaunch, InputsLaunch, Launch,
        MiddleLaunch, ProductsLaunch, SkipLaunch, WalkLaunch, WitnessLaunch,
    },
    layer::{
        bytes_field, constants, embed_tables, field_bytes, nibble_table, power_table, Skips, BITS,
        POINTS, PRODUCT_BITS, SKIP,
    },
};

use crate::device::keccak::{Groups, BLOCK, LANES};
#[cfg(feature = "cuda")]
const MAX_ARENA_BYTES: usize = 31 << 30;

/// A failed device call, or a backend call the GKR driver does not make.
#[derive(Debug, thiserror::Error)]
pub enum KeccakGkrError {
    #[error("Keccak GKR {operation} failed with CUDA status {status}")]
    Driver {
        operation: &'static str,
        status: i32,
    },
    #[error("Keccak GKR: a failed in-place walk invalidated the witness")]
    Poisoned,
    #[error("Keccak GKR: {0} permutations exceed the shape")]
    InputLength(usize),
    #[error("Keccak GKR needs at least one declared partition and one block per corner")]
    Partitions,
    #[error("Keccak GKR arena of {0} bytes exceeds 31 GiB")]
    Budget(usize),
    #[error("Keccak GKR: device buffer of {0} elements overflows")]
    Size(usize),
    #[error("Keccak GKR: {0} was called out of order")]
    Order(&'static str),
    #[error("Keccak GKR: {what} has {actual} entries, expected {expected}")]
    Length {
        what: &'static str,
        expected: usize,
        actual: usize,
    },
}

/// The permutations a backend proves.
#[derive(Clone, Copy)]
pub enum KeccakGkrInputs<'a> {
    /// A generated witness; only its 25 input lanes are uploaded.
    Witness(&'a Witness),
    /// Input states, padded with all-zero inputs to the shape.
    Permutations {
        shape: Shape,
        inputs: &'a [[u64; LANES]],
    },
    /// Pre-permutation states in the admitted joint shape. A lone partition
    /// starts at zero. When both are declared Sponge starts at N/2.
    /// `Some(&[])` preserves a declared but empty corner.
    Partitions {
        shape: Shape,
        short: Option<&'a [[u64; LANES]]>,
        sponge: Option<&'a [[u64; LANES]]>,
    },
}

#[cfg(feature = "cuda")]
struct Geometry {
    shape: Shape,
    extent: Extent,
    y_vars: usize,
}

#[cfg(feature = "cuda")]
impl Geometry {
    fn blocks(&self) -> usize {
        self.shape.n() / BLOCK
    }

    fn segments(&self) -> usize {
        self.shape.segments()
    }

    /// Logical row count before coalescing repeated padding in each segment.
    fn table_rows(&self) -> usize {
        2 * self.blocks() * self.segments()
    }

    /// Offset of `eq(point[k..])` among the layer's suffix tables, `k` in `SKIP..=y_vars`.
    fn suffix(&self, k: usize) -> usize {
        (1 << (self.y_vars - SKIP + 1)) - (1 << (self.y_vars - k + 1))
    }
}

/// The table rounds after the skip rounds: `rows` live rows in `rows[current]`.
#[cfg(feature = "cuda")]
#[derive(Clone, Copy)]
struct Table {
    bound: usize,
    rows: usize,
    current: usize,
    groups: Groups,
    sums_ready: bool,
}

#[cfg(feature = "cuda")]
enum Stage {
    Products,
    Skip {
        skips: Skips,
        rhos: Vec<F128>,
        mu: Box<[F128; 16]>,
    },
    DeviceTicked {
        kappa: F128,
        mu: Box<[F128; 16]>,
    },
    Table(Table),
}

#[cfg(feature = "cuda")]
pub(crate) struct DeviceTickTable(Option<Table>);

#[cfg(feature = "cuda")]
struct Layer {
    step: usize,
    point: Vec<F128>,
    weights: Vec<F128>,
    stage: Stage,
}

/// The Keccak GKR prover backend over resident device tables.
///
/// The driver holds the arena lease or its own allocation until the backend drops. A layer call
/// that fails after it starts writing device buffers drops the layer, so later calls cannot
/// pair its host state with partly overwritten buffers. A failed in-place walk can also
/// invalidate the witness. In that case the caller must construct a new backend.
#[cfg(feature = "cuda")]
pub struct KeccakGkrBackend {
    driver: Box<dyn Driver>,
    geometry: Geometry,
    buffers: Buffers,
    ones: u32,
    ticked_layers: u32,
    layer: Option<Layer>,
    position: Option<u32>,
}

/// Uninhabited placeholder without the `cuda` feature for `arena_bytes` and trait bounds.
#[cfg(not(feature = "cuda"))]
pub struct KeccakGkrBackend {
    _uninhabited: Infallible,
}

#[cfg(feature = "cuda")]
fn u32_of(value: usize) -> Result<u32, KeccakGkrError> {
    u32::try_from(value).map_err(|_| KeccakGkrError::Size(value))
}

#[cfg(feature = "cuda")]
fn check_length(what: &'static str, expected: usize, actual: usize) -> Result<(), KeccakGkrError> {
    if expected == actual {
        Ok(())
    } else {
        Err(KeccakGkrError::Length {
            what,
            expected,
            actual,
        })
    }
}

#[cfg(feature = "cuda")]
impl KeccakGkrBackend {
    /// Seeds the segment boundaries on CUDA device `device` and allocates every layer buffer.
    ///
    /// # Errors
    /// Rejects invalid partition sizes, an oversized arena, or a failed device operation.
    pub fn cuda(device: i32, inputs: KeccakGkrInputs<'_>) -> Result<Self, KeccakGkrError> {
        Self::new(Box::new(CudaDriver::open(device)?), inputs)
    }

    fn new(driver: Box<dyn Driver>, inputs: KeccakGkrInputs<'_>) -> Result<Self, KeccakGkrError> {
        Self::seed(driver, inputs, None)
    }

    fn seed(
        mut driver: Box<dyn Driver>,
        inputs: KeccakGkrInputs<'_>,
        point: Option<&[F128]>,
    ) -> Result<Self, KeccakGkrError> {
        let lanes = Lanes::new(inputs)?;
        let mut geometry = Geometry::new(lanes.shape, lanes.counts)?;
        let (_, bytes) = geometry.layout(0)?;
        if bytes > MAX_ARENA_BYTES {
            return Err(KeccakGkrError::Budget(bytes));
        }
        let base = if let Some(table) = driver.arena() {
            if bytes > table.len() {
                return Err(KeccakGkrError::Length {
                    what: "planned arena bytes",
                    expected: bytes,
                    actual: table.len(),
                });
            }
            table.device_mut().addr() as Address
        } else {
            tracing::info_span!("cuda.keccak.allocate", bytes).in_scope(|| driver.alloc(bytes))?
        };
        let (buffers, _) = geometry.layout(base)?;
        geometry.extent.words = buffers.extent;
        let (embed, ones) = embed_tables(rmfe_embedding());
        let embed: Vec<u8> = embed.iter().flat_map(|e| e.to_le_bytes()).collect();
        driver.upload(buffers.embed, &embed)?;
        tracing::info_span!("cuda.keccak.witness.upload")
            .in_scope(|| lanes.upload(&mut *driver, buffers.extent))?;
        let _span = tracing::info_span!("cuda.keccak.witness.generate").entered();
        let mut launch = WitnessLaunch::new(geometry.extent, lanes.counts);
        if let Some(point) = point {
            launch.point = buffers.opening_point;
            launch.outputs = buffers.opening;
            launch.low = u32_of(point.len())?;
            // Keep one immutable padding vector and accumulate the live deltas in each corner.
            let dead: [F128; LANES] =
                std::array::from_fn(|i| F128::from_raw(KeccakRecord::DEAD_OUTPUT[i].into()));
            driver.upload(launch.point, &field_bytes(point))?;
            driver.upload(launch.outputs, &field_bytes([dead; 3].as_flattened()))?;
        }
        driver.launch(&Launch::Witness(launch))?;
        if point.is_none() {
            driver.synchronize()?;
        }
        Ok(Self {
            driver,
            geometry,
            buffers,
            ones,
            ticked_layers: 0,
            layer: None,
            position: Some(0),
        })
    }

    // Position zero holds the committed boundaries. Positive positions
    // count pre-chi states from the start of each segment. A full proof
    // needs one forward launch and one inverse launch per layer.
    fn walk(&mut self, to: u32) -> Result<(), KeccakGkrError> {
        let from = self.position.ok_or(KeccakGkrError::Poisoned)?;
        if from == to {
            return Ok(());
        }
        let _span = tracing::info_span!("cuda.keccak.walk", from, to).entered();
        // Earlier work can fail without changing the witness. Once dispatch starts,
        // only a completed walk establishes a known position again.
        self.driver.synchronize()?;
        self.position = None;
        if let Err(error) = self.driver.launch(&Launch::Walk(WalkLaunch {
            extent: self.geometry.extent,
            from,
            to,
        })) {
            self.layer = None;
            return Err(error);
        }
        self.position = Some(to);
        Ok(())
    }

    fn upload_field(&mut self, dst: Address, values: &[F128]) -> Result<(), KeccakGkrError> {
        self.driver.upload(dst, &field_bytes(values))
    }

    fn download_field(&mut self, src: Address, len: usize) -> Result<Vec<F128>, KeccakGkrError> {
        let mut bytes = vec![0u8; len * FIELD_BYTES];
        self.driver.download(src, &mut bytes)?;
        Ok(bytes_field(&bytes))
    }

    // Only the 25 active lanes cross the bus. Protocol slots 25..32 and
    // unused segments are identically zero for both opening operations.
    fn opening(&mut self, width: usize) -> Result<Vec<F128>, KeccakGkrError> {
        let active = LANES * self.geometry.segments() * width;
        let lanes = self.download_field(self.buffers.opening, active)?;
        let mut values = vec![F128::default(); width << self.geometry.shape.slot_log()];
        for (dst, src) in values
            .chunks_exact_mut(32 * width)
            .zip(lanes.chunks_exact(LANES * width))
        {
            dst[..src.len()].copy_from_slice(src);
        }
        Ok(values)
    }

    fn eq_tables(
        &mut self,
        point: Address,
        out: Address,
        len: usize,
        first: usize,
        last: usize,
        opening_stride: u32,
    ) -> Result<(), KeccakGkrError> {
        self.driver.launch(&Launch::Eq(EqLaunch {
            point,
            out,
            len: u32_of(len)?,
            first: u32_of(first)?,
            last: u32_of(last)?,
            opening_stride,
            groups: self.geometry.extent.groups,
        }))
    }

    fn prepare(
        &mut self,
        step: usize,
        value: F128,
        kappa: F128,
        mu: [F128; 16],
    ) -> Result<(), KeccakGkrError> {
        let layer = self
            .layer
            .as_ref()
            .ok_or(KeccakGkrError::Order("prepare_layer"))?;
        if layer.step != step || !matches!(layer.stage, Stage::Products) {
            return Err(KeccakGkrError::Order("prepare_layer"));
        }
        let constants = constants(&layer.weights, kappa);
        let launch = Launch::Skip(SkipLaunch {
            extent: self.geometry.extent,
            embed: self.buffers.embed,
            weights: self.buffers.weights,
            powers: self.buffers.powers,
            eq_group: self.buffers.eq,
            out: self.buffers.out,
            ones: self.ones,
            pad: 0,
        });
        // From here a failure drops the layer, whose device tables it may have overwritten.
        let mut layer = self
            .layer
            .take()
            .ok_or(KeccakGkrError::Order("prepare_layer"))?;
        self.walk(self.geometry.extent.depth - u32_of(step)?)?;
        self.upload_field(self.buffers.powers, &power_table(value))?;
        self.upload_field(self.buffers.constants, &constants)?;
        self.driver.zero(self.buffers.out, POINTS * FIELD_BYTES)?;
        self.driver.launch(&launch)?;
        if step < 32 && ((self.ticked_layers >> step) & 1) != 0 {
            if !self.can_device_tick()
                || self.geometry.y_vars <= SKIP
                || self.geometry.y_vars > SHARED_MAX_Y_VARS
            {
                return Err(KeccakGkrError::Order("prepare_layer"));
            }
            layer.stage = Stage::DeviceTicked {
                kappa,
                mu: Box::new(mu),
            };
            self.layer = Some(layer);
            return Ok(());
        }
        layer.stage = Stage::Skip {
            skips: Skips(self.download_field(self.buffers.out, POINTS)?),
            rhos: Vec::with_capacity(SKIP),
            mu: Box::new(mu),
        };
        self.layer = Some(layer);
        Ok(())
    }

    fn build_descriptor(&self) -> (BuildLaunch, Table) {
        let launch = BuildLaunch {
            extent: self.geometry.extent,
            nibbles: self.buffers.nibbles,
            weights: self.buffers.weights,
            constants: self.buffers.constants,
            eq_high: self.buffers.eq + (self.geometry.suffix(SKIP + 1) * FIELD_BYTES) as u64,
            rows: self.buffers.rows[0],
            sums: self.buffers.sums,
        };
        let table = Table {
            bound: SKIP,
            rows: self.geometry.table_rows(),
            current: 0,
            groups: self.geometry.extent.groups,
            sums_ready: true,
        };
        (launch, table)
    }

    fn fold_descriptor(
        &self,
        table: Table,
        rho: F128,
    ) -> Result<(FoldLaunch, Table), KeccakGkrError> {
        let with_round = table.bound + 1 < self.geometry.y_vars;
        let eq = if with_round {
            self.buffers.eq + (self.geometry.suffix(table.bound + 2) * FIELD_BYTES) as u64
        } else {
            0
        };
        let raw = rho.to_raw();
        let launch = FoldLaunch {
            src: self.buffers.rows[table.current],
            dst: self.buffers.rows[1 - table.current],
            weights: self.buffers.weights,
            constants: self.buffers.constants,
            eq,
            sums: self.buffers.sums,
            rho_lo: raw as u64,
            rho_hi: (raw >> 64) as u64,
            source: table.groups,
            target: table.groups.folded(),
            src_rows: u32_of(table.rows)?,
            with_round: u32::from(with_round),
        };
        let next = Table {
            bound: table.bound + 1,
            rows: table.rows.div_ceil(2),
            current: 1 - table.current,
            groups: table.groups.folded(),
            sums_ready: with_round,
        };
        Ok((launch, next))
    }

    /// Builds the table from the bound skip challenges and sums its first round.
    fn build(&mut self, rhos: &[F128], mu: &[F128; 16]) -> Result<Table, KeccakGkrError> {
        let (launch, table) = self.build_descriptor();
        self.upload_field(self.buffers.nibbles, &nibble_table(rhos, mu))?;
        self.driver.zero(self.buffers.sums, 3 * FIELD_BYTES)?;
        self.driver.launch(&Launch::Build(launch))?;
        Ok(table)
    }

    /// Checks a round call against the layer, and answers the skip rounds the host evaluates.
    /// `None` means the round needs the device.
    fn host_round(&self, later: &[F128]) -> Result<Option<RoundEvaluations>, KeccakGkrError> {
        let layer = self.layer.as_ref().ok_or(KeccakGkrError::Order("round"))?;
        let bound = match &layer.stage {
            Stage::Products => return Err(KeccakGkrError::Order("round")),
            Stage::DeviceTicked { .. } => return Err(KeccakGkrError::Order("round")),
            Stage::Skip { rhos, .. } => rhos.len(),
            Stage::Table(table) => table.bound,
        };
        if layer.point.get(bound + 1..) != Some(later) {
            return Err(KeccakGkrError::Order("round"));
        }
        match &layer.stage {
            Stage::Skip { skips, .. } if bound < SKIP => {
                Ok(Some(skips.round(&later[..SKIP - bound - 1])))
            }
            Stage::Table(table) if !table.sums_ready => Err(KeccakGkrError::Order("round")),
            _ => Ok(None),
        }
    }

    /// Binds the table's leading variable; with a variable left, also sums its round.
    fn fold(&mut self, table: Table, rho: F128) -> Result<Table, KeccakGkrError> {
        let (launch, next) = self.fold_descriptor(table, rho)?;
        if next.sums_ready {
            self.driver.zero(self.buffers.sums, 3 * FIELD_BYTES)?;
        }
        self.driver.launch(&Launch::Fold(launch))?;
        Ok(next)
    }

    pub(crate) fn set_ticked_layers(&mut self, mask: u32) {
        self.ticked_layers = mask;
    }

    pub(crate) fn can_device_tick(&self) -> bool {
        self.driver.arena().is_some()
    }

    pub(crate) fn shared_tick_state_addr(&self) -> Address {
        self.buffers.shared_tick
    }

    pub(crate) fn shared_tick_y_vars(&self) -> usize {
        self.geometry.y_vars
    }

    pub(crate) fn start_device_tick(
        &mut self,
        plan: &mut SharedTickPlan,
    ) -> Result<DeviceTickTable, KeccakGkrError> {
        let Some(Layer {
            stage: Stage::DeviceTicked { kappa, mu },
            ..
        }) = &self.layer
        else {
            return Err(KeccakGkrError::Order("start_device_tick"));
        };
        let to_limbs = |v: F128| {
            let raw = v.to_raw();
            [raw as u64, (raw >> 64) as u64]
        };
        plan.keccak_y_vars = u32_of(self.geometry.y_vars)?;
        plan.keccak_rounds = u32_of(self.geometry.y_vars + 11)?;
        plan.keccak_point = self.buffers.point;
        plan.keccak_weights = self.buffers.weights;
        plan.keccak_out = self.buffers.out;
        plan.keccak_sums = self.buffers.sums;
        plan.keccak_nibbles = self.buffers.nibbles;
        plan.keccak_endpoint_row = self.buffers.rows[(self.geometry.y_vars - SKIP) % 2];
        plan.kappa = to_limbs(*kappa);
        for (dst, &src) in plan.mu.iter_mut().zip(mu.iter()) {
            *dst = to_limbs(src);
        }
        self.driver
            .shared_tick_init(self.buffers.shared_tick, plan)?;
        Ok(DeviceTickTable(None))
    }

    pub(crate) fn enqueue_device_tick_round_work(
        &mut self,
        round: usize,
        state: &mut DeviceTickTable,
        rho_prev_dev: Address,
    ) -> Result<(), KeccakGkrError> {
        if round == SKIP {
            self.driver.shared_tick_nibbles(self.buffers.shared_tick)?;
            self.driver.zero(self.buffers.sums, 3 * FIELD_BYTES)?;
            let (launch, table) = self.build_descriptor();
            self.driver.launch(&Launch::Build(launch))?;
            state.0 = Some(table);
            return Ok(());
        }
        if round > SKIP && round <= self.geometry.y_vars {
            let table = state
                .0
                .ok_or(KeccakGkrError::Order("enqueue_device_tick_round_work"))?;
            let (launch, next) = self.fold_descriptor(table, F128::default())?;
            if next.sums_ready {
                self.driver.zero(self.buffers.sums, 3 * FIELD_BYTES)?;
            }
            self.driver.shared_tick_fold(&launch, rho_prev_dev)?;
            state.0 = Some(next);
        }
        Ok(())
    }

    pub(crate) fn enqueue_device_tick_step(&mut self, round: usize) -> Result<(), KeccakGkrError> {
        self.driver
            .shared_tick_step(self.buffers.shared_tick, u32_of(round)?)
    }

    pub(crate) fn enqueue_device_tick_finish(&mut self) -> Result<(), KeccakGkrError> {
        self.driver.shared_tick_finish(self.buffers.shared_tick)
    }

    pub(crate) fn download_shared_tick_receipt(
        &mut self,
    ) -> Result<SharedTickReceipt, KeccakGkrError> {
        let mut bytes = vec![0u8; SHARED_RECEIPT_BYTES];
        self.driver.download(self.buffers.shared_tick, &mut bytes)?;
        SharedTickReceipt::decode(&bytes)
    }

    pub(crate) fn finish_device_tick_layer(&mut self) -> Result<(), KeccakGkrError> {
        match self.layer.take() {
            Some(Layer {
                stage: Stage::DeviceTicked { .. },
                ..
            }) => Ok(()),
            _ => Err(KeccakGkrError::Order("finish_device_tick_layer")),
        }
    }
}

#[cfg(feature = "cuda")]
impl ProverBackend for KeccakGkrBackend {
    type Error = KeccakGkrError;

    fn shape(&self) -> Shape {
        self.geometry.shape
    }

    fn middle_words(&mut self, instance: &[F128]) -> Result<Vec<F128>, Self::Error> {
        let _span = tracing::info_span!("cuda.keccak.middle_words").entered();
        let n_log = self.geometry.shape.n_log();
        check_length("instance point", n_log, instance.len())?;
        let (point, eq, out) = (
            self.buffers.opening_point,
            self.buffers.opening_eq,
            self.buffers.opening,
        );
        self.walk(0)?;
        self.upload_field(point, instance)?;
        self.eq_tables(point, eq, n_log, 6, 6, BLOCK_WORDS as u32)?;
        self.driver
            .zero(out, LANES * self.geometry.segments() * FIELD_BYTES)?;
        self.driver.launch(&Launch::Middle(MiddleLaunch {
            extent: self.geometry.extent,
            point,
            eq_high: eq,
            out,
        }))?;
        self.opening(1)
    }

    fn products(
        &mut self,
        step: usize,
        point: &[F128],
        weights: &[F128],
    ) -> Result<[F128; PRODUCT_BITS], Self::Error> {
        let _span = tracing::info_span!("cuda.keccak.products").entered();
        let y_vars = self.geometry.y_vars;
        check_length("layer point", y_vars, point.len())?;
        check_length("position weights", BITS, weights.len())?;
        if step >= self.geometry.shape.depth() {
            return Err(KeccakGkrError::Order("products"));
        }
        let launch = Launch::Products(ProductsLaunch {
            extent: self.geometry.extent,
            embed: self.buffers.embed,
            weights: self.buffers.weights,
            point: self.buffers.point,
            eq_high: self.buffers.eq + (self.geometry.suffix(SKIP + 1) * FIELD_BYTES) as u64,
            out: self.buffers.out,
            ones: self.ones,
            pad: 0,
        });
        // The uploads below overwrite the current layer's point, weights and tables.
        self.layer = None;
        self.walk(self.geometry.extent.depth - u32_of(step)?)?;
        self.upload_field(self.buffers.point, point)?;
        self.upload_field(self.buffers.weights, weights)?;
        self.eq_tables(self.buffers.point, self.buffers.eq, y_vars, SKIP, y_vars, 0)?;
        self.driver
            .zero(self.buffers.out, PRODUCT_BITS * FIELD_BYTES)?;
        self.driver.launch(&launch)?;
        let coefficients = self.download_field(self.buffers.out, PRODUCT_BITS)?;
        self.layer = Some(Layer {
            step,
            point: point.to_vec(),
            weights: weights.to_vec(),
            stage: Stage::Products,
        });
        coefficients
            .try_into()
            .map_err(|values: Vec<F128>| KeccakGkrError::Length {
                what: "product coefficients",
                expected: PRODUCT_BITS,
                actual: values.len(),
            })
    }

    fn prepare_layer(&mut self, step: usize, challenge: LayerChallenge) -> Result<(), Self::Error> {
        let _span = tracing::info_span!("cuda.keccak.prepare_layer").entered();
        self.prepare(
            step,
            challenge.value(),
            challenge.kappa(),
            *challenge.instance_weights(),
        )
    }

    fn round(&mut self, later: &[F128]) -> Result<RoundEvaluations, Self::Error> {
        let _span = tracing::info_span!("cuda.keccak.round").entered();
        if let Some(evaluations) = self.host_round(later)? {
            return Ok(evaluations);
        }
        // From here a failure drops the layer, whose device tables it may have overwritten.
        let mut layer = self.layer.take().ok_or(KeccakGkrError::Order("round"))?;
        if let Stage::Skip { rhos, mu, .. } = &layer.stage {
            self.walk(self.geometry.extent.depth - u32_of(layer.step)?)?;
            let table = self.build(rhos, mu)?;
            layer.stage = Stage::Table(table);
        }
        let sums = self.download_field(self.buffers.sums, 3)?;
        self.layer = Some(layer);
        Ok(RoundEvaluations::Full([sums[0], sums[1], sums[2]]))
    }

    fn bind(&mut self, rho: F128) -> Result<(), Self::Error> {
        let _span = tracing::info_span!("cuda.keccak.bind").entered();
        let mut layer = self.layer.take().ok_or(KeccakGkrError::Order("bind"))?;
        let result = match &mut layer.stage {
            Stage::Skip { skips, rhos, .. } if rhos.len() < SKIP => {
                skips.bind(rho);
                rhos.push(rho);
                Ok(())
            }
            // A failed fold returns here and drops the layer with its half-folded table.
            Stage::Table(table) if table.bound < self.geometry.y_vars => {
                *table = self.fold(*table, rho)?;
                Ok(())
            }
            _ => Err(KeccakGkrError::Order("bind")),
        };
        self.layer = Some(layer);
        result
    }

    fn finish_layer(&mut self) -> Result<Vec<F128>, Self::Error> {
        let _span = tracing::info_span!("cuda.keccak.finish_layer").entered();
        let current = match &self.layer {
            Some(Layer {
                stage: Stage::Table(table),
                ..
            }) if table.bound == self.geometry.y_vars && table.rows == 1 => table.current,
            _ => return Err(KeccakGkrError::Order("finish_layer")),
        };
        self.download_field(self.buffers.rows[current], BITS)
    }

    fn fold_inputs(&mut self, pack: &[F128]) -> Result<Vec<F128>, Self::Error> {
        let _span = tracing::info_span!("cuda.keccak.fold_inputs").entered();
        let pack_vars = self.geometry.shape.n_log() - 4;
        check_length("pack point", pack_vars, pack.len())?;
        let (point, eq, out) = (
            self.buffers.opening_point,
            self.buffers.opening_eq,
            self.buffers.opening,
        );
        self.walk(0)?;
        self.upload_field(point, pack)?;
        self.eq_tables(point, eq, pack_vars, 5, 5, 1)?;
        self.driver.launch(&Launch::Inputs(InputsLaunch {
            extent: self.geometry.extent,
            point,
            eq_high: eq,
            out,
        }))?;
        self.opening(16 * 64)
    }
}

#[cfg(not(feature = "cuda"))]
impl ProverBackend for KeccakGkrBackend {
    type Error = KeccakGkrError;

    fn shape(&self) -> Shape {
        match self._uninhabited {}
    }

    fn middle_words(&mut self, _: &[F128]) -> Result<Vec<F128>, Self::Error> {
        match self._uninhabited {}
    }

    fn products(&mut self, _: usize, _: &[F128], _: &[F128]) -> Result<[F128; 47], Self::Error> {
        match self._uninhabited {}
    }

    fn prepare_layer(&mut self, _: usize, _: LayerChallenge) -> Result<(), Self::Error> {
        match self._uninhabited {}
    }

    fn round(&mut self, _: &[F128]) -> Result<RoundEvaluations, Self::Error> {
        match self._uninhabited {}
    }

    fn bind(&mut self, _: F128) -> Result<(), Self::Error> {
        match self._uninhabited {}
    }

    fn finish_layer(&mut self) -> Result<Vec<F128>, Self::Error> {
        match self._uninhabited {}
    }

    fn fold_inputs(&mut self, _: &[F128]) -> Result<Vec<F128>, Self::Error> {
        match self._uninhabited {}
    }
}
