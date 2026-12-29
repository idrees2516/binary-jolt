#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use super::*;
use crate::device::schedule::outer::equality;
use binary_jolt_arith::{BitsRow, Bytecode, Configuration, Layout};
use binary_jolt_kernels::memory::{CycleWeights, RowWeight};
use binary_jolt_kernels::pair_sum::{BytecodePairs, PairSelector};
use binary_jolt_transcript::schedule::{run_host, OpSink, ProducerInputs, RoundMessage};
use binary_jolt_verifier::public::bytecode::packed_columns;
use binary_jolt_verifier::stages::memory::bytecode::{
    BytecodeReadAddressInputClaims, MemoryBytecodeBatchInputClaims,
};
use jolt_field::Zero;
use jolt_poly::UnivariatePoly;
use jolt_sumcheck::ProveRounds;
use jolt_transcript::{protocol_tag, TAG_BYTES};

mod records;

const TAG: [u8; TAG_BYTES] = protocol_tag(b"folded memory bytecode");

fn tape() -> ProverState<LaneKeccak> {
    ProverState::new_with_seed(&TAG.into(), &7u64, [0; 32])
}

fn field(seed: u64) -> F128 {
    let mix = |x: u64| x.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29) ^ x;
    F128::from_raw(u128::from(mix(seed)) << 64 | u128::from(mix(!seed)))
}

/// The batch schedule over `log_k` address variables; its rounds and outputs
/// do not depend on the trace length or the claims.
fn schedule(log_k: usize, configuration: Configuration) -> BytecodeSchedule {
    let layout = Layout::new_with_configuration(log_k, 20, 0, configuration).unwrap();
    let batch = MemoryBytecodeBatchSumchecks::for_geometry(4, &layout).unwrap();
    let challenges = batch.draw_challenges(&mut tape()).unwrap();
    let exit = challenges.bytecode_read_address.exit.map(|_| F128::zero());
    let claims = MemoryBytecodeBatchInputClaims {
        bytecode_read_address: BytecodeReadAddressInputClaims {
            exit,
            ..Default::default()
        },
    };
    BytecodeSchedule::new(&batch, &claims, &challenges).unwrap()
}

/// Random inputs at `geometry`, with the dense `R` tables the scatter must
/// produce and the native sum they give.
struct Fixture {
    inputs: BytecodeInputs,
    weights: [Vec<F128>; PAIRS],
    words: Vec<BitsRow>,
    claim: F128,
}

impl Fixture {
    fn new(geometry: Geometry, seed: u64) -> Self {
        let (cycles, rows) = (geometry.cycles(), geometry.rows());
        let point = |k: u64| -> Vec<F128> {
            (0..geometry.log_t() as u64)
                .map(|i| field(seed << 16 | k << 8 | i))
                .collect()
        };
        let [r_3, r_4, r_5] = [3, 4, 5].map(point);
        // Long runs on one row stand in for padding; the rest jump around.
        let index = |t: usize| match t % 7 {
            0..3 => rows - 1,
            _ => (field(seed ^ t as u64).to_raw() as usize) % rows,
        };
        let cycle_rows: Vec<_> = (0..cycles).map(|t| index(t) as u32).collect();
        let public: Vec<_> = (0..(PUBLIC_COLUMNS * rows) as u64)
            .map(|k| field(seed << 32 | 1 << 31 | k))
            .collect();
        let words: Vec<BitsRow> = (0..rows as u64)
            .map(|k| std::array::from_fn(|w| field(seed << 40 | k << 2 | w as u64).to_raw() as u64))
            .collect();
        let scalars = Scalars {
            entry: field(seed + 1),
            next: field(seed + 2),
            kappa: field(seed + 3),
            final_index: (seed as usize * 5 + 3) % rows,
        };
        let scatter = |weight: RowWeight<'_>, scale: Option<F128>| {
            let weights = match scale {
                Some(scale) => CycleWeights::scaled(cycles, weight, scale),
                None => CycleWeights::new(cycles, weight),
            }
            .unwrap();
            let mut table = vec![F128::zero(); rows];
            for (t, &row) in cycle_rows.iter().enumerate() {
                table[row as usize] += weights.value(t);
            }
            table
        };
        let mut pc = scatter(RowWeight::Next(&r_3), Some(scalars.next));
        pc[cycle_rows[0] as usize] += scalars.entry;
        let weights = [
            scatter(RowWeight::Eq(&r_3), None),
            scatter(RowWeight::Eq(&r_4), None),
            scatter(RowWeight::Eq(&r_5), None),
            pc,
        ];
        let column = |c: usize| &public[c * rows..(c + 1) * rows];
        let native =
            (0..PAIRS).flat_map(|p| column(p).iter().zip(&weights[p]).map(|(h, r)| *h * *r));
        let claim = native.sum::<F128>() + scalars.kappa * column(PAIRS)[scalars.final_index];
        let mut eq = Vec::new();
        let halves = [&r_3, &r_4, &r_5].map(|point| point.split_at(geometry.lo_bits()));
        eq.extend(halves.iter().flat_map(|(lo, _)| equality(lo)));
        eq.extend(halves.iter().flat_map(|(_, hi)| equality(hi)));
        let pack = |values: Vec<u128>, width: usize| -> Vec<F128> {
            let per = 128 / width;
            let fold = |chunk: &[u128]| chunk.iter().rev().fold(0, |acc, v| acc << width | v);
            values
                .chunks(per)
                .map(|chunk| F128::from_raw(fold(chunk)))
                .collect()
        };
        let inputs = BytecodeInputs {
            geometry,
            public,
            indices: Some(pack(
                cycle_rows.iter().map(|&r| u128::from(r)).collect(),
                32,
            )),
            eq,
            rows: pack(words.iter().flatten().map(|&w| u128::from(w)).collect(), 64),
            scalars,
        };
        Self {
            inputs,
            weights,
            words,
            claim,
        }
    }

    fn job(&self, plan: &BytecodePlan) -> BytecodeJob {
        BytecodeJob::assemble(plan.clone(), self.inputs.clone(), self.claim, None).unwrap()
    }

    /// The CPU's pair-sum core over the dense tables.
    fn host(&self) -> Host {
        let rows = self.inputs.geometry.rows();
        let column = |c: usize| self.inputs.public[c * rows..(c + 1) * rows].to_vec();
        let pairs = (0..PAIRS)
            .map(|p| (column(p), self.weights[p].clone()))
            .collect();
        let selector = PairSelector {
            index: self.inputs.scalars.final_index,
            factor: self.inputs.scalars.kappa,
        };
        Host {
            pairs: BytecodePairs::new(pairs, column(PAIRS), selector).unwrap(),
            words: self.words.clone(),
            claim: self.claim,
            last: None,
            outputs: Vec::new(),
        }
    }
}

/// The CPU model: `BytecodePairs` rounds and terminal, then `packed_columns`.
struct Host {
    pairs: BytecodePairs,
    words: Vec<BitsRow>,
    claim: F128,
    last: Option<UnivariatePoly<F128>>,
    outputs: Vec<F128>,
}

impl OpSink for Host {
    fn round_message(
        &mut self,
        round: u32,
        inputs: ProducerInputs<'_>,
    ) -> Result<RoundMessage, Failure> {
        let squeezed = inputs.recorded.squeezed;
        let bind = (round > 0).then(|| squeezed[round as usize]);
        if let (Some(r), Some(last)) = (bind, &self.last) {
            self.claim = last.evaluate(r);
        }
        let polynomial = (self.pairs.prove_round(bind, round as usize, self.claim))
            .map_err(|_| Failure::Sink)?;
        let [c0, c1, c2] = <[F128; 3]>::try_from(polynomial.coefficients()).unwrap();
        self.last = Some(polynomial);
        let c = squeezed[0];
        Ok(RoundMessage {
            compressed: vec![c * c0, c * c2],
            omitted: c * c1,
        })
    }

    fn computed_field(&mut self, _: u32, inputs: ProducerInputs<'_>) -> Result<F128, Failure> {
        let (computed, squeezed) = (inputs.recorded.computed, inputs.recorded.squeezed);
        if computed.is_empty() {
            self.pairs.finish_rounds(*squeezed.last().unwrap()).unwrap();
            let terminal = self.pairs.final_values().unwrap();
            let address = terminal.values().iter().map(|(h, r)| *h * *r).sum();
            let columns = packed_columns(&self.words, &squeezed[1..]).unwrap();
            self.outputs = [address].into_iter().chain(columns).collect();
        }
        self.outputs
            .get(computed.len())
            .copied()
            .ok_or(Failure::Sink)
    }
}

fn compact_fixture(
    log_k: usize,
) -> (
    Bytecode,
    MemoryBytecodeBatchSumchecks<F128>,
    MemoryBytecodeBatchInputClaims<F128>,
    MemoryBytecodeBatchChallenges<F128>,
) {
    use binary_jolt_isa::decode_instruction;
    use binary_jolt_verifier::public::routes::SHORT_VARIABLES;
    use binary_jolt_verifier::stages::memory::bytecode::{BytecodeReadAddress, BytecodeReadPoints};

    let log_t = 6;
    let configuration = Configuration::from_mask(63).unwrap();
    let layout = Layout::new_with_configuration(log_k, 20, 0, configuration).unwrap();
    let profile = configuration.source_profile();
    let base = 0x1_0000_1000;
    let instructions = [0xfff1_8293, 0x0231_8333]
        .into_iter()
        .enumerate()
        .map(|(i, word)| decode_instruction(word, base + (i * 4) as u64, false, &profile).unwrap())
        .collect::<Vec<_>>();
    let bytecode = Bytecode::preprocess(&instructions, &layout).unwrap();
    let point = |n, seed| (0..n).map(|i| field(seed + i as u64)).collect::<Vec<_>>();
    let points = BytecodeReadPoints::configured(
        configuration,
        &point(SHORT_VARIABLES, 1),
        point(configuration.log_register_count(), 101),
        point(log_t, 201),
        point(log_t, 301),
        point(log_t, 401),
    )
    .unwrap();
    let batch = MemoryBytecodeBatchSumchecks {
        bytecode_read_address: BytecodeReadAddress::new(
            base,
            log_k,
            points,
            base,
            Some(base),
            configuration,
            bytecode.extent(),
        )
        .unwrap(),
    };
    let challenges = batch.draw_challenges(&mut tape()).unwrap();
    let claims = MemoryBytecodeBatchInputClaims {
        bytecode_read_address: BytecodeReadAddressInputClaims {
            exit: challenges.bytecode_read_address.exit.map(|_| F128::zero()),
            ..Default::default()
        },
    };
    (bytecode, batch, claims, challenges)
}

mod device {
    use super::*;
    use crate::device::{Device, DeviceTable, ExpandedTrace};
    use binary_jolt_transcript::schedule::EndState;

    // keep: (e) both index sources match the CPU pair sums in one graph launch
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn device_runs_match_the_cpu_pair_sums() {
        for (log_t, log_k, seed) in [
            (1, 1, 1),
            (5, 1, 21),
            (6, 3, 3),
            (8, 6, 5),
            (12, 9, 11),
            (16, 12, 13),
        ] {
            let schedule = schedule(log_k, Configuration::RV64I).schedule;
            let plan = BytecodePlan::new(&schedule, log_k).unwrap();
            let fixture = Fixture::new(Geometry::new(log_t, log_k).unwrap(), seed);
            let job = fixture.job(&plan);
            let host = run_host(
                &schedule,
                &mut tape(),
                &mut job.values(),
                &mut fixture.host(),
            );

            let mut shape = Shape::new(log_t as u32, 1, Vec::new());
            let layout = BytecodeLayout::declare(&mut shape, &plan, job.geometry(), 0..=0);
            let layout = layout.unwrap();
            let resident = (log_t >= 2).then(|| {
                let indices = shape.table::<u32>(job.geometry().cycles(), 1..=1).unwrap();
                let resident = BytecodeLayout::declare_resident(&mut shape, log_k, 1..=1).unwrap();
                (indices, resident)
            });
            let device = Device::new(0, &shape).unwrap();
            let ctx = device.begin().unwrap();
            let start = EndState::capture(&tape()).unwrap();
            let uploaded = layout.upload(&job, &ctx).unwrap();
            assert_eq!(uploaded.launches().unwrap(), 4 * log_k + 3);
            let run = uploaded.run(&start).unwrap();
            drop(uploaded);
            assert_eq!(run, host.unwrap(), "log T {log_t}, log K {log_k}");
            if let Some((index_id, layout)) = resident {
                let mut inputs = fixture.inputs.clone();
                let packed = inputs.indices.take().unwrap();
                inputs.rows.clear();
                let indices = packed
                    .iter()
                    .flat_map(|f| (0..4).map(move |i| (f.to_raw() >> (32 * i)) as u32))
                    .collect::<Vec<_>>();
                let index = DeviceTable::from_host(&ctx, index_id, &indices).unwrap();
                let trace = ExpandedTrace::from_tables(Vec::new(), index);
                let job = BytecodeJob::assemble(plan, inputs, fixture.claim, None).unwrap();
                let uploaded = layout
                    .upload_resident(&job, &ctx, &trace, &fixture.words, false)
                    .unwrap();
                assert_eq!(uploaded.launches().unwrap(), 4 * log_k + 3);
                assert_eq!(uploaded.run(&start).unwrap(), run);
            }
        }
        compact_resident_matches_dense();
    }

    fn compact_resident_matches_dense() {
        use binary_jolt_verifier::program::encode_bytecode;

        let (bytecode, batch, claims, challenges) = compact_fixture(14);
        let log_t = batch.bytecode_read_address.public_points().r_3.len();
        let log_k = bytecode.log_K();
        let indices = (0..1 << log_t).map(|i| i % 2).collect::<Vec<_>>();
        let dense = BytecodeJob::new(&batch, &claims, &challenges, &bytecode, &indices).unwrap();
        let compact =
            BytecodeJob::new_resident(&batch, &claims, &challenges, &bytecode, None).unwrap();
        assert!(compact.compact_public().is_some());
        let mut rows = vec![BitsRow::default(); 1 << log_k];
        encode_bytecode(&bytecode, &mut rows).unwrap();
        let mut shape = Shape::new(log_t as u32, 1, Vec::new());
        let dense_layout =
            BytecodeLayout::declare(&mut shape, dense.plan(), dense.geometry(), 0..=0).unwrap();
        let index = shape.table::<u32>(indices.len(), 1..=1).unwrap();
        let compact_layout = BytecodeLayout::declare_resident(&mut shape, log_k, 1..=1).unwrap();
        let ctx = Device::new(0, &shape).unwrap().begin().unwrap();
        let start = EndState::capture(&tape()).unwrap();
        let cpu_checked = dense_layout
            .upload(&dense, &ctx)
            .unwrap()
            .run(&start)
            .unwrap();
        let index = DeviceTable::from_host(&ctx, index, &indices).unwrap();
        let trace = ExpandedTrace::from_tables(Vec::new(), index);
        let staged = compact_layout
            .upload_resident(&compact, &ctx, &trace, &rows, false)
            .unwrap();
        assert_eq!(staged.launches().unwrap(), 4 * log_k + 3);
        assert_eq!(staged.run(&start).unwrap(), cpu_checked);
        assert!(staged.run(&start).is_err());
    }
}
