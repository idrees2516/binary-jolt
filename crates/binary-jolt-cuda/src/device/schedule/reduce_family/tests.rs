#![cfg(feature = "cuda")]
#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

mod recipes;

use super::*;
use crate::device::Shape;
use binary_jolt_arith::family::segments::Rect;
use binary_jolt_arith::{BitsRow, Layout};
use binary_jolt_prover::stages::hosted::device::HostedDeviceSpec;
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_prover::stages::reduce::cycles::family::FamilyProver;
use binary_jolt_verifier::stages::reduce::cycles::family::{
    FamilyMember, TensorClaim, TensorRead, Window,
};
use jolt_field::{One, Zero};
use jolt_transcript::{protocol_tag, TAG_BYTES};

pub(in crate::device::schedule) use device::{packed_rows, placement, program, prover};
use device::{placement_case, recipe_program};

const TAG: [u8; TAG_BYTES] = protocol_tag(b"device family reduction");

fn tape() -> ProverState<LaneKeccak> {
    ProverState::new_with_seed(&TAG.into(), &7u64, [0; 32])
}

fn mix(x: u64) -> u64 {
    x.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29) ^ x
}

fn field(seed: u64) -> F128 {
    F128::from_raw(u128::from(mix(seed)) << 64 | u128::from(mix(!seed)))
}

fn fields(seed: u64, len: usize) -> Vec<F128> {
    (0..len as u64)
        .map(|k| field(seed.wrapping_mul(1 << 20) + k))
        .collect()
}

/// Committed rows with dense, sparse, periodic and empty words.
fn table_rows(log_t: usize, log_sheets: usize) -> Vec<BitsRow> {
    (0..1u64 << (log_t + log_sheets))
        .map(|row| {
            [
                mix(row ^ 0x51),
                mix(row) & mix(row + 7) & mix(row + 11),
                if row % 8 < 3 { 0xF0F0 << (row % 5) } else { 0 },
                if row % 97 == 5 {
                    u64::MAX
                } else {
                    mix(row) >> 60
                },
            ]
        })
        .collect()
}

fn read(rect: Rect, windows: Vec<Window>) -> TensorRead {
    TensorRead {
        rect,
        windows,
        omitted: Vec::new(),
    }
}

fn rect(column: usize, row: u64, log_columns: u32, log_rows: u32) -> Rect {
    Rect {
        column,
        row,
        log_columns,
        log_rows,
    }
}

/// Reads over whole sheets, half sheets, small blocks, every slot count up to
/// five, a Boolean selector, a 16-column and a 128-column rectangle.
fn reads(log_t: usize, log_sheets: usize, seed: u64) -> Vec<TensorRead> {
    let l = log_t as u32;
    let last = ((1u64 << log_sheets) - 1) << log_t;
    let mut reads = vec![
        read(
            rect(0, 0, 6, l),
            vec![
                Window::Table(fields(seed, 64)),
                Window::Eq(fields(seed + 1, log_t)),
            ],
        ),
        read(
            rect(128, 1 << (l - 1), 7, l - 1),
            vec![
                Window::Table(fields(seed + 2, 128)),
                Window::Eq(fields(seed + 3, log_t - 1)),
            ],
        ),
        read(
            rect(64, last + 24, 6, 3),
            vec![
                Window::Table(fields(seed + 4, 256)),
                Window::Eq(fields(seed + 5, 1)),
            ],
        ),
        read(
            rect(16, last + 4, 4, 2),
            vec![
                Window::Table(fields(seed + 6, 16)),
                Window::Eq(vec![F128::one()]),
                Window::Eq(fields(seed + 7, 1)),
            ],
        ),
        read(
            rect(0, last + 32, 6, 4),
            vec![Window::Table(fields(seed + 8, 1 << 10))],
        ),
    ];
    if log_t >= 7 {
        reads.push(read(
            rect(192, 64, 6, 6),
            vec![
                Window::Table(fields(seed + 9, 1 << 11)),
                Window::Eq(fields(seed + 10, 1)),
            ],
        ));
    }
    reads
}

fn bit(rows: &[BitsRow], row: u64, column: usize) -> bool {
    rows[row as usize][column / 64] >> (column % 64) & 1 == 1
}

/// One claim per read, valued by enumeration.
fn claims(reads: Vec<TensorRead>, rows: &[BitsRow]) -> Vec<TensorClaim> {
    reads
        .into_iter()
        .map(|read| {
            let mut claim = TensorClaim {
                reads: vec![read],
                value: F128::zero(),
            };
            claim.value = value(&claim, rows);
            claim
        })
        .collect()
}

/// A drawn family member over `rows` and its standalone batch schedule.
pub(in crate::device::schedule) struct Case {
    log_t: usize,
    pub(in crate::device::schedule) rows: Vec<BitsRow>,
    member: FamilyMember,
    schedule: Schedule,
    values: Values,
}

fn case(log_t: usize, log_sheets: usize, seed: u64) -> Case {
    let rows = table_rows(log_t, log_sheets);
    let claims = claims(reads(log_t, log_sheets, seed), &rows);
    let member = FamilyMember::draw(claims, log_t, log_sheets, log_sheets, &mut tape()).unwrap();
    batch(log_t, rows, member)
}

/// `Σ_x ω(x) Bits(x)` over every read of `claim`, by enumeration.
fn value(claim: &TensorClaim, rows: &[BitsRow]) -> F128 {
    claim
        .reads
        .iter()
        .flat_map(|read| {
            (0..1u64 << read.variables())
                .map(|x| read.rect.cell(x))
                .filter(|&(column, row)| bit(rows, row, column))
                .map(|(column, row)| read.lifted_at_cell(column, row))
        })
        .sum()
}

/// The standalone batch of `member`: its schedule and input values.
fn batch(log_t: usize, rows: Vec<BitsRow>, member: FamilyMember) -> Case {
    let (schedule, values) = device::build_schedule(log_t, &member);
    Case {
        log_t,
        rows,
        member,
        schedule,
        values,
    }
}

mod device {
    use super::*;
    use crate::device::{Device, ProofContext};
    use binary_jolt_arith::integer::placement::RecordPlacement;
    use binary_jolt_arith::integer::MOpcode;
    use binary_jolt_arith::Configuration;
    use binary_jolt_transcript::schedule::{
        extract, run_host, Channel, ClaimChannels, OpSink, ProducerInputs, RoundMessage,
    };
    use binary_jolt_transcript::sumcheck::BINARY_ROUND_ENCODING;
    use binary_jolt_verifier::bitz::bridge::certificate::PointerCertificate;
    use binary_jolt_verifier::stages::hosted::HostSchedule;
    use jolt_sumcheck::{
        BatchMember, BatchPrelude, ClearSumcheckRecorder, DegreeSchedule, ProveRounds,
        SumcheckRecorder,
    };

    fn degrees(member: &FamilyMember) -> DegreeSchedule {
        HostSchedule::standalone(&[&member.degrees()])
            .unwrap()
            .into_schedule()
            .with_round_encoding(BINARY_ROUND_ENCODING)
    }

    pub(super) fn build_schedule(log_t: usize, member: &FamilyMember) -> (Schedule, Values) {
        let degrees = degrees(member);
        let channels = ClaimChannels {
            inputs: Channel::Private,
            outputs: Channel::Public,
        };
        let schedule = extract(
            ClearSumcheckRecorder::<F128>::new(),
            channels,
            &degrees,
            &[],
            |recorder, transcript| {
                recorder.absorb_input_claims(&[F128::zero()], transcript);
                let coefficient = recorder
                    .draw_batching_coefficient(transcript)
                    .map_err(drop)?;
                let member = BatchMember {
                    input_claim: F128::zero(),
                    coefficient,
                    windows: vec![(0, log_t)],
                };
                BatchPrelude::try_new_scheduled(vec![member], degrees.clone()).map_err(drop)
            },
        )
        .unwrap();
        let mut slots = vec![None; schedule.slot_counts().0 as usize];
        slots[schedule.batch_claim().unwrap().inputs.start as usize] = Some(member.input_claim());
        (schedule, Values::new(slots, Vec::new()))
    }

    /// The pointer-certificate claims of a record placement under the add-on
    /// `mask`, with `muls` MUL records: the read geometry a proof's family member
    /// sees for that configuration.
    pub(super) fn placement_case(log_t: usize, mask: u16, muls: u64) -> Case {
        placement(log_t, mask, muls).1
    }

    pub(in crate::device::schedule) fn placement(
        log_t: usize,
        mask: u16,
        muls: u64,
    ) -> (Layout, Case) {
        let configuration = Configuration::from_mask(mask).unwrap();
        let base = Layout::new_with_configuration(6, 6, 0, configuration).unwrap();
        let counts = MOpcode::ALL.map(|op| u64::from(op == MOpcode::MUL) * muls);
        let (layout, placement) =
            RecordPlacement::with_native_layout(&base, log_t as u32, &counts, &[]).unwrap();
        let log_records = placement.log_records().unwrap() as usize;
        let certificate = PointerCertificate::new(
            &placement,
            &fields(31, log_t),
            fields(32, log_records),
            &fields(33, PointerCertificate::planned_read_count(&placement) - 1),
        )
        .unwrap();
        let values = vec![F128::zero(); certificate.read_count()];
        let geometry = placement.geometry();
        let rows = table_rows(geometry.log_rows(), 0);
        let mut claims = certificate
            .claims(&fields(33, log_records), &values)
            .unwrap();
        for claim in &mut claims {
            claim.value = value(claim, &rows);
        }
        let member = FamilyMember::draw(
            claims,
            log_t,
            geometry.log_committed_sheets(),
            layout.log_sheets(),
            &mut tape(),
        )
        .unwrap();
        (layout, batch(log_t, rows, member))
    }

    pub(in crate::device::schedule) fn prover(case: &Case) -> FamilyProver {
        FamilyProver::new(&case.member, &case.rows).unwrap()
    }

    pub(in crate::device::schedule) fn program(case: &Case) -> FamilyProgram {
        let prover = prover(case);
        let Some(HostedDeviceSpec::FamilyReduction(spec)) = prover.device_spec() else {
            unreachable!("a family prover has a family device spec");
        };
        FamilyProgram::new(&spec, case.log_t).unwrap()
    }

    pub(in crate::device::schedule) fn packed_rows(
        case: &Case,
        program: &FamilyProgram,
    ) -> Vec<F128> {
        let mut rows = row_fields(&case.rows);
        rows.resize(rows.len().max(program.row_fields()), F128::zero());
        rows
    }

    pub(super) fn recipe_program(case: &Case, advised_m: bool) -> FamilyProgram {
        let prover =
            FamilyProver::new_shared(&case.member, case.rows.clone().into(), advised_m).unwrap();
        let Some(HostedDeviceSpec::FamilyReduction(spec)) = prover.device_spec() else {
            unreachable!();
        };
        let (member, recipes) = spec.recipes().unwrap();
        let measured = FamilyProgram::new(&spec, case.log_t).unwrap();
        let mut shape = Shape::new(case.log_t as u32, 1, Vec::new());
        let tables =
            FamilyDeclaration::new(&mut shape, FamilyCapacity::for_program(&measured), 0..=0)
                .unwrap();
        let plan = || {
            tables
                .program(member, recipes, case.rows.len() * 2)
                .unwrap()
        };
        let first = plan();
        assert!(Arc::ptr_eq(&first.jobs, &plan().jobs));
        first
    }

    /// The CPU prover as a schedule sink: each round is the coefficient times the
    /// member's polynomial.
    struct Host(FamilyProver);

    impl OpSink for Host {
        fn round_message(
            &mut self,
            round: u32,
            inputs: ProducerInputs<'_>,
        ) -> Result<RoundMessage, Failure> {
            let (j, squeezed) = (round as usize, inputs.recorded.squeezed);
            let bind = (j > 0).then(|| squeezed[j]);
            let poly = self.0.prove_round(bind, j, F128::zero()).unwrap();
            let [c0, c1, c2]: [F128; 3] = poly.coefficients().try_into().unwrap();
            let [c0, c1, c2] = [c0, c1, c2].map(|c| c * squeezed[0]);
            Ok(RoundMessage {
                compressed: vec![c0, c2],
                omitted: c1,
            })
        }

        fn computed_field(&mut self, _: u32, _: ProducerInputs<'_>) -> Result<F128, Failure> {
            Err(Failure::Sink)
        }
    }

    /// The arena regions of a family run on one device: the rows, the
    /// program's upload, the work and each lowered schedule.
    struct Regions {
        shape: Shape,
        rows: TableId<F128>,
        jobs: TableId<F128>,
        consts: TableId<F128>,
        work: TableId<F128>,
    }

    impl Regions {
        fn new(case: &Case, program: &FamilyProgram) -> Self {
            let mut shape = Shape::new(case.log_t as u32, 1, Vec::new());
            let lens = [
                packed_rows(case, program).len(),
                program.jobs().len() / 2,
                program.consts().len(),
                program.work_fields(),
            ];
            let [rows, jobs, consts, work] =
                lens.map(|len| shape.table::<F128>(len, 0..=0).unwrap());
            Self {
                shape,
                rows,
                jobs,
                consts,
                work,
            }
        }

        fn family(&mut self, case: &Case) -> FamilySchedule {
            FamilySchedule::new(&mut self.shape, &case.schedule, case.log_t).unwrap()
        }

        /// The uploaded rows and zeroed work.
        fn tables(
            &self,
            ctx: &ProofContext,
            case: &Case,
            program: &FamilyProgram,
        ) -> [DeviceTable<F128>; 2] {
            let zeros = vec![F128::zero(); program.work_fields()];
            [
                DeviceTable::from_host(ctx, self.rows, &packed_rows(case, program)).unwrap(),
                DeviceTable::from_host(ctx, self.work, &zeros).unwrap(),
            ]
        }
    }

    /// Runs the family producer on device 0 and compares each mode's receipt
    /// with the CPU prover's.
    fn device_matches_prover(case: &Case) {
        device_matches_program(case, &program(case));
    }

    pub(super) fn device_matches_program(case: &Case, program: &FamilyProgram) {
        let log_t = case.log_t;
        let host = run_host(
            &case.schedule,
            &mut tape(),
            &mut case.values.clone(),
            &mut Host(prover(case)),
        )
        .unwrap();

        let mut regions = Regions::new(case, program);
        let family = regions.family(case);
        let device = Device::new(0, &regions.shape).unwrap();
        let ctx = device.begin().unwrap();
        let [rows, work] = regions.tables(&ctx, case, program);
        let prepared = PreparedFamily::new(&ctx, program, regions.jobs, regions.consts).unwrap();
        let tables = FamilyTables {
            rows: &rows,
            work: &work,
        };
        let producer = ReduceFamily::new(&ctx, &family, &prepared, tables).unwrap();
        let start = EndState::capture(&tape()).unwrap();
        for mode in [TailMode::PerRound, TailMode::Auto] {
            let run = producer.run(&start, &case.values, mode).unwrap();
            assert_eq!(run, host, "log T {log_t}: {mode:?}");
        }
    }

    // keep: (e) on a 5090 the device rounds match the CPU FamilyProver byte for byte, before and after the basis cut and on mask-63 placements
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn device_family_rounds_match_the_family_prover() {
        for (log_t, log_sheets, seed) in [(6, 1, 21), (9, 2, 22), (14, 1, 23), (16, 0, 24)] {
            device_matches_prover(&case(log_t, log_sheets, seed));
        }
        for (log_t, muls) in [(14, 5 << 10), (19, 458_752)] {
            device_matches_prover(&placement_case(log_t, 63, muls));
        }
    }
}
