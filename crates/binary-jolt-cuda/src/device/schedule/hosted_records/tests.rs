#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use super::*;
use binary_jolt_arith::family::binary::CarrylessRecord;
use binary_jolt_arith::{Addon, Configuration, Layout};
use binary_jolt_prover::stages::hosted::{prove_standalone, HostedOutcome, HostedProver};
use binary_jolt_prover::stages::link::binary::{gf, BinaryRecordTable};
use binary_jolt_transcript::schedule::{EndState, Values};
use binary_jolt_transcript::LaneKeccak;
use binary_jolt_verifier::bitz::bridge::weights::Omega;
use binary_jolt_verifier::key::FamilyEntry;
use binary_jolt_verifier::stages::link::binary::{gf::RecordReduction, shapes};
use binary_jolt_verifier::stages::link::pointer::MirrorCoefficients;
use binary_jolt_verifier::statement::FamilyDescriptor;
use jolt_transcript::{protocol_tag, ProverState, TAG_BYTES};

use crate::device::schedule::TailMode;
use crate::device::Device;

const TAG: [u8; TAG_BYTES] = protocol_tag(b"hosted record rounds");

fn tape() -> ProverState<LaneKeccak> {
    ProverState::new_with_seed(&TAG.into(), &11u64, [0; 32])
}

type Make = fn() -> Box<dyn HostedProver>;

fn carryless<const ROUNDS: u8, const CLASS: u8>() -> Box<dyn HostedProver> {
    let config = Configuration::RV64I.with(Addon::Xgf128).with(Addon::Zbc);
    let layout = Layout::new_with_configuration(8, 8, 0, config).unwrap();
    let desc =
        FamilyDescriptor::new(&layout, 10, &FamilyEntry::of(config), &[0, ROUNDS + 1]).unwrap();
    let shape = shapes(&desc).unwrap().remove(0);
    let capacity = 1_usize << shape.records();
    let live = match capacity {
        1 | 2 => capacity,
        4 => 3,
        _ => capacity - 1,
    };
    let records = (0..live as u64)
        .map(|i| CarrylessRecord::new(2 * i + 1, CLASS, !i, i ^ (1_u64 << 63)).unwrap())
        .collect::<Vec<_>>();
    let table = BinaryRecordTable::carryless(&records, &shape).unwrap();
    let fields = |seed: u128, n| {
        (0..n)
            .map(|i| F128::from_raw((seed << 64) + i as u128))
            .collect::<Vec<_>>()
    };
    let reduction = RecordReduction::new(
        shape.clone(),
        desc.binary()[0].rects.clone(),
        live,
        (
            &fields(1, 6),
            &fields(2, desc.log_T()),
            &fields(3, desc.log_T()),
        ),
        (Omega::default(), F128::from_raw(47), F128::from_raw(31)),
        F128::default(),
        fields(5, shape.records()),
        &fields(6, MirrorCoefficients::draws(shape.pointer())),
    )
    .unwrap();
    gf::member(&reduction, &table).unwrap()
}

const ZBC_CASES: [(&str, Make); 8] = [
    ("singleton CLMUL", carryless::<0, 0>),
    ("singleton CLMULH", carryless::<0, 1>),
    ("singleton CLMULR", carryless::<0, 2>),
    ("two CLMUL", carryless::<1, 0>),
    ("two CLMULH", carryless::<1, 1>),
    ("padded CLMUL", carryless::<2, 0>),
    ("padded CLMULH", carryless::<2, 1>),
    ("padded CLMULR", carryless::<2, 2>),
];

/// One member's program and CPU reference proof.
struct Case {
    make: Make,
    program: RecordProgram,
    values: Values,
    wire: Vec<Vec<F128>>,
    outcome: HostedOutcome,
    end_state: EndState,
}

impl Case {
    fn new(make: Make, shape: &mut Shape) -> Self {
        let member = make();
        let degrees = member.degrees().to_vec();
        let image = RecordImage::lower(&member.device_spec().unwrap(), &degrees).unwrap();
        let schedule = standalone_schedule(&degrees, image.outputs().len()).unwrap();
        let program = RecordProgram::new(shape, image, schedule, 0..=0).unwrap();
        let mut transcript = tape();
        let rounds = degree_schedule(&degrees).unwrap();
        let (recorded, mut outcomes) =
            prove_standalone(vec![make()], rounds, &mut transcript).unwrap();
        let wire = (recorded.proof.round_polynomials.iter())
            .map(|poly| poly.coeffs_except_linear_term().to_vec())
            .collect();
        let end_state = EndState::capture(&transcript).unwrap();
        Self {
            make,
            values: program.values(member.input_claim()),
            program,
            wire,
            outcome: outcomes.pop().unwrap(),
            end_state,
        }
    }

    fn check(&self, run: &Run, name: &str) {
        let compressed: Vec<_> = run
            .records
            .rounds
            .iter()
            .map(|m| m.compressed.clone())
            .collect();
        assert_eq!(compressed, self.wire, "{name}: wire");
        assert_eq!(
            run.records.computed, self.outcome.output_claims,
            "{name}: outputs"
        );
        assert_eq!(run.end_state, self.end_state, "{name}: end state");
        let terminal = self.program.terminal(run).unwrap();
        let point = self.program.batch_point(run).unwrap();
        let done = terminal.complete((self.make)(), point, None).unwrap();
        let fields = |o: &HostedOutcome| {
            (
                o.point.clone(),
                o.coefficient,
                o.scale,
                o.final_claim,
                o.output_claims.clone(),
            )
        };
        assert_eq!(fields(&done), fields(&self.outcome), "{name}: outcome");
    }
}

// keep: (d) native Zbc hosted record rounds and endpoints reproduce the CPU prover transcript
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn native_zbc_hosted_records_match_the_cpu_recorder() {
    for (name, make) in ZBC_CASES {
        let mut shape = Shape::new(16, 1, Vec::new());
        let case = Case::new(make, &mut shape);
        let device = Device::new(0, &shape).unwrap();
        let ctx = device.begin().unwrap();
        let producer = HostedRecords::new(&ctx, &case.program).unwrap();
        let start = EndState::capture(&tape()).unwrap();
        let run = producer.run(&start, &case.values, TailMode::Graph).unwrap();
        case.check(&run, name);
        let warm_run = producer.run(&start, &case.values, TailMode::Graph).unwrap();
        assert_eq!(warm_run, run, "{name}: warm");
    }
}
