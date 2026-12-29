#![cfg(feature = "cuda")]
#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use binary_jolt_prover::recorder::ClaimRecorder;
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_transcript::schedule::{extract, BatchClaim, Channel, ClaimChannels, ValueRange};
use binary_jolt_transcript::LaneKeccak;
use binary_jolt_verifier::stages::hosted::HostSchedule;
use jolt_sumcheck::{BatchMember, BatchPrelude, SumcheckRecorder};
use jolt_transcript::{protocol_tag, ProverState, Transcript};

use super::super::tests::Synthetic;
use super::*;
use crate::device::schedule::hosted_records::tests as record_tests;
use crate::device::schedule::reduce_family::{tests as family_tests, FamilyProgram};
use crate::device::{Device, DeviceTelemetry};

const LOG_T: usize = 8;
const INDICATORS: usize = 11;
const ZERO: F128 = F128::from_raw(0);

fn tape() -> ProverState<LaneKeccak> {
    ProverState::new_with_seed(
        &protocol_tag(b"composite reduce cycles").into(),
        &7u64,
        [0; 32],
    )
}

struct Fixture {
    native: Synthetic,
    family: family_tests::Case,
    family_program: FamilyProgram,
    inputs: Vec<F128>,
    members: CompositeMembers,
    record_rounds: Vec<usize>,
    schedule: Schedule,
    values: Values,
}

impl Fixture {
    fn new(family_rounds: usize, record_rounds: &[usize]) -> Self {
        let (layout, family) = family_tests::placement(family_rounds, 1, 7);
        let mut rows = family.rows.clone();
        rows.resize(1 << LOG_T, [0; 4]);
        let native = Synthetic::from_rows(layout, rows, 75);
        let layout = NativesLayout::new(&native.layout, LOG_T).unwrap();
        let family_program = family_tests::program(&family);
        let family_prover = family_tests::prover(&family);
        let hosted = records(record_rounds).collect::<Vec<_>>();
        let hosted_degrees = std::iter::once(family_prover.degrees())
            .chain(hosted.iter().map(HostedProver::degrees))
            .collect::<Vec<_>>();
        let degrees = HostSchedule::new(&[(layout.degree(), 2); LOG_T], &hosted_degrees)
            .unwrap()
            .into_schedule();
        let inputs = [ZERO; MEMBERS]
            .into_iter()
            .chain(std::iter::once(family_prover.input_claim()))
            .chain(hosted.iter().map(HostedProver::input_claim))
            .collect::<Vec<_>>();
        let outputs = SHEET_COLUMNS
            + record_rounds
                .iter()
                .enumerate()
                .map(|(i, _)| indicators(i))
                .sum::<usize>();
        let schedule = extract(
            ClaimRecorder::default(),
            ClaimChannels {
                inputs: Channel::Private,
                outputs: Channel::Public,
            },
            &degrees,
            &vec![ZERO; outputs],
            |recorder, transcript| {
                recorder.absorb_input_claims(&inputs, transcript);
                let rounds = [LOG_T; MEMBERS]
                    .into_iter()
                    .chain([family_rounds])
                    .chain(record_rounds.iter().copied());
                let members = inputs
                    .iter()
                    .zip(rounds)
                    .map(|(&claim, rounds)| {
                        let coefficient = recorder.draw_batching_coefficient(transcript).unwrap();
                        batch_member(claim, coefficient, rounds)
                    })
                    .collect();
                BatchPrelude::try_new_scheduled(members, degrees.clone())
            },
        )
        .unwrap();
        let schedule = if !record_rounds.is_empty() {
            relocate(schedule)
        } else {
            schedule
        };
        let claims = schedule.batch_claim().unwrap().inputs;
        let mut slots = vec![None; schedule.slot_counts().0 as usize];
        for (k, &value) in inputs.iter().enumerate() {
            slots[claims.start as usize + k] = Some(value);
        }
        let mut values = Values::new(slots, Vec::new());
        // Native and family inputs are derived. The synthetic record members send theirs.
        values
            .mark_derived(ValueRange {
                start: claims.start,
                len: (MEMBERS + 1) as u32,
            })
            .unwrap();
        Self {
            native,
            family,
            family_program,
            members: CompositeMembers {
                natives: std::array::from_fn(|k| k),
                family: Some(CompositeFamily {
                    claim: MEMBERS,
                    rounds: family_rounds,
                }),
                hosted: (MEMBERS + 1..inputs.len()).collect(),
            },
            inputs,
            record_rounds: record_rounds.to_vec(),
            schedule,
            values,
        }
    }

    fn images(&self) -> Vec<RecordImage> {
        records(&self.record_rounds)
            .map(|member| {
                RecordImage::lower(&member.device_spec().unwrap(), member.degrees()).unwrap()
            })
            .collect()
    }

    fn packed_rows(&self) -> Vec<F128> {
        let mut rows = family_tests::packed_rows(&self.family, &self.family_program);
        rows.resize(rows.len().max(self.native.rows.len() * 2), ZERO);
        rows
    }
}

fn relocate(schedule: Schedule) -> Schedule {
    let shift = |range: ValueRange| ValueRange {
        start: range.start + 7,
        len: range.len,
    };
    let (fields, digests, nonces) = schedule.slot_counts();
    let mut builder = Schedule::builder(fields + 7, digests, nonces);
    builder
        .push(Op::Squeeze {
            into: ValueRange { start: 0, len: 1 },
        })
        .unwrap();
    for &op in schedule.ops() {
        let op = match op {
            Op::Absorb {
                channel,
                values,
                source,
            } => Op::Absorb {
                channel,
                values: shift(values),
                source,
            },
            Op::Squeeze { into } => Op::Squeeze { into: shift(into) },
            other => other,
        };
        builder.push(op).unwrap();
    }
    let claim = schedule.batch_claim().unwrap();
    builder
        .build(Some(BatchClaim {
            inputs: shift(claim.inputs),
            coefficients: shift(claim.coefficients),
        }))
        .unwrap()
}

fn indicators(index: usize) -> usize {
    INDICATORS + index
}

fn records(rounds: &[usize]) -> impl Iterator<Item = record_tests::Bigint> + '_ {
    rounds
        .iter()
        .enumerate()
        .map(|(index, &rounds)| record_tests::Bigint::new(rounds, indicators(index)))
}

fn batch_member(input_claim: F128, coefficient: F128, rounds: usize) -> BatchMember<F128> {
    BatchMember {
        input_claim,
        coefficient,
        windows: vec![(LOG_T - rounds, rounds)],
    }
}

// keep: (c) early native round 0 skips recomputation on hit and recomputes on mismatch or reuse
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn device_reduce_composite_prelaunch_matches_direct() {
    for (family_rounds, record_rounds) in [(LOG_T, [].as_slice()), (LOG_T, &[LOG_T])] {
        let fixture = Fixture::new(family_rounds, record_rounds);
        let mut shape = Shape::new(LOG_T as u32, 1, Vec::new());
        let family = &fixture.family_program;
        let rows = fixture.packed_rows();
        let [row_id, jobs_id, consts_id, work_id] = [
            rows.len(),
            family.jobs().len() / 2,
            family.consts().len(),
            family.work_fields(),
        ]
        .map(|fields| shape.table(fields, 0..=0).unwrap());
        let declaration = CompositeDeclaration::new(
            &mut shape,
            fixture.schedule.clone(),
            &fixture.native.layout,
            fixture.members.clone(),
            fixture.images(),
            0..=0,
        )
        .unwrap();
        let device = Device::new(0, &shape).unwrap();
        let ctx = device.begin().unwrap();
        let rows = DeviceTable::from_host(&ctx, row_id, &rows)
            .unwrap()
            .into_read_only();
        let work = ctx.reserve(work_id, family.work_fields()).unwrap();
        let program = PreparedFamily::new(&ctx, family, jobs_id, consts_id).unwrap();
        let transcript = tape();
        let start = EndState::capture(&transcript).unwrap();
        let t0 = DeviceTelemetry::local();
        let direct = declaration
            .prepare(
                &ctx,
                &fixture.native.inputs(),
                &rows,
                Some((&program, &work)),
            )
            .unwrap()
            .run(&start, &fixture.values)
            .unwrap();
        let direct_launches = DeviceTelemetry::local().since(t0).launches;

        let t0 = DeviceTelemetry::local();
        let pre = declaration
            .prelaunch_round0_table(
                &ctx,
                &fixture.native.inputs(),
                &rows,
                &transcript,
                &fixture.values,
            )
            .unwrap();
        assert_eq!(DeviceTelemetry::local().since(t0).launches, 3);
        let prepared = declaration
            .prepare_with_prelaunched(&ctx, &rows, Some((&program, &work)), pre)
            .unwrap();
        let t0 = DeviceTelemetry::local();
        let early = prepared.run(&start, &fixture.values).unwrap();
        let early_launches = DeviceTelemetry::local().since(t0).launches;
        assert_eq!(early_launches + 3, direct_launches);
        assert_eq!(early.records.rounds, direct.records.rounds);
        assert_eq!(early, direct);

        let mut other = tape();
        other.append(&1u64);
        let other_start = EndState::capture(&other).unwrap();
        let t0 = DeviceTelemetry::local();
        let second = prepared.run(&other_start, &fixture.values).unwrap();
        let second_launches = DeviceTelemetry::local().since(t0).launches;
        assert_eq!(second_launches, direct_launches);
        drop(prepared);

        let direct_other = declaration
            .prepare(
                &ctx,
                &fixture.native.inputs(),
                &rows,
                Some((&program, &work)),
            )
            .unwrap()
            .run(&other_start, &fixture.values)
            .unwrap();
        assert_ne!(direct_other.records.rounds[0], direct.records.rounds[0]);
        assert_eq!(second.records.rounds, direct_other.records.rounds);
        assert_eq!(second, direct_other);

        let pre = declaration
            .prelaunch_round0_table(
                &ctx,
                &fixture.native.inputs(),
                &rows,
                &transcript,
                &fixture.values,
            )
            .unwrap();
        let prepared = declaration
            .prepare_with_prelaunched(&ctx, &rows, Some((&program, &work)), pre)
            .unwrap();
        let t0 = DeviceTelemetry::local();
        let mismatch = prepared.run(&other_start, &fixture.values).unwrap();
        let mismatch_launches = DeviceTelemetry::local().since(t0).launches;
        assert_eq!(mismatch_launches, direct_launches);
        assert_eq!(mismatch.records.rounds, direct_other.records.rounds);
        assert_eq!(mismatch, direct_other);
        drop(prepared);

        let mut wrong_inputs = fixture.inputs.clone();
        if let Some(last) = wrong_inputs.last_mut() {
            *last = F128::from_raw(last.to_raw() ^ 1);
        }
        let claims = fixture.schedule.batch_claim().unwrap().inputs;
        let mut wrong_slots = vec![None; fixture.schedule.slot_counts().0 as usize];
        for (k, &value) in wrong_inputs.iter().enumerate() {
            wrong_slots[claims.start as usize + k] = Some(value);
        }
        let mut wrong_values = Values::new(wrong_slots, Vec::new());
        wrong_values
            .mark_derived(ValueRange {
                start: claims.start,
                len: (MEMBERS + 1) as u32,
            })
            .unwrap();
        let pre = declaration
            .prelaunch_round0_table(
                &ctx,
                &fixture.native.inputs(),
                &rows,
                &transcript,
                &wrong_values,
            )
            .unwrap();
        let prepared = declaration
            .prepare_with_prelaunched(&ctx, &rows, Some((&program, &work)), pre)
            .unwrap();
        let t0 = DeviceTelemetry::local();
        let recomputed = prepared.run(&start, &fixture.values).unwrap();
        let values_launches = DeviceTelemetry::local().since(t0).launches;
        assert_eq!(values_launches, direct_launches);
        assert_eq!(recomputed.records.rounds, direct.records.rounds);
        assert_eq!(recomputed, direct);
    }
}
