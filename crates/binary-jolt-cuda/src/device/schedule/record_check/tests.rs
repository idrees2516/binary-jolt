#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use super::{ScheduledCertificate, ScheduledOp};
use binary_jolt_arith::integer::placement::RecordPlacement;
use binary_jolt_arith::integer::MOpcode;
use binary_jolt_arith::{Addon, BitsRow, Configuration, Layout, ROW_WORDS};
use binary_jolt_prover::bitz::bridge::coverage::member;
use binary_jolt_verifier::bitz::bridge::coverage::{
    check_coverage, membership_phase, pointer_phase, RecordReduction, RegisteredCoverage,
};
use binary_jolt_verifier::grinding::{PhaseTable, VectorProver};
use binary_jolt_verifier::points::equality_table;
use binary_jolt_verifier::proof::RouterCycleValues;
use binary_jolt_verifier::transcript::recorded_fixture;
use jolt_field::F128;
use jolt_transcript::ClearDomain;
use std::ptr;

use crate::bitz::certificate::ScheduledPacket;

const ZERO: F128 = F128::from_raw(0);

fn advice_values(advice: F128) -> RouterCycleValues {
    RouterCycleValues {
        rs1_value: ZERO,
        rs2_value: ZERO,
        rd_pre_value: ZERO,
        imm: ZERO,
        fall_through_pc: ZERO,
        pc_plus_imm: ZERO,
        pc: ZERO,
        next_pc: ZERO,
        variant_bits: ZERO,
        variant: ZERO,
        advice: Some(advice),
        shift_kind: ZERO,
        pos_ra_0: ZERO,
        pos_ra_1: ZERO,
        ram_read_value: ZERO,
        access_kind: ZERO,
        inc: None,
        key_kind: ZERO,
        branch: ZERO,
        should_branch: ZERO,
        exit: None,
        ports: Default::default(),
        straddle: None,
    }
}

fn fixture_counts(
    counts_live: [u64; MOpcode::ALL.len()],
    counts_cap: [u64; MOpcode::ALL.len()],
    log_t: u32,
) -> (RecordPlacement, RecordReduction, Vec<BitsRow>) {
    let config = Configuration::RV64I.with(Addon::M);
    let layout = Layout::new_with_configuration(4, 5, 0, config).unwrap();
    let placement = RecordPlacement::new(&layout, log_t, &counts_cap, &[])
        .unwrap()
        .with_live_counts(&counts_live)
        .unwrap();
    let live = placement.live();
    let pointer = placement.pointer().unwrap();
    let (_, rects) = placement.record_rects().unwrap();
    let mut rows = vec![[0; ROW_WORDS]; 1 << placement.geometry().log_rows()];
    let cycles = (0..live).map(|rank| 1 + 17 * rank).collect::<Vec<_>>();
    for (rank, &cycle) in cycles.iter().enumerate() {
        for (chunk, digit) in pointer.digit_iter(cycle).unwrap().enumerate() {
            if let Some((column, row)) = pointer
                .packed_cell(&rects, rank as u64, chunk, digit)
                .unwrap()
            {
                rows[row as usize][column / 64] |= 1 << (column % 64);
            }
        }
    }

    let r_bit = (21..27).map(F128::from_raw).collect::<Vec<_>>();
    let r_cycles = (31..31 + u128::from(log_t))
        .map(F128::from_raw)
        .collect::<Vec<_>>();
    let eq = equality_table(&r_cycles).unwrap();
    let cycle_values = cycles.iter().map(|&cycle| eq[cycle as usize]);
    let coverage = cycle_values.clone().sum();
    let mut tape = recorded_fixture(b"record check host parity");
    let phases = PhaseTable::for_phases(membership_phase(&placement)).unwrap();
    let mut vectors = VectorProver::for_statement(phases.planned_phases());
    let registered =
        RegisteredCoverage::register(&ClearDomain, &placement, &[], (&mut tape, &mut vectors))
            .unwrap();
    let phases =
        PhaseTable::for_phases(pointer_phase(&placement, registered.gathers().len())).unwrap();
    let mut vectors = VectorProver::for_statement(phases.planned_phases());
    let pushed = registered
        .gathers()
        .iter()
        .map(|gather| {
            cycle_values
                .clone()
                .enumerate()
                .map(|(rank, eq)| {
                    let record = (0..placement.log_records().unwrap())
                        .map(|bit| F128::from_raw(((rank >> bit) & 1) as u128))
                        .collect::<Vec<_>>();
                    gather.omega.evaluate(&record, &r_bit).unwrap() * eq
                })
                .sum()
        })
        .collect::<Vec<_>>();
    let bound = check_coverage(
        &mut ClearDomain,
        &placement,
        (&[coverage], &[coverage]),
        (&advice_values(coverage), None),
        &mut tape,
    )
    .unwrap();
    let [reduction] = registered
        .prepare(
            &ClearDomain,
            &pushed,
            bound,
            &r_bit,
            &r_cycles,
            (&mut tape, &mut vectors),
        )
        .unwrap()
        .try_into()
        .unwrap();
    (placement, reduction, rows)
}

fn fixture(live: u64, capacity: u64, log_t: u32) -> (RecordReduction, Vec<BitsRow>) {
    let counts = |n| MOpcode::ALL.map(|opcode| if opcode == MOpcode::MUL { n } else { 0 });
    let (_, reduction, rows) = fixture_counts(counts(live), counts(capacity), log_t);
    (reduction, rows)
}

fn launch(args: &ScheduledCertificate, op: ScheduledOp) {
    extern "C" {
        fn binary_jolt_scheduled_certificate_host(
            args: *const ScheduledCertificate,
            op: ScheduledOp,
        );
    }
    // SAFETY: every pointer names the live fixture rows, packet, bank,
    // challenge or reply allocation for this synchronous call.
    unsafe { binary_jolt_scheduled_certificate_host(args, op) }
}

fn bytes(fields: &[F128]) -> Vec<u8> {
    fields
        .iter()
        .flat_map(|field| field.to_raw().to_le_bytes())
        .collect()
}

// keep: (d) the scheduled CUDA arithmetic preserves CPU round and endpoint bytes for singleton and padded M records
#[test]
fn packed_record_check_matches_cpu_wire_bytes() {
    for (live, capacity, log_t) in [
        (1, 1, 9),
        (2, 2, 9),
        (4, 4, 9),
        (7, 8, 10),
        (13, 15, 9),
        (1, 2, 1),
    ] {
        let (reduction, rows) = fixture(live, capacity, log_t);
        let mut cpu = member(&reduction, &rows).unwrap();
        let packet = ScheduledPacket::new(&reduction, rows.len()).unwrap();
        let offsets = packet
            .offsets
            .map(|offset| packet.fields.as_ptr().wrapping_add(offset).addr() as u64);
        let rounds = cpu.num_rounds();
        let outputs = reduction.certificate().read_count();
        if log_t == 1 {
            assert_eq!(outputs, 2);
        }
        let columns = outputs + 3;
        let degree = reduction.shape().relation().masked_degree();
        let original = 1 << rounds;
        let mut banks = [1, 2].map(|shift| vec![ZERO; columns * (original >> shift)]);
        let challenges = (0..rounds)
            .map(|round| F128::from_raw(0x1234_5678_9abc_def0_abcd_1234_5ef6_1200 + round as u128))
            .collect::<Vec<_>>();
        let coefficient = F128::from_raw(0x1401_f00d_baac_12de_1efa_1939_000d_1996);
        let args = |count, source| {
            ScheduledCertificate::new(
                rows.as_ptr().addr() as u64,
                offsets,
                [original, count],
                columns as u32,
                degree as u8,
                source,
            )
        };
        let mut claim = cpu.input_claim();
        let mut source = ptr::null();
        let mut bind = None;
        for (round, challenge) in challenges.iter().enumerate() {
            let width = original >> round;
            if let Some(previous) = round.checked_sub(1) {
                let mut fold = args(width * 2, source);
                fold.target = banks[previous % 2].as_mut_ptr().cast();
                fold.challenge = ptr::from_ref(&challenges[previous]).cast();
                launch(&fold, ScheduledOp::Bind);
                source = fold.target.cast_const();
            }
            let poly = cpu.prove_round(bind, round, claim).unwrap();
            let coefficients = poly.coefficients();
            let expected = std::iter::once(0)
                .chain(2..=degree)
                .chain(std::iter::once(1))
                .map(|slot| coefficient * coefficients.get(slot).copied().unwrap_or(ZERO))
                .collect::<Vec<_>>();
            let mut reply = vec![ZERO; degree + 1];
            let mut check = args(width, source);
            check.out = reply.as_mut_ptr().cast();
            check.coefficient = ptr::from_ref(&coefficient).cast();
            launch(&check, ScheduledOp::Round);
            assert_eq!(
                bytes(&reply),
                bytes(&expected),
                "live {live}, round {round}"
            );
            claim = poly.evaluate(*challenge);
            bind = Some(*challenge);
        }
        let mut read = args(original.min(2), source);
        if let Some(challenge) = challenges.last() {
            cpu.finish_rounds(*challenge).unwrap();
            read.challenge = ptr::from_ref(challenge).cast();
        }
        let mut reply = vec![ZERO; outputs];
        let split = outputs / 2;
        for range in [0..split, split..outputs] {
            read.first = range.start as u32;
            read.count = range.len() as u32;
            read.out = reply[range].as_mut_ptr().cast();
            launch(&read, ScheduledOp::Outputs);
        }
        assert_eq!(
            bytes(&reply),
            bytes(&cpu.output_claims().unwrap()),
            "live {live}"
        );
        assert_eq!(
            reduction
                .terminal(&reply, &mut ClearDomain, &challenges)
                .unwrap()
                .affine,
            claim,
            "live {live}",
        );
    }
}
