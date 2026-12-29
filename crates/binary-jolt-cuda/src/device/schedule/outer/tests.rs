use super::{Region, Table};

impl Table for Region {
    fn region(self) -> Region {
        self
    }
}

#[cfg(feature = "cuda")]
#[expect(clippy::unwrap_used, reason = "fixture failures fail the test")]
mod leases {
    use super::super::*;
    use crate::device::schedule::{SchedulePlan, TailMode};
    use crate::device::{Device, Shape};
    use binary_jolt_transcript::schedule::{extract, Channel, ClaimChannels, EndState};
    use binary_jolt_verifier::stages::spartan::lane::{
        SpartanLaneBatchInputClaims, SpartanLaneBatchSumchecks,
    };
    use jolt_sumcheck::ClearSumcheckRecorder;
    use jolt_transcript::{protocol_tag, TAG_BYTES};

    const TAG: [u8; TAG_BYTES] = protocol_tag(b"folded spartan outer");

    fn tape() -> ProverState<LaneKeccak> {
        ProverState::new_with_seed(&TAG.into(), &7u64, [0; 32])
    }

    fn field(seed: u64) -> F128 {
        let mix = |x: u64| x.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29) ^ x;
        F128::from_raw(u128::from(mix(seed)) << 64 | u128::from(mix(!seed)))
    }

    fn schedule(log_t: usize, placeholder: F128) -> Schedule {
        let batch = SpartanLaneBatchSumchecks::for_geometry(log_t).unwrap();
        let challenges = batch.draw_challenges(&mut tape()).unwrap();
        let inputs = SpartanLaneBatchInputClaims {
            spartan_outer: Default::default(),
        };
        let channels = ClaimChannels {
            inputs: Channel::Private,
            outputs: Channel::Public,
        };
        let degrees = batch.degree_schedule().unwrap();
        let recorder = ClearSumcheckRecorder::<F128>::new();
        extract(
            recorder,
            channels,
            &degrees,
            &[placeholder; OUTPUTS],
            |rec, tape| {
                batch
                    .begin_batch(&inputs, &challenges, rec, tape)
                    .map(|(head, _)| head)
            },
        )
        .unwrap()
    }

    /// A row producer that enqueues nothing.
    struct Idle;

    impl Producer for Idle {
        fn enqueue(&self, _: ProducerStep<'_>) -> Result<(i32, u8), Failure> {
            Ok((SUCCESS, DEGREE as u8))
        }
    }

    /// Forwards the steps from op `from` on, leasing only `inputs`.
    struct Forwarding<'a, P> {
        inner: &'a P,
        inputs: Vec<&'a DeviceTable<F128>>,
        from: usize,
    }

    impl<P: Producer> Producer for Forwarding<'_, P> {
        fn inputs(&self) -> &[&DeviceTable<F128>] {
            &self.inputs
        }

        fn enqueue(&self, step: ProducerStep<'_>) -> Result<(i32, u8), Failure> {
            if step.index() < self.from {
                Idle.enqueue(step)
            } else {
                self.inner.enqueue(step)
            }
        }
    }

    // keep: (e) a forwarded step whose leases omit a bank column is refused before its launch
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn folded_outer_refuses_an_unleased_bank_column() {
        let log_t = 3;
        let schedule = schedule(log_t, F128::default());
        let plan = OuterPlan::new(&schedule, log_t).unwrap();
        let tau: Vec<_> = (0..(LANE_ROW_VARIABLES + log_t) as u64)
            .map(field)
            .collect();
        let (equality, windows) = plan.cycle_equality(&tau).unwrap();
        let mut fields = vec![None; schedule.slot_counts().0 as usize];
        fields[schedule.batch_claim().unwrap().inputs.start as usize] = Some(F128::default());
        let values = Values::new(fields, Vec::new());

        let mut shape = Shape::new(log_t as u32, 1, Vec::new());
        let mut contents = vec![vec![F128::default(); 1 << log_t]; 6];
        contents.extend([tau, equality, vec![F128::default(); SCRATCH_FIELDS]]);
        let ids: Vec<_> = contents
            .iter()
            .map(|values| shape.table::<F128>(values.len(), 0..=0).unwrap())
            .collect();
        let lowered = SchedulePlan::new(&mut shape, schedule).unwrap();
        let device = Device::new(0, &shape).unwrap();
        let ctx = device.begin().unwrap();
        let tables: Vec<_> = ids
            .into_iter()
            .zip(&contents)
            .map(|(id, values)| DeviceTable::from_host(&ctx, id, values).unwrap())
            .collect();
        let [a0, a1, a2, b0, b1, b2, tau, eq, scratch]: [DeviceTable<F128>; 9] =
            tables.try_into().unwrap();
        let banks = OuterTables {
            a: [&a0, &a1, &a2],
            b: [&b0, &b1, &b2],
            tau: &tau,
            eq: &eq,
            scratch: &scratch,
        };
        let folded = FoldedOuter::new(Idle, &plan, banks, windows, &[]).unwrap();
        let prepared = lowered.prepare(&ctx).unwrap();

        let first = |want: fn(&OuterStep) -> bool| {
            plan.steps()
                .iter()
                .find_map(|(index, step)| want(step).then_some(*index))
                .unwrap()
        };
        // The first fused cycle round reads `a` and writes `b`. With three
        // cycle rounds, the terminal reads bank `b`.
        for (from, omitted) in [
            (
                first(|s| matches!(s, OuterStep::Cycle { cycle, .. } if *cycle == DECODED_CYCLES)),
                &b2,
            ),
            (first(|s| matches!(s, OuterStep::Terminal { .. })), &b0),
        ] {
            let run = |omit: Option<&DeviceTable<F128>>| {
                let inputs = folded
                    .inputs()
                    .iter()
                    .copied()
                    .filter(|&table| !omit.is_some_and(|omit| ptr::eq(omit, table)))
                    .collect();
                let producer = Forwarding {
                    inner: &folded,
                    inputs,
                    from,
                };
                prepared.run(&EndState::default(), &values, &producer, TailMode::PerRound)
            };
            let leased = run(None);
            assert!(leased.is_ok(), "op {from}: {leased:?}");
            let refused = run(Some(omitted));
            assert!(
                matches!(
                    refused,
                    Err(ScheduleError::Op { op_index, kind: Failure::Sink }) if op_index == from
                ),
                "op {from}: {refused:?}"
            );
        }
    }
}
