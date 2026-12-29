use super::*;
#[cfg(feature = "cuda")]
use binary_jolt_prover::prover::ClearSends;

#[cfg(feature = "cuda")]
pub(super) type Proved = (BatchProof<BitsColumns>, Vec<F128>);

// keep: (e) preparing a foreign row lease or a partial sheet fails before the first upload
#[cfg(all(feature = "test-utils", not(feature = "cuda")))]
#[test]
fn native_resident_row_preparation_checks_context_and_shape() {
    let synthetic = Synthetic::new(4, (20, 20), 13);
    let mut shape = Shape::new(4, 2, Vec::new());
    let rows = shape.table(64, 0..=0).unwrap();
    let declaration = NativesDeclaration::new_with_resident_rows(
        &mut shape,
        synthetic.schedule(),
        &synthetic.layout,
        0..=0,
    )
    .unwrap();
    assert!(declaration.row_id.is_none());
    let ctx = ProofContext::unsubmitted(&shape).unwrap();
    let foreign = ProofContext::unsubmitted(&shape).unwrap();
    for table in [
        ctx.reserve(rows, 33).unwrap(),
        foreign.reserve(rows, 64).unwrap(),
    ] {
        assert!(matches!(
            declaration.prepare_with_resident_rows(&ctx, &synthetic.inputs(), &table),
            Err(ScheduleError::Op {
                op_index: 0,
                kind: Failure::TableShape
            })
        ));
    }
}

// keep: (e) the core refuses read-only, short, mis-sized and overlapping tables and another log T
#[test]
fn natives_core_refuses_bad_tables() {
    let synthetic = Synthetic::new(4, (20, 20), 3);
    let schedule = synthetic.schedule();
    let layout = NativesLayout::new(&synthetic.layout, 4).unwrap();
    let plan = NativesPlan::new(&schedule, layout.clone()).unwrap();
    let constants = constants(&layout, &synthetic.inputs()).unwrap();
    let arena = FakeRegions::default();
    let good = tables(&arena, &layout, &constants, &synthetic.rows);
    assert!(NativesCore::new(&plan, good).is_ok());
    let short = |region: Region| Region {
        fields: region.fields - 1,
        ..region
    };
    let sealed = |region: Region| Region {
        read_only: true,
        ..region
    };
    let bad = [
        NativesRegions {
            a: sealed(good.a),
            ..good
        },
        NativesRegions {
            scratch: sealed(good.scratch),
            ..good
        },
        NativesRegions {
            b: short(good.b),
            ..good
        },
        NativesRegions {
            scratch: short(good.scratch),
            ..good
        },
        NativesRegions {
            rows: short(good.rows),
            ..good
        },
        NativesRegions {
            consts: short(good.consts),
            ..good
        },
        NativesRegions { b: good.a, ..good },
    ];
    for (k, regions) in bad.into_iter().enumerate() {
        assert!(NativesCore::new(&plan, regions).is_err(), "case {k}");
    }
    let other = NativesLayout::new(&synthetic.layout, 5).unwrap();
    assert!(NativesPlan::new(&schedule, other).is_err());
}

// keep: (e) a step refuses an op the plan does not hold, a pending draw and an unleased table before any launch
#[test]
fn natives_steps_refuse_foreign_ops_and_pending_draws() {
    let synthetic = Synthetic::new(4, (20, 20), 6);
    let layout = NativesLayout::new(&synthetic.layout, 4).unwrap();
    let plan = NativesPlan::new(&synthetic.schedule(), layout.clone()).unwrap();
    let schedule = plan.lowered();
    let arena = FakeRegions::default();
    let constants = constants(&layout, &synthetic.inputs()).unwrap();
    let regions = tables(&arena, &layout, &constants, &synthetic.rows);
    let core = NativesCore::new(&plan, regions).unwrap();
    let noop = Noop::default();
    let draws = arena.region(MEMBERS + MAX_ROUNDS);
    let out = arena.region(SHEET_COLUMNS);
    let step = |index: usize, drawn: usize| Step {
        index,
        op: schedule.ops()[index],
        draws,
        drawn,
        out,
        omitted: None,
    };
    let round = plan.steps()[2].index;
    let terminal = plan.steps().last().unwrap().index;
    let refuse = |step: Step, failure: Failure| {
        assert_eq!(core.enqueue(&step, &noop), Err(failure));
    };
    let foreign = (0..schedule.ops().len())
        .find(|index| plan.step_for(*index, schedule.ops()[*index]).is_err())
        .unwrap();
    refuse(step(foreign, MEMBERS + 4), Failure::Sink);
    refuse(
        Step {
            op: schedule.ops()[terminal],
            ..step(round, MEMBERS + 4)
        },
        Failure::TableShape,
    );
    refuse(step(round, MEMBERS + 1), Failure::UnsetValue);
    refuse(step(terminal, MEMBERS + 3), Failure::UnsetValue);
    refuse(
        Step {
            omitted: Some(regions.b),
            ..step(round, MEMBERS + 4)
        },
        Failure::Sink,
    );
    assert_eq!(noop.0.get(), 0);
}

// keep: (e) the plan refuses a schedule that differs from the recorder's at any op, slot count or degree, even where every round step still matches
#[test]
fn natives_plan_refuses_altered_schedules() {
    let synthetic = Synthetic::new(4, (20, 20), 8);
    let schedule = synthetic.schedule();
    let layout = NativesLayout::new(&synthetic.layout, 4).unwrap();
    let plan = NativesPlan::new(&schedule, layout.clone()).unwrap();
    let ops = schedule.ops();
    let (counts, claim) = (schedule.slot_counts(), schedule.batch_claim());
    let edit = |index: usize, op: Op| {
        let mut ops = ops.to_vec();
        ops[index] = op;
        rebuild(&ops, counts, claim).unwrap()
    };
    let one = |start: u32| ValueRange { start, len: 1 };
    let first_column = (2 * MEMBERS + 4) as u32;
    let terminal = ops.len() - 1;
    let Op::Grind { bits, nonce } = ops[2 * MEMBERS + 1] else {
        unreachable!("round 0 grinds after its wire")
    };
    // Each keeps every round op at its index, so `step_for` alone admits it.
    let same_steps = [
        // The first input absorb reads the second claim's slot.
        edit(
            0,
            Op::Absorb {
                channel: Channel::Private,
                values: one(1),
                source: FieldSource::Slots,
            },
        ),
        // The first input absorb becomes a query-index draw into its slot.
        edit(
            0,
            Op::SqueezeIndices {
                count: 1,
                bits: 8,
                into: 0,
            },
        ),
        // The first two coefficients swap slots.
        edit(MEMBERS, Op::Squeeze { into: one(5) }),
        // Round 0 grinds at another difficulty.
        edit(
            2 * MEMBERS + 1,
            Op::Grind {
                bits: bits + 1,
                nonce,
            },
        ),
        // The input claims go out on the public channel.
        edit(
            1,
            Op::Absorb {
                channel: Channel::Public,
                values: one(1),
                source: FieldSource::Slots,
            },
        ),
    ];
    for (k, altered) in same_steps.iter().enumerate() {
        let rounds = (plan.steps().iter()).filter(|p| matches!(p.step, NativesStep::Round { .. }));
        for planned in rounds {
            let index = planned.index;
            assert!(
                plan.step_for(index, altered.ops()[index]).is_ok(),
                "case {k}"
            );
        }
        assert!(
            NativesPlan::new(altered, layout.clone()).is_err(),
            "case {k}"
        );
    }
    let mut extra = ops.to_vec();
    extra.push(Op::Label(&TAG));
    let mut private = ops.to_vec();
    private[terminal] = Op::Absorb {
        channel: Channel::Private,
        values: one(first_column + 255),
        source: FieldSource::Computed,
    };
    let (values, digests, nonces) = counts;
    let altered = [
        rebuild(&extra, counts, claim).unwrap(),
        rebuild(&private, counts, claim).unwrap(),
        rebuild(ops, (values + 1, digests, nonces), claim).unwrap(),
        rebuild(ops, (values, digests + 1, nonces), claim).unwrap(),
        // The columns as one grouped absorb, as the clear recorder records them.
        recorded(
            ClearSumcheckRecorder::<F128>::new(),
            &synthetic.batch,
            &synthetic.challenges,
            &synthetic.claims,
        ),
    ];
    for (k, altered) in altered.iter().enumerate() {
        assert!(
            NativesPlan::new(altered, layout.clone()).is_err(),
            "case {k}"
        );
    }
    // 8/30 has degree 8 at the same log T; the verifier fixes the width at 6 here.
    let wider = NativesLayout::new(&Layout::new(8, 30, 0).unwrap(), 4).unwrap();
    assert_ne!(wider.degree(), layout.degree());
    assert!(NativesPlan::new(&schedule, wider).is_err());
}

// keep: (c) the prover's ClaimRecorder records exactly the canonical schedule, each column absorbed alone on the public channel
#[test]
fn claim_recorder_schedule_is_canonical() {
    for (log_t, sizes) in [(1, (20, 20)), (3, (8, 30)), (5, (24, 14))] {
        let synthetic = Synthetic::new(log_t, sizes, 9);
        let schedule = synthetic.schedule();
        let layout = NativesLayout::new(&synthetic.layout, log_t).unwrap();
        assert_eq!(schedule, canonical(&layout), "log_t {log_t}");
        let (other, mut bad) = (Synthetic::new(log_t, sizes, 10), synthetic.inputs());
        bad.ram = &other.batch.ram_ra_product;
        assert!(constants(&layout, &bad).is_err());
        let mut claims = synthetic.claims.bits_reduction.clone();
        (bad, claims.bridge) = (synthetic.inputs(), None);
        bad.bits_claims = &claims;
        assert!(constants(&layout, &bad).is_err());
        // The device runs the columns as the one grouped absorb the clear recorder records.
        let plan = NativesPlan::new(&schedule, layout).unwrap();
        let grouped = recorded(
            ClearSumcheckRecorder::<F128>::new(),
            &synthetic.batch,
            &synthetic.challenges,
            &synthetic.claims,
        );
        assert_eq!(*plan.lowered(), grouped, "log_t {log_t}");
        let singles = (schedule.ops().iter())
            .filter(|op| {
                matches!(op, Op::Absorb { channel: Channel::Public, values, source: FieldSource::Computed } if values.len == 1)
            })
            .count();
        assert_eq!(singles, SHEET_COLUMNS);
    }
}

// keep: (c) one Auto run is one host launch of a graph whose nodes are counted in full, fewer than 100 at T26
#[test]
fn graph_nodes_count_every_kernel() {
    let bits = |layout: &NativesLayout| match canonical(layout).ops()[2 * MEMBERS + 1] {
        Op::Grind { bits, .. } => bits,
        _ => unreachable!("round 0 grinds after its wire"),
    };
    for (log_t, sizes) in [(3, (20, 20)), (9, (8, 30)), (26, (20, 20))] {
        let sheet = Layout::new(sizes.0, sizes.1, 0).unwrap();
        let layout = NativesLayout::new(&sheet, log_t).unwrap();
        let mut shape = Shape::new(log_t as u32, 1, Vec::new());
        let schedule = canonical(&layout);
        let declaration = NativesDeclaration::new(&mut shape, schedule, &sheet, 0..=0).unwrap();
        assert!(bits(&layout) != 0);
        // The prologue, each round's draw and the epilogue; each round's grind,
        // which absorbs its wire; setup, the rounds, point, columns and one copy.
        let nodes = GraphNodes {
            interpreter: log_t + 2,
            grind: log_t,
            native: log_t + 4 + log_t.min(12),
        };
        assert_eq!(declaration.graph_nodes(), nodes, "log_t {log_t}");
        // Each fused grind starts at its round's wire absorb.
        for span in
            (declaration.lowered.spans.iter()).filter(|s| matches!(s.step, Lowered::Grind(_)))
        {
            let first = declaration.plan.lowered().ops()[span.ops.start as usize];
            assert!(matches!(first, Op::AbsorbRound { .. }), "log_t {log_t}");
            assert_eq!(span.ops.len(), 2, "log_t {log_t}");
        }
    }
    let layout = NativesLayout::new(&Layout::new(20, 20, 0).unwrap(), 26).unwrap();
    let mut shape = Shape::new(26, 1, Vec::new());
    let declaration = NativesDeclaration::new(
        &mut shape,
        canonical(&layout),
        &Layout::new(20, 20, 0).unwrap(),
        0..=0,
    )
    .unwrap();
    let total = declaration.graph_nodes().total();
    assert_eq!(total, 28 + 26 + 42);
    assert!(total < 100, "{total} kernel nodes at T26");
}

/// The CPU backend, except that `runner` proves the native `reduce.cycles`
/// batch as a device backend would: after the prelude, from the native
/// transcript, returning the wire. It counts the batches.
#[cfg(feature = "cuda")]
struct Tap(Runner, Cell<usize>);

#[cfg(feature = "cuda")]
impl ProvingBackend for Tap {
    type Sink = ClearSends;
    type Oracle<S: BitsCommitmentProver> = S::DispatchState;
    type Resident = ();

    fn from_host_state<S: BitsCommitmentProver>(state: S::DispatchState) -> S::DispatchState {
        state
    }

    fn host_state<S: BitsCommitmentProver>(
        state: S::DispatchState,
    ) -> Result<S::DispatchState, S::DispatchState> {
        Ok(state)
    }

    fn reduce_cycles_stream<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        (transcript, wire): (&mut T, &mut Wire),
        inputs: ReduceCyclesInputs<'_>,
        families: impl FnOnce(&mut T) -> Result<Vec<TensorClaim>, BinaryJoltProverError>,
        host: impl FnOnce(
            Vec<TensorClaim>,
            &mut T,
            &mut CpuKernels<'_, D>,
        ) -> Result<(), BinaryJoltProverError>,
        _sends: &mut Self::Sink,
    ) -> Result<(BitsColumns, ReduceCyclesBatchOutput), BinaryJoltProverError> {
        let upstream = from_upstream(
            checked,
            inputs.router_slots,
            inputs.router_cycles,
            inputs.memory_read,
            inputs.memory_value,
            inputs.memory_bytecode,
        )?
        .with_bridge(inputs.bridge);
        let family_claims = families(transcript)?;
        let challenges =
            (upstream.batch.draw_challenges(transcript)).map_err(BinaryJoltVerifierError::from)?;
        host(family_claims, transcript, kernels)?;
        let claims = upstream.claims.concrete();
        let relations = (&upstream.batch, &claims, &challenges);
        let rows = inputs.witness.bits().unwrap();
        let native = transcript.integer_prover_transcript();
        let (proof, point) = (self.0)(
            checked.log_T(),
            checked.layout(),
            relations,
            rows,
            native,
            wire,
        );
        self.1.set(self.1.get() + 1);
        Ok((proof.values, ReduceCyclesBatchOutput { point }))
    }
}

/// Proves and verifies `statement` through `proving`, returning the proof's bytes.
#[cfg(feature = "cuda")]
fn prove(
    preprocessing: &ProverPreprocessing<WhirBits>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    proving: &impl ProvingBackend<Sink = ClearSends>,
) -> Vec<u8> {
    let backend = BinaryJoltBackend::optimized();
    let proof = prove_admitted_in(
        preprocessing,
        statement,
        witness,
        None,
        &backend,
        proving,
        &ParameterSet::default(),
        SourcePreparation::Cpu,
        |_| {},
    )
    .unwrap();
    let verifier = preprocessing.verifier();
    verify_proof(VerifyRequest::bytes(
        verifier,
        statement,
        &proof,
        ByteAdmission::Execution,
        Single::default(),
    ))
    .unwrap();
    proof
}

/// Requires `runner`'s proof bytes to equal the CPU's in each configuration:
/// RV64I, RV64IM and mask 63, which also proves under Keccak256 and Sha3-256
/// descriptors.
#[cfg(feature = "cuda")]
pub(super) fn matches_cpu(runner: Runner) {
    let (rv64i, m) = (Configuration::RV64I, Configuration::RV64I.with(Addon::M));
    let mask = Configuration::from_mask(63).unwrap();
    for configuration in [rv64i, m, mask] {
        let program = Program::CountingLoop;
        let (statement, preprocessing, witness, _) = program_words_fixture_with_facts(
            program,
            7,
            program.words(),
            3,
            ProgramMode::Committed,
            configuration,
        );
        let check = |preprocessing: &ProverPreprocessing<WhirBits>| {
            let cpu = prove(preprocessing, &statement, &witness, &CpuBackend);
            let tap = Tap(runner, Cell::new(0));
            let folded = prove(preprocessing, &statement, &witness, &tap);
            assert_eq!(tap.1.get(), 1, "one native batch");
            assert!(
                folded == cpu,
                "{configuration:?}: proof bytes differ from the CPU's"
            );
        };
        check(&preprocessing);
        for suite in HashSuite::ALL.into_iter().filter(|_| configuration == mask) {
            let r = rows::fixture_for(configuration, 2, suite).unwrap();
            let machine = MachineConfig {
                program: ProgramMode::Committed,
                isa: Isa::default(),
            };
            let descriptor = ProverPreprocessing::new_descriptor(
                preprocessing.bytecode().clone(),
                preprocessing.image(),
                machine,
                (),
                r.digest(),
                &Admission::admit(DescriptorPolicy::experimental(), &r.encode()).unwrap(),
                preprocessing.program().metadata().entry_pc,
            );
            check(&descriptor.unwrap());
        }
    }
}
