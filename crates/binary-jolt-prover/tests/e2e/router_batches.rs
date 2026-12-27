//! Independent machine and cube oracles for the two router batches.
use super::routes::{bit, fetched, lane_claims, point, selector, source};
use crate::support::{self, narrow};
use binary_jolt_prover::recorder::{ClaimRecorder, Steps};
use binary_jolt_transcript::ScriptedLaneInspection;
use binary_jolt_verifier::error::{BinaryJoltVerifierError, ProofDecodeError};
use binary_jolt_verifier::stages::router::cycles::ports::PortLinks;

use binary_jolt_arith::Layout;
use binary_jolt_prover::plane::BinaryJoltPlane;
use binary_jolt_prover::plane::BinaryJoltWitness;
use binary_jolt_prover::stages::StageProver;
use binary_jolt_prover::stages::{
    router::cycles::{RouterCyclesBatchKernels, RouterCyclesBatchSumchecks},
    router::slots::{RouterSlotsBatchKernels, RouterSlotsBatchSumchecks},
};
use binary_jolt_prover::state::BinaryProofState;
use binary_jolt_verifier::bitz::bridge::slots::{Slots, SlotsShape};
use binary_jolt_verifier::claims::{
    router_cycle::{
        RouterCycleBranchInputClaims, RouterCycleCompareInputClaims, RouterCycleMemoryInputClaims,
        RouterCycleShiftInputClaims, RouterCycleVariantInputClaims,
    },
    router_short_lane::RouterShortLaneInputClaims,
};
use binary_jolt_verifier::ids::Router;
use binary_jolt_verifier::points::{eq_index, to_high_to_low};
use binary_jolt_verifier::proof::stream::Stream;
use binary_jolt_verifier::proof::LinkPresence;
use binary_jolt_verifier::public::routes::{RouteTensors, ROUTERS};
use binary_jolt_verifier::stages::engine::{self, Decoded, Evidence, Instance};
use binary_jolt_verifier::stages::router::cycles::verify::Inputs as CycleInputs;
use binary_jolt_verifier::stages::router::cycles::{ports::PortLinkDraws, read_links, CyclesShape};
use binary_jolt_verifier::stages::router::slots as router_slots;
use binary_jolt_verifier::stages::spartan::lane::LANE_ROW_VARIABLES;
use binary_jolt_verifier::stages::{
    router::cycles::RouterCyclesBatchInputClaims,
    router::slots::{
        RouterSlotsBatchInputClaims, RouterSlotsBatchInputPoints, RouterSlotsBatchOutputClaims,
    },
};
use binary_jolt_verifier::statement::FamilyDescriptor;
use binary_jolt_verifier::verifier::verify_cycles;
use jolt_kernels::KernelContext;
use jolt_poly::Polynomial;
use jolt_sumcheck::{BatchPrelude, DegreeSchedule, SequentialRounds};
use jolt_transcript::{ClearDomain, FieldTranscript};

use binary_jolt_verifier::transcript::{recorded_fixture, RecordedTranscript};
use jolt_sumcheck::CompressedSumcheckProof;
use jolt_verifier::stages::relations::ConcreteSumcheck;
use jolt_verifier::VerifierError;
use rand::{rngs::StdRng, SeedableRng};
use std::sync::Arc;

use binary_jolt_prover::key::StaticBytecode;
use common::constants::RAM_START_ADDRESS;
use jolt_field::{One, Ring, Zero, F128};

fn scalar(value: bool) -> F128 {
    F128::from_u64(u64::from(value))
}
// These slot lists are the test's literal cube domains of the routers.
fn domains(router: Router) -> (&'static [usize], &'static [usize], &'static [usize]) {
    match router {
        Router::Variant => (
            &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
            &[10, 11, 12, 13, 14, 15],
            &[16],
        ),
        Router::Shift => (
            &[0, 1, 2, 3, 4, 5],
            &[6, 7, 8, 9, 10, 11, 12, 13, 14],
            &[15, 16],
        ),
        Router::Memory => (
            &[0, 1, 2, 3, 4, 5, 9],
            &[6, 7, 8, 11, 12, 13, 14],
            &[10, 15, 16],
        ),
        Router::Compare => (
            &[0, 1, 2, 3, 4, 5, 12, 13],
            &[6, 7, 8, 9, 10, 11, 14, 15, 16],
            &[],
        ),
        Router::Branch => (
            &[0, 1, 2, 3, 4, 5, 6],
            &[],
            &[7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
        ),
    }
}
fn source_at(witness: &BinaryJoltWitness, router: Router, x: &[F128], cycle: usize) -> F128 {
    let (slots, _, _) = domains(router);
    let p: Vec<_> = slots.iter().map(|&k| x[k]).collect();
    (0..1 << slots.len())
        .filter(|&s| {
            source(
                router,
                witness.layout(),
                fetched(witness, cycle),
                &witness.bits()[cycle],
                &witness.cycle_words(cycle).unwrap(),
                s,
                (0, 0),
            )
        })
        .map(|s| eq_index(&p, s).unwrap())
        .sum()
}
fn select_at(witness: &BinaryJoltWitness, router: Router, x: &[F128], cycle: usize) -> F128 {
    let (_, slots, _) = domains(router);
    let p: Vec<_> = slots.iter().map(|&k| x[k]).collect();
    let variant = fetched(witness, cycle).variant.unwrap();
    (0..1 << slots.len())
        .filter(|&h| selector(router, witness.layout(), variant, &witness.bits()[cycle], h))
        .map(|h| eq_index(&p, h).unwrap())
        .sum()
}
fn evaluate(values: Vec<F128>, point: &[F128]) -> F128 {
    Polynomial::new(values).evaluate(&to_high_to_low(point))
}
fn word_at(word: u64, p: &[F128]) -> F128 {
    (0..64)
        .filter(|i| (word >> i) & 1 != 0)
        .map(|i| eq_index(p, i).unwrap())
        .sum()
}
fn position_at(witness: &BinaryJoltWitness, cycle: usize, digit: usize, x: &[F128]) -> F128 {
    let full = witness.layout().pos_ra()[digit].full(&witness.bits()[cycle]);
    (0..8)
        .filter(|k| (full >> k) & 1 != 0)
        .map(|k| eq_index(&x[6 + 3 * digit..9 + 3 * digit], k).unwrap())
        .sum()
}
fn kind_at(witness: &BinaryJoltWitness, cycle: usize, router: Router, x: &[F128]) -> F128 {
    let v = fetched(witness, cycle).variant.unwrap();
    let (index, p) = match router {
        Router::Variant => (witness.layout().configuration().selector(v), &x[10..16]),
        Router::Shift => (v.shift().map(|s| s.kind.index()), &x[12..15]),
        Router::Memory => (
            v.access().and_then(|a| a.kind).map(|k| k.index()),
            &x[11..15],
        ),
        Router::Compare => (v.key_kind().map(|k| k.index()), &x[14..17]),
        Router::Branch => return scalar(v.branch().is_some()),
    };
    index.map_or(F128::zero(), |i| eq_index(p, i).unwrap())
}
fn terminal_selector(witness: &BinaryJoltWitness, router: Router, x: &[F128], r3: &[F128]) -> F128 {
    let n = witness.bits().len();
    let kind = evaluate((0..n).map(|j| kind_at(witness, j, router, x)).collect(), r3);
    let low = || evaluate((0..n).map(|j| position_at(witness, j, 0, x)).collect(), r3);
    let high = || evaluate((0..n).map(|j| position_at(witness, j, 1, x)).collect(), r3);
    match router {
        Router::Variant => kind,
        Router::Shift | Router::Compare => kind * low() * high(),
        Router::Memory => kind * low(),
        Router::Branch => {
            kind * evaluate(
                witness
                    .bits()
                    .iter()
                    .map(|bits| scalar(bit(bits, witness.layout().should_branch())))
                    .collect(),
                r3,
            )
        }
    }
}
/// Replays a native structured `router.slots` proof on the engine.
pub(crate) fn replay_slots(
    batch: &RouterSlotsBatchSumchecks<F128>,
    inputs: &RouterSlotsBatchInputClaims<F128>,
    (claims, rounds): (
        &RouterSlotsBatchOutputClaims<F128>,
        &CompressedSumcheckProof<F128>,
    ),
    transcript: &mut RecordedTranscript,
) -> Result<router_slots::Output, BinaryJoltVerifierError> {
    let v = router_slots::verify::values(&claims.clone().into());
    let fields = vec![v.variant, v.shift, v.memory, v.compare, v.branch];
    let geometry = batch.geometry()?;
    let mut evidence = Decoded::admitted("router.slots", transcript, rounds, fields, &geometry)?;
    let challenges = batch.draw_challenges(evidence.transcript())?;
    let slots = Slots {
        batch,
        inputs: inputs.router_short.clone(),
        challenges: challenges.router_short,
        shape: &SlotsShape::default(),
        gathers: &[],
    };
    let checked = engine::verify(Instance::new(&slots)?, &mut evidence, &mut ClearDomain)?;
    let claims = RouterSlotsBatchOutputClaims {
        router_short: checked.outputs,
    };
    Ok(router_slots::Output::new(claims, checked.points).unwrap())
}

/// The fields as the proof stream carries them.
fn encode(fields: &[F128]) -> Vec<u8> {
    fields
        .iter()
        .flat_map(|field| field.to_raw().to_le_bytes())
        .collect()
}

/// Rounds from a structured proof and sent fields from a byte stream, so
/// that a cut fails at the read that runs out.
struct Streamed<'p, T>(Decoded<'p, T>, Stream<'p>);

impl<T: FieldTranscript<F128>> Evidence<ClearDomain> for Streamed<'_, T> {
    type Transcript = T;

    fn transcript(&mut self) -> &mut T {
        self.0.transcript()
    }

    fn fields(
        &mut self,
        width: usize,
        fields: &mut Vec<F128>,
    ) -> Result<(), BinaryJoltVerifierError> {
        fields.extend(self.1.vector(width)?);
        Ok(())
    }

    fn admit(&self, batch: &BatchPrelude<F128>) -> Result<(), BinaryJoltVerifierError> {
        self.0.admit(batch)
    }

    fn bind_inputs(&mut self, fields: &[F128]) {
        self.0.bind_inputs(fields);
    }

    fn draw(&mut self, stage: &str) -> Result<F128, BinaryJoltVerifierError> {
        self.0.draw(stage)
    }

    fn mismatch(&self, batch: BinaryJoltVerifierError) -> BinaryJoltVerifierError {
        self.0.mismatch(batch)
    }

    fn rounds(
        &mut self,
        stage: &'static str,
        schedule: &DegreeSchedule,
        claim: F128,
        domain: &mut ClearDomain,
    ) -> Result<(Vec<F128>, F128), BinaryJoltVerifierError> {
        self.0.rounds(stage, schedule, claim, domain)
    }

    fn exhausted(&self) -> Result<(), BinaryJoltVerifierError> {
        self.0.exhausted()
    }
}

/// Returns whether the cycle tamper, cut and alias cases ran, which need a
/// shift in the trace.
fn prove_router_batches(witness: &BinaryJoltWitness) -> bool {
    let mut rng = StdRng::seed_from_u64(0x033a_033b);
    let rho_1 = point(&mut rng, LANE_ROW_VARIABLES);
    let r1 = point(&mut rng, witness.bits().len().ilog2() as usize);
    let routes = Arc::new(RouteTensors::lane(witness.layout(), false).unwrap());
    let short = RouterSlotsBatchSumchecks::new(
        rho_1.clone(),
        r1.clone(),
        Arc::clone(&routes),
        witness.layout(),
    )
    .unwrap();
    let [az, bz, cz] = lane_claims(witness, &rho_1, &r1);
    let inputs = RouterSlotsBatchInputClaims {
        router_short: RouterShortLaneInputClaims { az, bz, cz },
    };
    let input_points = RouterSlotsBatchInputPoints {
        router_short: short.router_short.input_points(),
    };
    let mut prover = recorded_fixture(b"rv64i-router-batches");
    let mut verifier = recorded_fixture(b"rv64i-router-batches");
    let challenges = short.draw_challenges(&mut prover).unwrap();
    let proof = short
        .prove(
            &mut KernelContext::<_, _, BinaryJoltPlane, _>::with_plane(
                &RouterSlotsBatchKernels::default(),
                Box::new(narrow(witness).plane_view()),
                BinaryProofState::for_witness(narrow(witness)).unwrap(),
            ),
            &mut SequentialRounds,
            &inputs,
            &input_points,
            &challenges,
            ClaimRecorder::new(Steps::skip_inputs("router.slots", 1)),
            &mut prover,
        )
        .unwrap();
    let wire = (&proof.output_claims, &proof.recorded.proof);
    let output = replay_slots(&short, &inputs, wire, &mut verifier).unwrap();
    assert_eq!(prover.state(), verifier.state());
    let mut tampered = proof.output_claims.clone();
    tampered.router_short.shift += F128::one();
    let mut fresh = recorded_fixture(b"rv64i-router-batches");
    assert!(matches!(
        replay_slots(&short, &inputs, (&tampered, wire.1), &mut fresh),
        Err(BinaryJoltVerifierError::TerminalMismatch {
            batch: "router.slots"
        })
    ));
    let mut x = vec![F128::zero(); 17];
    let p = &proof.output_points.router_short;
    let values = &proof.output_claims.router_short;
    for (router, restricted) in ROUTERS
        .into_iter()
        .zip([&p.variant, &p.shift, &p.memory, &p.compare, &p.branch])
    {
        let (src, sel, _) = domains(router);
        for (&slot, &value) in src.iter().chain(sel).zip(restricted) {
            x[slot] = value;
        }
    }
    // Variant omits slot 16; Compare includes every slot and fixes it here.
    for (&slot, &value) in domains(Router::Compare)
        .0
        .iter()
        .chain(domains(Router::Compare).1)
        .zip(&p.compare)
    {
        x[slot] = value;
    }
    assert_eq!(output.x, x);
    for (router, restricted) in ROUTERS
        .into_iter()
        .zip([&p.variant, &p.shift, &p.memory, &p.compare, &p.branch])
    {
        let (src, sel, _) = domains(router);
        let expected: Vec<_> = src.iter().chain(sel).map(|&slot| x[slot]).collect();
        assert_eq!(restricted, &expected, "short {router:?} opening point");
    }
    let folds = [
        values.variant,
        values.shift,
        values.memory,
        values.compare,
        values.branch,
    ];
    let shifts =
        (0..witness.bits().len()).any(|j| fetched(witness, j).variant.unwrap().shift().is_some());
    if shifts {
        for (router, fold) in ROUTERS.into_iter().zip(folds) {
            assert!(!fold.is_zero(), "nonzero synthetic {router:?} fold");
        }
    }
    for (router, &fold) in ROUTERS.iter().zip(&folds) {
        let direct: F128 = (0..witness.bits().len())
            .map(|j| {
                eq_index(&r1, j).unwrap()
                    * source_at(witness, *router, &x, j)
                    * select_at(witness, *router, &x, j)
            })
            .sum();
        assert_eq!(fold, direct);
    }
    let terminal: F128 = ROUTERS
        .into_iter()
        .zip(folds)
        .map(|(router, fold)| {
            short
                .router_short
                .route_weight(
                    challenges.router_short.lane_a,
                    challenges.router_short.lane_b,
                    router,
                    &x,
                )
                .unwrap()
                * fold
        })
        .sum();
    assert_eq!(
        short
            .router_short
            .expected_output(
                &input_points.router_short,
                values,
                p,
                &challenges.router_short
            )
            .unwrap(),
        terminal
    );

    let short_proof = proof;
    let short_inputs = inputs;
    let cycle = RouterCyclesBatchSumchecks::new(witness.layout(), r1.clone(), x.clone()).unwrap();
    let inputs = RouterCyclesBatchInputClaims {
        variant: RouterCycleVariantInputClaims { fold: folds[0] },
        shift: RouterCycleShiftInputClaims { fold: folds[1] },
        memory: RouterCycleMemoryInputClaims { fold: folds[2] },
        compare: RouterCycleCompareInputClaims { fold: folds[3] },
        branch: RouterCycleBranchInputClaims { fold: folds[4] },
    };
    let input_points = cycle.input_points().unwrap();
    let challenges = cycle.draw_challenges(&mut prover).unwrap();
    let families = FamilyDescriptor::new(witness.layout(), r1.len(), &[], &[]).unwrap();
    let (links, configuration) = (PortLinks::default(), witness.layout().configuration());
    let shape = || CyclesShape::new(&cycle, &families, &links, configuration, None).unwrap();
    let proof = cycle
        .prove(
            &mut KernelContext::<_, _, BinaryJoltPlane, _>::with_plane(
                &RouterCyclesBatchKernels::default(),
                Box::new(narrow(witness).plane_view()),
                BinaryProofState::for_witness(narrow(witness)).unwrap(),
            ),
            &mut SequentialRounds,
            &inputs,
            &input_points,
            &challenges,
            ClaimRecorder::new(Steps::new(
                "router.cycles",
                shape().plan(&cycle, r1.len()).unwrap().events(),
            )),
            &mut prover,
        )
        .unwrap();
    let presence = LinkPresence::of_families(&families);
    // Structured fields come whole in `Ok`; a cut comes as the stream's bytes.
    let verify = |transcript: &mut _, originals, rounds, fields: Result<Vec<F128>, &[u8]>| {
        let sent = shape().sent(originals);
        let link_shape = (&links, presence, shape().exit);
        let (values, _) = read_links(&mut sent.iter(), link_shape, (&[], [None, None]))?;
        let batch = RouterCyclesBatchSumchecks::new(witness.layout(), r1.clone(), x.clone());
        let (claims, points) = (inputs.clone(), input_points.clone());
        let upstream = (
            CycleInputs {
                batch: batch.unwrap(),
                claims,
                points,
            },
            shape(),
            (originals, &values),
        );
        let draw = |t: &mut _| Ok((cycle.draw_challenges(t)?, PortLinkDraws::default(), None));
        let at = (&families, &x[..6]);
        match fields {
            Ok(fields) => {
                let mut evidence = Decoded::hosted("router.cycles", transcript, rounds, fields);
                verify_cycles(upstream, draw, at, &mut evidence, &mut ClearDomain)
            }
            Err(bytes) => {
                let decoded = Decoded::hosted("router.cycles", transcript, rounds, Vec::new());
                let mut evidence = Streamed(decoded, Stream::new(bytes, 0));
                verify_cycles(upstream, draw, at, &mut evidence, &mut ClearDomain)
            }
        }
    };
    let (rounds, claims) = (&proof.recorded.proof, &proof.output_claims);
    let sent = shape().sent(claims);
    let (points, _) = verify(&mut verifier, claims, rounds, Ok(sent.clone())).unwrap();
    assert_eq!(prover.state(), verifier.state());
    assert_eq!(points, proof.output_points);
    let r3 = &points.branch.branch;
    let expected_word: Vec<_> = x[..6].iter().chain(r3).copied().collect();
    for actual in [
        &points.variant.rs1_value,
        &points.variant.rs2_value,
        &points.variant.rd_pre_value,
        &points.variant.imm,
        &points.variant.fall_through_pc,
        &points.variant.pc_plus_imm,
        &points.variant.pc,
        &points.variant.next_pc,
        &points.shift.rs2_value,
        &points.memory.rd_pre_value,
        &points.memory.ram_read_value,
        &points.compare.rs1_value,
        &points.compare.rs2_value,
        &points.compare.imm,
        &points.branch.fall_through_pc,
        &points.branch.pc_plus_imm,
    ] {
        assert_eq!(actual, &expected_word);
    }
    for (actual, prefix) in [
        (&points.variant.variant_bits, &x[..10]),
        (&points.variant.variant, &x[10..16]),
        (&points.shift.shift_kind, &x[12..15]),
        (&points.memory.access_kind, &x[11..15]),
        (&points.compare.key_kind, &x[14..17]),
        (&points.shift.pos_ra_0, &x[6..9]),
        (&points.memory.pos_ra_0, &x[6..9]),
        (&points.compare.pos_ra_0, &x[6..9]),
        (&points.shift.pos_ra_1, &x[9..12]),
        (&points.compare.pos_ra_1, &x[9..12]),
        (&points.branch.branch, &x[..0]),
        (&points.branch.should_branch, &x[..0]),
    ] {
        let expected: Vec<_> = prefix.iter().chain(r3).copied().collect();
        assert_eq!(actual, &expected);
    }
    let eq_cycle = evaluate(
        (0..witness.bits().len())
            .map(|j| eq_index(&r1, j).unwrap())
            .collect(),
        r3,
    );
    macro_rules! check_relation {
        ($member:ident,$router:expr,$fold:expr) => {{
            assert_eq!(
                cycle
                    .$member
                    .input_claim(&inputs.$member, &challenges.$member)
                    .unwrap(),
                $fold
            );
            let src = evaluate(
                (0..witness.bits().len())
                    .map(|j| source_at(witness, $router, &x, j))
                    .collect(),
                r3,
            );
            let expected = eq_cycle * src * terminal_selector(witness, $router, &x, r3);
            assert_eq!(
                cycle
                    .$member
                    .expected_output(
                        &input_points.$member,
                        &proof.output_claims.$member,
                        &points.$member,
                        &challenges.$member
                    )
                    .unwrap(),
                expected
            );
        }};
    }
    check_relation!(variant, Router::Variant, folds[0]);
    check_relation!(shift, Router::Shift, folds[1]);
    check_relation!(memory, Router::Memory, folds[2]);
    check_relation!(compare, Router::Compare, folds[3]);
    check_relation!(branch, Router::Branch, folds[4]);

    let v = &proof.output_claims.variant;
    let s = &proof.output_claims.shift;
    let m = &proof.output_claims.memory;
    let c = &proof.output_claims.compare;
    let b = &proof.output_claims.branch;
    let actual = [
        v.rs1_value,
        v.rs2_value,
        v.rd_pre_value,
        v.imm,
        v.fall_through_pc,
        v.pc_plus_imm,
        v.pc,
        v.next_pc,
        v.variant_bits,
        v.variant,
        s.shift_kind,
        s.pos_ra_0,
        s.pos_ra_1,
        m.ram_read_value,
        m.access_kind,
        c.key_kind,
        b.branch,
        b.should_branch,
    ];
    for (claim, &value) in actual.iter().enumerate() {
        let table = (0..witness.bits().len())
            .map(|j| {
                let row = fetched(witness, j);
                let words = witness.cycle_words(j).unwrap();
                let word = match claim {
                    0 => Some(words.rs1_value),
                    1 => Some(words.rs2_value),
                    2 => Some(words.rd_pre_value),
                    3 => Some(row.imm),
                    4 => Some(row.fall_through_pc),
                    5 => Some(row.pc_plus_imm),
                    6 => Some(row.pc),
                    7 => Some(words.next_pc),
                    13 => Some(words.ram_read_value),
                    _ => None,
                };
                if let Some(word) = word {
                    return word_at(word, &x[..6]);
                }
                match claim {
                    8 => {
                        let columns = witness.layout().variant_columns();
                        let inc = eq_index(&x[6..10], 8).unwrap()
                            * word_at(witness.layout().inc(&witness.bits()[j]), &x[..6]);
                        inc + columns
                            .filter(|&y| bit(&witness.bits()[j], y))
                            .map(|y| eq_index(&x[..10], 512 + y).unwrap())
                            .sum::<F128>()
                    }
                    9 => kind_at(witness, j, Router::Variant, &x),
                    10 => kind_at(witness, j, Router::Shift, &x),
                    11 => position_at(witness, j, 0, &x),
                    12 => position_at(witness, j, 1, &x),
                    14 => kind_at(witness, j, Router::Memory, &x),
                    15 => kind_at(witness, j, Router::Compare, &x),
                    16 => scalar(row.variant.unwrap().branch().is_some()),
                    17 => scalar(bit(&witness.bits()[j], witness.layout().should_branch())),
                    _ => unreachable!(),
                }
            })
            .collect();
        assert_eq!(value, evaluate(table, r3), "wire claim {claim}");
    }
    if shifts {
        let replayed = || {
            let mut transcript = recorded_fixture(b"rv64i-router-batches");
            let wire = (&short_proof.output_claims, &short_proof.recorded.proof);
            let _ = replay_slots(&short, &short_inputs, wire, &mut transcript).unwrap();
            transcript
        };
        for changed in 0..18 {
            let mut fields = sent.clone();
            fields[changed] += F128::one();
            let refused = verify(&mut replayed(), claims, rounds, Ok(fields));
            let batch = "router.cycles";
            assert!(
                matches!(refused, Err(BinaryJoltVerifierError::TerminalMismatch { batch: b }) if b == batch),
                "changed cycle cell {changed}"
            );
        }
        // Shift and Memory's five cells are one read: a cut inside
        // `access_kind` fails at `shift_kind`, after the ten Variant cells.
        let (bytes, shift_kind) = (encode(&sent), 10 * 16);
        let cut = &bytes[..shift_kind + 4 * 16 + 8];
        let refused = verify(&mut replayed(), claims, rounds, Err(cut));
        assert!(
            matches!(refused, Err(BinaryJoltVerifierError::Wire { at, error: ProofDecodeError::Truncated }) if at == shift_kind),
            "{refused:?}"
        );
        // Only the shift member's alias of `rs2_value` changes; the sent cells do not.
        let mut aliased = claims.clone();
        aliased.shift.rs2_value += F128::one();
        let refused = verify(&mut replayed(), &aliased, rounds, Ok(sent.clone()));
        assert!(
            matches!(
                refused,
                Err(BinaryJoltVerifierError::Verifier(
                    VerifierError::StageClaimOpeningMismatch { .. }
                ))
            ),
            "{refused:?}"
        );
        // A structured proof with one field past the batch's is refused.
        let appended = [sent.clone(), vec![F128::one()]].concat();
        let refused = verify(&mut replayed(), claims, rounds, Ok(appended));
        assert!(
            matches!(
                refused,
                Err(BinaryJoltVerifierError::ProofDecode(
                    ProofDecodeError::ProofShape
                ))
            ),
            "{refused:?}"
        );
        let mut malformed = rounds.clone();
        let _ = malformed.round_polynomials.pop();
        let first = verify(&mut replayed(), claims, &malformed, Ok(sent.clone())).err();
        let both = verify(&mut replayed(), &aliased, &malformed, Ok(sent.clone())).err();
        assert_eq!(format!("{both:?}"), format!("{first:?}"));
        assert!(both.is_some());
    }
    shifts
}

// keep: (e) every router cycle value is bound on a program that reaches all five routers
#[test]
fn synthetic_router_batches_bind_all_eighteen_cycle_values() {
    let (statement, _, source) = support::counting_loop();
    let layout = Layout::new(6, 6, source.layout().lowest_address()).unwrap();
    let instructions = [
        support::asm::sll(1, 1, 1),
        support::asm::srl(1, 1, 1),
        support::asm::sra(1, 1, 1),
        support::asm::sllw(1, 1, 1),
        support::asm::srlw(1, 1, 1),
        support::asm::sraw(1, 1, 1),
        support::asm::slt(1, 1, 1),
        support::asm::sltu(1, 1, 1),
        support::asm::slti(1, 1, 1),
        support::asm::sltiu(1, 1, 1),
        support::asm::lb(1, 1, 0),
        support::asm::lh(1, 1, 0),
        support::asm::lw(1, 1, 0),
        support::asm::ld(1, 1, 0),
        support::asm::lbu(1, 1, 0),
        support::asm::lhu(1, 1, 0),
        support::asm::lwu(1, 1, 0),
        support::asm::sb(1, 1, 0),
        support::asm::sh(1, 1, 0),
        support::asm::sw(1, 1, 0),
        support::asm::sd(1, 1, 0),
        support::asm::beq(1, 1, 0),
        support::asm::bne(1, 1, 0),
        support::asm::blt(1, 1, 0),
        support::asm::bge(1, 1, 0),
        support::asm::bltu(1, 1, 0),
        support::asm::bgeu(1, 1, 0),
        support::asm::add(1, 1, 1),
        support::asm::and(1, 1, 1),
        support::asm::jal(1, 0),
        support::asm::jal(0, 0),
    ];
    let program: Vec<_> = instructions
        .into_iter()
        .enumerate()
        .map(|(i, instruction)| (RAM_START_ADDRESS + 4 * i as u64, instruction))
        .collect();
    let bytecode = Arc::new(support::harness::bytecode(&program, &layout));
    let witness = BinaryJoltWitness::synthetic(
        0x726f_7574,
        layout,
        StaticBytecode::new(bytecode).unwrap(),
        &statement.device.memory_layout,
        source.initial_ram().to_vec(),
        5,
    )
    .unwrap();
    for router in [
        Router::Shift,
        Router::Memory,
        Router::Compare,
        Router::Branch,
    ] {
        assert!((0..witness.bits().len()).any(|j| match router {
            Router::Shift => fetched(&witness, j).variant.unwrap().shift().is_some(),
            Router::Memory => fetched(&witness, j)
                .variant
                .unwrap()
                .access()
                .and_then(|a| a.kind)
                .is_some(),
            Router::Compare => fetched(&witness, j).variant.unwrap().key_kind().is_some(),
            Router::Branch => fetched(&witness, j).variant.unwrap().branch().is_some(),
            Router::Variant => false,
        }));
    }
    assert!(prove_router_batches(&witness));
}

// keep: (c) both router batches match direct sums over a replayed witness
#[test]
fn router_batches_accept_interpreter_and_replay_counting_loop() {
    let (_, _, source) = support::counting_loop();
    let witness = BinaryJoltWitness::from_facts(
        source.layout().clone(),
        StaticBytecode::new(Arc::clone(source.bytecode())).unwrap(),
        &support::counting_loop_facts(),
        source.initial_ram().to_vec(),
    )
    .unwrap();
    let _ = prove_router_batches(&witness);
}
