//! Hosted members in batch `spartan.outer`.
//!
//! A test member proves `A(x) · Π_j L_j(x_j)^(d_j - 1)` over its own tail
//! window, where `A` is a random multilinear table, each `L_j` a random line
//! and `d_j` the member's degree in its round `j`. Its input claim is the
//! brute-force hypercube sum, and its output claim is checked against a direct
//! multilinear evaluation of `A` at the endpoint the verifier derives.

use crate::support::{counting_loop, narrow, proof_state};
use crate::witness::router_batches::replay_slots;
use binary_jolt_arith::family::capacity::{RecordEntries, Reservations};
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::commitment::{transparent::TransparentBits, BitsCommitmentProver};
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::plane::BinaryJoltPlane;
use binary_jolt_prover::stages as prover_stages;
use binary_jolt_prover::stages::hosted::{prove_standalone, HostedOutcome, HostedProver};
use binary_jolt_prover::stages::router::slots;
use binary_jolt_prover::state::{
    BinaryProofState, Host, HostMembers, MemberGroup, PublishHosted, RestoreHosted, TakeHosted,
    TakeHostedOutcomes,
};
use binary_jolt_transcript::event::Action;
use binary_jolt_transcript::event::ClearSends;
use binary_jolt_transcript::schedule::Output as Tape;
use binary_jolt_transcript::LaneInspection;
use binary_jolt_transcript::ScriptedLaneInspection;
use binary_jolt_verifier::bitz::bridge::claims::{SourceGather, SourceId};
use binary_jolt_verifier::bitz::bridge::slots::{self as bridge_slots, SlotsShape};
use binary_jolt_verifier::bitz::bridge::weights::Omega;
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::domain::Sum;
use binary_jolt_verifier::error::{BinaryJoltVerifierError, ProofDecodeError};
use binary_jolt_verifier::grinding::VectorProver;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::proof::stream::{Channel, Stream};
use binary_jolt_verifier::proof::BatchProof;
use binary_jolt_verifier::stages::engine::{
    self, verify, Batch, Decoded, Endpoint, Evidence, Hosted, Instance, Members, Wire,
};
use binary_jolt_verifier::stages::hosted::HostSchedule;
use binary_jolt_verifier::stages::spartan::lane::verify::LaneValues;
use binary_jolt_verifier::stages::spartan::lane::{
    Output as SpartanOuterOutput, SpartanLaneBatchOutputPoints,
};
use binary_jolt_verifier::stages::wire::Part;
use binary_jolt_verifier::stages::{router::slots as router_slots, spartan::lane as spartan_outer};
use binary_jolt_verifier::statement::CheckedInputs;
use binary_jolt_verifier::transcript::{preamble, BinaryJoltTranscript, RecordedTranscript};
use binary_jolt_verifier::verifier::{Outer, OuterOutputs, OuterShape};
use jolt_field::{One, Zero, F128};
use jolt_kernels::{ApplyState, ExternalState, KernelContext};
use jolt_poly::{CompressedPoly, UnivariatePoly};
use jolt_sumcheck::round_pow_bits;
use jolt_sumcheck::{BatchPrelude, CompressedSumcheckProof, ProveRounds, SumcheckError};
use jolt_transcript::{ClearDomain, Script, ScriptedTranscript};
use rand::{rngs::StdRng, Rng, SeedableRng};

type Read<T> = Result<T, BinaryJoltVerifierError>;

type Rounds = CompressedSumcheckProof<F128>;
type Verify<'a> = dyn Fn(
        &mut RecordedTranscript,
        &mut VectorProver,
        &Rounds,
        &[ProductClaim<'_>],
    ) -> Result<Vec<Endpoint<F128>>, BinaryJoltVerifierError>
    + 'a;
type Native<'a> =
    dyn Fn(&mut RecordedTranscript, &mut VectorProver) -> Result<(), BinaryJoltVerifierError> + 'a;

fn power(base: F128, exponent: usize) -> F128 {
    (0..exponent).fold(F128::one(), |acc, _| acc * base)
}

fn multiply(left: &[F128], right: &[F128]) -> Vec<F128> {
    let mut product = vec![F128::zero(); left.len() + right.len() - 1];
    for (i, &a) in left.iter().enumerate() {
        for (j, &b) in right.iter().enumerate() {
            product[i + j] += a * b;
        }
    }
    product
}

/// A hosted member's polynomial: a multilinear table times a power of one line per variable.
/// Variable `j` is bit `j` of a table index and the member's round `j`.
struct Product {
    degrees: Vec<usize>,
    lines: Vec<(F128, F128)>,
    table: Vec<F128>,
}

impl Product {
    fn random(degrees: Vec<usize>, rng: &mut StdRng) -> Self {
        let lines = degrees
            .iter()
            .map(|_| (F128::from_raw(rng.gen()), F128::from_raw(rng.gen())))
            .collect();
        let table = (0..1usize << degrees.len())
            .map(|_| F128::from_raw(rng.gen()))
            .collect();
        Self {
            degrees,
            lines,
            table,
        }
    }

    fn weight(&self, variable: usize, x: F128) -> F128 {
        let (a, b) = self.lines[variable];
        power(a + b * x, self.degrees[variable] - 1)
    }

    /// The hypercube sum, by enumeration.
    fn claim(&self) -> F128 {
        self.table
            .iter()
            .enumerate()
            .map(|(index, &value)| {
                (0..self.degrees.len()).fold(value, |acc, j| {
                    let bit = if (index >> j) & 1 == 1 {
                        F128::one()
                    } else {
                        F128::zero()
                    };
                    acc * self.weight(j, bit)
                })
            })
            .sum()
    }

    /// The multilinear extension of the table at `point`, by the eq-basis sum.
    fn table_at(&self, point: &[F128]) -> F128 {
        self.table
            .iter()
            .enumerate()
            .map(|(index, &value)| {
                point.iter().enumerate().fold(value, |acc, (j, &r)| {
                    acc * if (index >> j) & 1 == 1 {
                        r
                    } else {
                        F128::one() + r
                    }
                })
            })
            .sum()
    }

    fn at(&self, table: F128, point: &[F128]) -> F128 {
        point
            .iter()
            .enumerate()
            .fold(table, |acc, (j, &r)| acc * self.weight(j, r))
    }
}

/// Proves a [`Product`] round by round, binding the lowest remaining variable.
struct ProductProver {
    degrees: Vec<usize>,
    lines: Vec<(F128, F128)>,
    table: Vec<F128>,
    claim: F128,
    prefix: F128,
    bound: usize,
}

impl ProductProver {
    fn new(product: &Product) -> Self {
        Self {
            degrees: product.degrees.clone(),
            lines: product.lines.clone(),
            table: product.table.clone(),
            claim: product.claim(),
            prefix: F128::one(),
            bound: 0,
        }
    }

    fn line_power(&self, variable: usize) -> Vec<F128> {
        let (a, b) = self.lines[variable];
        (1..self.degrees[variable]).fold(vec![F128::one()], |acc, _| multiply(&acc, &[a, b]))
    }

    fn bind(&mut self, r: F128) {
        let (a, b) = self.lines[self.bound];
        self.prefix *= power(a + b * r, self.degrees[self.bound] - 1);
        self.table = self
            .table
            .as_chunks::<2>()
            .0
            .iter()
            .map(|pair| pair[0] + r * (pair[1] + pair[0]))
            .collect();
        self.bound += 1;
    }
}

impl ProveRounds<F128> for ProductProver {
    fn num_rounds(&self) -> usize {
        self.degrees.len()
    }

    fn prove_round(
        &mut self,
        bind: Option<F128>,
        round: usize,
        _previous_claim: F128,
    ) -> Result<UnivariatePoly<F128>, SumcheckError<F128>> {
        if let Some(r) = bind {
            self.bind(r);
        }
        assert_eq!(self.bound, round);
        // Weights of the later variables on the hypercube, later variable in the higher bit.
        let mut weights = vec![F128::one()];
        for variable in round + 1..self.degrees.len() {
            let (a, b) = self.lines[variable];
            let k = self.degrees[variable] - 1;
            let (zero, one) = (power(a, k), power(a + b, k));
            weights = weights
                .iter()
                .map(|&w| w * zero)
                .chain(weights.iter().map(|&w| w * one))
                .collect();
        }
        let (mut low, mut high) = (F128::zero(), F128::zero());
        for (pair, &w) in self.table.as_chunks::<2>().0.iter().zip(&weights) {
            low += w * pair[0];
            high += w * pair[1];
        }
        let linear = [self.prefix * low, self.prefix * (low + high)];
        Ok(UnivariatePoly::new(multiply(
            &self.line_power(round),
            &linear,
        )))
    }

    fn finish_rounds(&mut self, bind: F128) -> Result<(), SumcheckError<F128>> {
        self.bind(bind);
        Ok(())
    }
}

impl HostedProver for ProductProver {
    fn degrees(&self) -> &[usize] {
        &self.degrees
    }

    fn input_claim(&self) -> F128 {
        self.claim
    }

    fn output_claims(&self) -> Result<Vec<F128>, SumcheckError<F128>> {
        assert_eq!(self.table.len(), 1);
        Ok(self.table.clone())
    }
}

/// The verifier's view of a [`Product`]: its descriptor, claim and transmitted output claim.
struct ProductClaim<'a> {
    product: &'a Product,
    claim: F128,
    outputs: Vec<F128>,
}

type HostedFields = (OuterOutputs<F128>, Vec<F128>);

/// A hosted product at its index in the batch, which reads its decoded cells.
struct Indexed<'c, 'p>(usize, &'c ProductClaim<'p>);

impl Hosted<ClearDomain, Vec<F128>, HostedFields> for Indexed<'_, '_> {
    fn degrees(&self) -> &[usize] {
        &self.1.product.degrees
    }

    fn input(&self, inputs: &Vec<F128>, _: &mut ClearDomain) -> Read<F128> {
        Ok(inputs[self.0])
    }

    fn terminal(
        &self,
        outputs: &HostedFields,
        point: &[F128],
        _: &mut ClearDomain,
    ) -> Read<Option<Sum<F128>>> {
        Ok(Some(Sum::new(self.1.product.at(outputs.1[self.0], point))))
    }
}

/// `spartan.outer` with the test products hosted in place of its shape's
/// members: each product absorbs its input claim and sends one output claim.
struct OuterHosting<'s, 'm> {
    outer: Outer<'s, F128>,
    members: &'m [ProductClaim<'m>],
}

impl Batch<ClearDomain> for OuterHosting<'_, '_> {
    const STAGE: &'static str = "spartan.outer";
    type Inputs = Vec<F128>;
    type Points = SpartanLaneBatchOutputPoints<F128>;
    type Outputs = HostedFields;

    fn prelude(&self) -> Read<BatchPrelude<F128>> {
        Batch::<ClearDomain>::prelude(&self.outer)
    }

    fn parts(&self) -> Read<(Part, Part)> {
        let parts = Batch::<ClearDomain>::parts(&self.outer)?;
        Ok(hosting_parts(parts, self.members.len()))
    }

    fn hosted(&self) -> Read<Members<'_, Self, ClearDomain>> {
        let members = self.members.iter().enumerate();
        Ok((members.map(|(index, claim)| Box::new(Indexed(index, claim)) as Box<_>)).collect())
    }

    fn inputs<E: Evidence<ClearDomain>>(
        &self,
        wire: &mut Wire<'_, ClearDomain, E>,
    ) -> Read<(Vec<F128>, Vec<F128>)> {
        let ((), native) = self.outer.inputs(wire)?;
        Ok((claims(wire, self.members.len())?, native))
    }

    fn points(&self, native_point: &[F128]) -> Read<Self::Points> {
        Batch::<ClearDomain>::points(&self.outer, native_point)
    }

    fn outputs<E: Evidence<ClearDomain>>(
        &self,
        wire: &mut Wire<'_, ClearDomain, E>,
        _: &Vec<F128>,
        points: &Self::Points,
    ) -> Read<HostedFields> {
        let outer = self.outer.outputs(wire, &(), points)?;
        Ok((outer, claims(wire, self.members.len())?))
    }

    fn native_terminal(
        &self,
        outputs: &HostedFields,
        points: &Self::Points,
        domain: &mut ClearDomain,
    ) -> Read<Vec<Sum<F128>>> {
        self.outer.native_terminal(&outputs.0, points, domain)
    }
}

fn hosting_parts((mut inputs, mut outputs): (Part, Part), count: usize) -> (Part, Part) {
    inputs.reads = vec![1; count];
    inputs
        .events
        .extend(std::iter::repeat_n((Action::Send, 1), count));
    outputs.reads.extend(std::iter::repeat_n(1, count));
    outputs.events = vec![(Action::Send, 3 + count)];
    (inputs, outputs)
}

/// Proves `spartan.outer` with the queued test products under the plan of
/// [`OuterHosting`], since the statement's own groups do not list them.
fn prove_outer(
    checked: &CheckedInputs<'_, TransparentBits>,
    context: &mut KernelContext<'_, F128, BinaryJoltBackend, BinaryJoltPlane, BinaryProofState>,
    transcript: &mut RecordedTranscript,
    vectors: &mut VectorProver,
    zero: bool,
) -> Result<(BatchProof<LaneValues>, SpartanOuterOutput), BinaryJoltProverError> {
    let batch = Host::Outer;
    let members = context.apply_state(TakeHosted(batch)).unwrap();
    let degrees: Vec<_> = members.iter().map(|m| m.degrees().to_vec()).collect();
    let mut restore = RestoreHosted { batch, members };
    context.apply_state(&mut restore).unwrap();
    let (batch, challenges) = prover_stages::spartan::lane::draw(checked, transcript, vectors)?;
    let records = RecordEntries::default();
    let shape = OuterShape {
        sparse: &[],
        auxiliary: None,
        records: &records,
    };
    let outer = Outer::new(batch.clone(), challenges.clone(), Vec::new(), shape)?;
    let parts = hosting_parts(Batch::<ClearDomain>::parts(&outer)?, degrees.len());
    let degrees = degrees.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let native = batch.geometry().map_err(BinaryJoltVerifierError::from)?;
    let plan = engine::plan("spartan.outer", &native, &degrees, parts)?;
    scripted(transcript, zero, |t| {
        prover_stages::spartan::lane::prove_drawn(&batch, &challenges, &plan, context, t)
    })
}

/// Sets the first round challenge, which follows the four batch coefficients,
/// to one while it counts draws.
struct RoundOne(Option<usize>);

impl Script<F128> for RoundOne {
    const UNPRICED: bool = false;

    fn draw(&mut self, challenges: &mut [F128]) {
        for challenge in challenges {
            if self.0 == Some(4) {
                *challenge = F128::one();
            }
            self.0 = self.0.map(|draws| draws + 1);
        }
    }
}

/// Runs `run` on `transcript` under [`RoundOne`], which counts draws if `zero`.
fn scripted<R>(
    transcript: &mut RecordedTranscript,
    zero: bool,
    run: impl FnOnce(&mut ScriptedTranscript<RecordedTranscript, F128, RoundOne>) -> R,
) -> R {
    let inner = std::mem::replace(transcript, transcript.fork());
    let mut scripted = ScriptedTranscript::scripted_by(inner, RoundOne(zero.then_some(0)));
    let result = run(&mut scripted);
    *transcript = scripted.into_inner();
    result
}

/// Reads `count` single-field hosted claims.
fn claims<E: Evidence<ClearDomain>>(
    wire: &mut Wire<'_, ClearDomain, E>,
    count: usize,
) -> Read<Vec<F128>> {
    (0..count)
        .map(|_| {
            let _ = wire.read(1)?;
            Ok(wire.decode_array::<1>()?[0])
        })
        .collect()
}

/// Verifies `spartan.outer` with `members` hosted, through the engine.
fn verify_outer(
    log_t: usize,
    values: &LaneValues,
    transcript: &mut RecordedTranscript,
    vectors: &mut VectorProver,
    rounds: &Rounds,
    members: &[ProductClaim<'_>],
    zero: bool,
) -> Read<Vec<Endpoint<F128>>> {
    let records = RecordEntries::default();
    let outer = outer(log_t, &records, transcript, vectors)?;
    let mut fields = members
        .iter()
        .map(|member| member.claim)
        .collect::<Vec<_>>();
    fields.extend([values.az, values.bz, values.cz]);
    fields.extend(members.iter().map(|member| member.outputs[0]));
    let hosting = OuterHosting { outer, members };
    let instance = Instance::new(&hosting)?;
    let checked = scripted(transcript, zero, |t| {
        let mut evidence = Decoded::hosted("spartan.outer", t, rounds, fields);
        verify(instance, &mut evidence, &mut ClearDomain)
    })?;
    Ok(checked.endpoints)
}

/// Draws `spartan.outer` with no statement members.
fn outer<'s>(
    log_t: usize,
    records: &'s Reservations,
    transcript: &mut RecordedTranscript,
    vectors: &mut VectorProver,
) -> Read<Outer<'s, F128>> {
    let batch = spartan_outer::verify::from_log_T(log_t, transcript, vectors)?;
    let challenges = batch.draw_challenges(transcript)?;
    let shape = OuterShape {
        sparse: &[],
        auxiliary: None,
        records,
    };
    Outer::new(batch, challenges, Vec::new(), shape)
}

/// One proved host batch.
struct StageRun {
    label: &'static str,
    native: BatchPrelude<F128>,
    members: Vec<Product>,
    before: RecordedTranscript,
    vectors: VectorProver,
    after: LaneInspection,
    rounds: Rounds,
    outcomes: Vec<HostedOutcome>,
}

impl StageRun {
    fn claims(&self) -> Vec<ProductClaim<'_>> {
        self.members
            .iter()
            .zip(&self.outcomes)
            .map(|(product, outcome)| ProductClaim {
                product,
                claim: product.claim(),
                outputs: outcome.output_claims.clone(),
            })
            .collect()
    }

    fn schedule(&self) -> HostSchedule {
        let degrees = self
            .members
            .iter()
            .map(|member| member.degrees.as_slice())
            .collect::<Vec<_>>();
        HostSchedule::new(
            &binary_jolt_verifier::stages::hosted::boolean_rounds(self.native.degree_schedule()),
            &degrees,
        )
        .unwrap()
    }

    fn replay(
        &self,
        verify: &Verify<'_>,
        rounds: &Rounds,
        members: &[ProductClaim<'_>],
    ) -> (
        Result<Vec<Endpoint<F128>>, BinaryJoltVerifierError>,
        LaneInspection,
    ) {
        let mut transcript = self.before.fork();
        let result = verify(&mut transcript, &mut self.vectors.clone(), rounds, members);
        (result, transcript.state())
    }
}

/// Members exercising every window shape against a native batch of `N` rounds and degree `D`:
/// one of `N + 2` rounds with a degree-one round in the native head and a round above `D`,
/// one of fewer than `N` rounds, and one over zero variables, a scalar identity.
fn mixed_members(native: &BatchPrelude<F128>, rng: &mut StdRng) -> Vec<Product> {
    let rounds = native.max_num_vars;
    let mut long = vec![2, 1, native.max_degree + 2];
    long.extend((3..rounds + 2).map(|round| 1 + round % 3));
    let short = (0..rounds.saturating_sub(2).max(1))
        .map(|round| if round % 2 == 0 { 1 } else { 3 })
        .collect();
    [long, short, Vec::new()]
        .map(|degrees| Product::random(degrees, rng))
        .into()
}

fn host<B: ?Sized, S: ApplyState<HostMembers, Output = ()> + ExternalState>(
    context: &mut KernelContext<'_, F128, B, BinaryJoltPlane, S>,
    group: MemberGroup,
    members: &[Product],
) {
    context.apply_state(HostMembers {
        group,
        members: members
            .iter()
            .map(|member| Box::new(ProductProver::new(member)) as Box<dyn HostedProver>)
            .collect(),
    });
}

/// Proves through the router and optionally probes the native memory batches.
fn pipeline(
    zero: bool,
    native_probe: Option<[Product; 2]>,
    mut plan: impl FnMut(&BatchPrelude<F128>) -> Vec<Product>,
    mut check: impl FnMut(StageRun, &Verify<'_>, &Native<'_>),
) {
    let (statement, preprocessing, witness) = counting_loop();
    let checked = CheckedInputs::of_statement(
        &preprocessing,
        &statement,
        witness.trace_exponent().unwrap(),
        witness.layout().log_K_ram() as u8,
        witness.final_pc(),
    )
    .unwrap();
    let mut transcript = preamble::<TransparentBits, RecordedTranscript>(&checked, 1).unwrap();
    let mut vectors = VectorProver::for_statement(checked.phase_plan().unwrap());
    let geometry = BitsGeometry {
        log_rows: checked.log_T(),
    };
    let _ = TransparentBits::commit(
        &(),
        HashSuite::Sha3_256,
        &Default::default(),
        geometry,
        checked.trace_opening(),
        witness.bits(),
        &mut transcript,
    )
    .unwrap();
    let backend = BinaryJoltBackend::optimized();
    let mut context = KernelContext::<_, _, BinaryJoltPlane, _>::with_plane(
        &backend,
        Box::new(narrow(&witness).plane_view()),
        proof_state(&preprocessing, &witness),
    );
    macro_rules! hosted {
        ($label:literal, $group:expr, $native:expr, $prove:expr) => {{
            let native = $native;
            let members = plan(&native);
            host(&mut context, $group, &members);
            let before = transcript.fork();
            let vectors_before = vectors.clone();
            let (proof, output) = $prove.unwrap();
            let outcomes = context.apply_state(TakeHostedOutcomes($group));
            let run = StageRun {
                label: $label,
                native,
                members,
                before,
                vectors: vectors_before,
                after: transcript.state(),
                rounds: proof.rounds.clone(),
                outcomes,
            };
            (run, proof, output)
        }};
    }

    let (run, proof, spartan_outer_output) = hosted!(
        "spartan.outer",
        MemberGroup::Sparse,
        spartan_outer::verify::from_log_T(
            checked.log_T(),
            &mut transcript.fork(),
            &mut vectors.clone()
        )
        .unwrap()
        .geometry()
        .unwrap(),
        prove_outer(&checked, &mut context, &mut transcript, &mut vectors, zero)
    );
    check(
        run,
        &|t, v, rounds, members| {
            verify_outer(checked.log_T(), &proof.values, t, v, rounds, members, zero)
        },
        &|t, v| {
            let records = RecordEntries::default();
            let outer = outer(checked.log_T(), &records, t, v)?;
            let fields = vec![proof.values.az, proof.values.bz, proof.values.cz];
            let mut evidence = Decoded::hosted("spartan.outer", t, &proof.rounds, fields);
            let instance = Instance::new(&outer)?;
            verify(instance, &mut evidence, &mut ClearDomain).map(drop)
        },
    );

    let mut replay = transcript.fork();
    let (proof, router_slots_output) = slots::prove(
        &checked,
        &mut context,
        &mut transcript,
        &spartan_outer_output,
    )
    .unwrap();
    let inputs = router_slots::verify::from_upstream(&checked, &spartan_outer_output).unwrap();
    let claims = router_slots::verify::expand(&proof.values);
    let wire = (&claims, &proof.rounds);
    let replayed = replay_slots(&inputs.batch, &inputs.claims, wire, &mut replay).unwrap();
    assert_eq!(
        (replayed.x, replay.state()),
        (router_slots_output.x.clone(), transcript.state())
    );

    let (_, router_cycles_output) = prover_stages::router::cycles::prove(
        &checked,
        &mut context,
        (&mut transcript, &mut vectors),
        &spartan_outer_output,
        &router_slots_output,
    )
    .unwrap();
    if let Some([m, binary]) = native_probe {
        let batch = Host::Bytecode;
        host(&mut context, MemberGroup::M, std::slice::from_ref(&m));
        let before = transcript.state();
        let mut read = |context: &mut _, transcript: &mut _| {
            prover_stages::memory::read::prove(
                &checked,
                context,
                transcript,
                &mut vectors,
                &router_slots_output,
                &router_cycles_output,
            )
        };
        assert!(read(&mut context, &mut transcript).is_err());
        assert_eq!(transcript.state(), before);
        let mut members = context.apply_state(TakeHosted(batch)).unwrap();
        assert_eq!(members.len(), 1);
        assert_eq!(members[0].input_claim(), m.claim());
        assert!(context.apply_state(TakeHosted(batch)).is_err());
        let (_, output) = read(&mut context, &mut transcript).unwrap();
        let group = std::slice::from_ref(&binary);
        host(&mut context, MemberGroup::Binary, group);
        let before = transcript.state();
        assert!(prover_stages::memory::value::prove(
            &checked,
            &mut context,
            &mut transcript,
            &router_slots_output,
            &output,
            None,
        )
        .is_err());
        assert_eq!(transcript.state(), before);
        assert!(context.apply_state(TakeHosted(batch)).is_err());
        members.push(Box::new(ProductProver::new(&binary)));
        let mut restore = RestoreHosted { batch, members };
        assert!(context.apply_state(&mut restore).is_err());
        let extra = restore.members.pop().unwrap();
        assert_eq!(extra.input_claim(), binary.claim());
        context.apply_state(&mut restore).unwrap();

        // Leave M unread through a second, Binary-only publication.
        for count in [2, 1] {
            if count == 1 {
                host(&mut context, MemberGroup::Binary, group);
            }
            let members = context.apply_state(TakeHosted(batch)).unwrap();
            assert_eq!(members.len(), count);
            let rounds = HostSchedule::standalone(&[&m.degrees])
                .unwrap()
                .into_schedule();
            let (_, outcomes) = prove_standalone(members, rounds, &mut transcript.fork()).unwrap();
            let publication = PublishHosted { batch, outcomes };
            context.apply_state(publication).unwrap();
            let got = context.apply_state(TakeHostedOutcomes(MemberGroup::Binary));
            assert_eq!(got.len(), 1);
            assert_eq!(got[0].member.input_claim(), binary.claim());
        }
        let got = context.apply_state(TakeHostedOutcomes(MemberGroup::M));
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].member.input_claim(), m.claim());

        let idle = [Product::random(Vec::new(), &mut StdRng::seed_from_u64(1))];
        host(&mut context, MemberGroup::IntegerPrefix, &idle);
        let (before, outer) = (transcript.state(), &spartan_outer_output);
        let (t, tape) = (&mut transcript, &mut Tape::default());
        assert!(slots::prove(&checked, &mut context, t, outer).is_err());
        assert!(
            slots::prove_stream(&checked, &mut context, t, outer, tape, &mut ClearSends).is_err()
        );
        assert_eq!(transcript.state(), before);

        let source = SourceId::RamPre;
        let shape = SlotsShape {
            sources: vec![source],
            ..SlotsShape::default()
        };
        let gathers = [SourceGather {
            source,
            omega: Omega::default(),
            value: F128::one(),
        }];
        let mut channel = Channel {
            stream: Stream::new(&[], 0),
            transcript,
        };
        let claims = &spartan_outer_output.claims.spartan_outer;
        let (points, domain) = (&spartan_outer_output.points, &mut ClearDomain);
        assert!(matches!(
            bridge_slots::verify_stream(
                &checked,
                &mut channel,
                claims,
                points,
                &shape,
                &gathers,
                domain
            ),
            Err(BinaryJoltVerifierError::ProofDecode(
                ProofDecodeError::ProofShape
            ))
        ));
        assert_eq!(channel.transcript.state(), before);
    }
}

const HOSTS: [&str; 1] = ["spartan.outer"];

// keep: (b) Empty plans preserve native transcripts, and router.slots and the memory stages
// reject queued members, and the slot verifier gathers outside its shape, before drawing.
#[test]
fn native_memory_rejects_queued_members_before_drawing_challenges() {
    let mut rng = StdRng::seed_from_u64(0x0c12_4057);
    let members = std::array::from_fn(|_| Product::random(vec![1], &mut rng));
    let mut hosts = Vec::new();
    pipeline(
        false,
        Some(members),
        |_| Vec::new(),
        |run, verify, native| {
            hosts.push(run.label);
            assert!(run.outcomes.is_empty(), "{}", run.label);
            let (endpoints, state) = run.replay(verify, &run.rounds, &[]);
            assert!(endpoints.unwrap().is_empty(), "{}", run.label);
            assert_eq!(state, run.after, "{}", run.label);
            let mut transcript = run.before.fork();
            native(&mut transcript, &mut run.vectors.clone()).unwrap();
            assert_eq!(transcript.state(), run.after, "{}", run.label);
        },
    );
    assert_eq!(hosts, HOSTS);
}

// keep: (c) an idle coordinate of one gives the idle members a zero scale and weight
#[test]
fn idle_coordinate_of_one_zeroes_the_idle_weights() {
    let mut rng = StdRng::seed_from_u64(0x0c06_4057);
    let mut first = true;
    let plan = |native: &BatchPrelude<F128>| {
        let members = mixed_members(native, &mut rng);
        if std::mem::take(&mut first) {
            members
        } else {
            Vec::new()
        }
    };
    pipeline(true, None, plan, |run, verify, _| {
        if run.label == "spartan.outer" {
            check_endpoints(&run, verify);
            assert_eq!(run.outcomes[0].point[0], F128::one());
            assert!(run.outcomes[1..]
                .iter()
                .all(|outcome| outcome.scale == F128::zero()));
        }
    });
}

/// Whether the hosted verifier rejects `run` after `edit` changes its rounds or hosted claims.
fn rejects(
    run: &StageRun,
    verify: &Verify<'_>,
    edit: impl FnOnce(&mut Rounds, &mut [ProductClaim<'_>]),
) -> bool {
    let mut rounds = run.rounds.clone();
    let mut claims = run.claims();
    edit(&mut rounds, &mut claims);
    run.replay(verify, &rounds, &claims).0.is_err()
}

// keep: (c) hosted endpoints match brute-force evaluations in every host batch, (e) and each altered hosted cell is rejected
#[test]
fn hosted_members_verify_and_bind_in_every_host_batch() {
    let mut rng = StdRng::seed_from_u64(0x0c05_4057);
    let mut hosts = Vec::new();
    pipeline(
        false,
        None,
        |native| mixed_members(native, &mut rng),
        |run, verify, native| {
            hosts.push(run.label);
            check_endpoints(&run, verify);
            // The native verifier does not admit the enlarged schedule.
            let mut transcript = run.before.fork();
            assert!(native(&mut transcript, &mut run.vectors.clone()).is_err());
            for member in 0..run.members.len() {
                assert!(
                    rejects(&run, verify, |_, claims| claims[member].outputs[0] +=
                        F128::one()),
                    "{}: output of member {member}",
                    run.label
                );
                assert!(
                    rejects(&run, verify, |_, claims| claims[member].claim +=
                        F128::one()),
                    "{}: input claim of member {member}",
                    run.label
                );
            }
            // Round 0 precedes the native window; the last round carries every member.
            let last = run.rounds.round_polynomials.len() - 1;
            let degree = |round: usize| {
                run.rounds.round_polynomials[round]
                    .coeffs_except_linear_term()
                    .len()
            };
            for (round, coefficient) in [(0, 0), (0, degree(0) - 1), (last, degree(last) - 1)] {
                assert!(
                    rejects(&run, verify, |rounds, _| {
                        let round = &mut rounds.round_polynomials[round];
                        let mut coefficients = round.coeffs_except_linear_term().to_vec();
                        coefficients[coefficient] += F128::one();
                        *round = CompressedPoly::new(coefficients);
                    }),
                    "{}: round {round}, coefficient {coefficient}",
                    run.label
                );
            }
            assert!(
                rejects(&run, verify, |rounds, _| rounds.pow_nonces[0] ^= 1),
                "{}: nonce",
                run.label
            );
        },
    );
    assert_eq!(hosts, HOSTS);
}

fn check_endpoints(run: &StageRun, verify: &Verify<'_>) {
    let claims = run.claims();
    let (result, state) = run.replay(verify, &run.rounds, &claims);
    let endpoints = result.unwrap_or_else(|error| panic!("{}: {error}", run.label));
    assert_eq!(state, run.after, "{}: transcripts diverge", run.label);

    let schedule = run.schedule();
    assert!(schedule.rounds() > run.native.max_num_vars);
    assert!(run.members[1].degrees.len() < run.native.max_num_vars);
    assert!(schedule.degrees().iter().max() > Some(&run.native.max_degree));
    assert!(schedule.degrees().contains(&1));
    assert_eq!(endpoints.len(), run.members.len());
    // The first member spans every round; the others idle before their window.
    let batch = &endpoints[0].point;
    for ((endpoint, outcome), product) in endpoints.iter().zip(&run.outcomes).zip(&run.members) {
        let (idle, window) = batch.split_at(batch.len() - endpoint.point.len());
        let idle = (idle.iter()).fold(F128::one(), |product, &r| product * (F128::one() - r));
        assert_eq!((&endpoint.point[..], outcome.scale), (window, idle));
        assert_eq!(endpoint.point, outcome.point);
        assert_eq!(endpoint.weight, outcome.coefficient * idle);
        assert_eq!(endpoint.point.len(), product.degrees.len());
        // The endpoint is the tail of the host point.
        assert_eq!(
            outcome.output_claims,
            [product.table_at(&endpoint.point)],
            "{}",
            run.label
        );
        assert_eq!(
            outcome.final_claim,
            product.at(outcome.output_claims[0], &endpoint.point)
        );
    }

    let (scalar, outcome) = (&run.members[2], &run.outcomes[2]);
    assert_eq!(outcome.output_claims, scalar.table);
    assert_eq!(outcome.final_claim, scalar.table[0]);

    // Each round is stored at its merged degree and grinds at that degree's difficulty.
    let stored = &run.rounds;
    let widths = stored
        .round_polynomials
        .iter()
        .map(|round| round.coeffs_except_linear_term().len())
        .collect::<Vec<_>>();
    assert_eq!(widths, schedule.degrees(), "{}", run.label);
    let positive = schedule
        .degrees()
        .iter()
        .filter(|&&degree| round_pow_bits::<F128, BinaryJoltTranscript>(degree).unwrap() > 0)
        .count();
    assert_eq!(stored.pow_nonces.len(), positive, "{}", run.label);
}
