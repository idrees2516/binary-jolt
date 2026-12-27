//! Tensor claims on committed segments, reduced by the family member hosted in
//! `reduce.cycles` and opened through the T branch or `open.columns`.
//!
//! Each scenario commits the trace of the rv64i counting loop beside family
//! segments. Synthetic scenarios place segments with the allocator, fill them with
//! random bits and leave random tensor claims of every window kind on each, valued by
//! enumeration. The prover runs the real stages; the
//! verifier starts from the prover's transcript before `reduce.cycles` and checks that
//! batch through the engine with the family member hosted, then its closure and
//! the opening on WHIR. Every tamper must reject.

use crate::support::{
    narrow, program_fixture_under, proof_state, upstream_batches, Program, UpstreamBatches,
};
use binary_jolt_arith::family::segments::{Placement, Rect};
use binary_jolt_arith::{BitsRow, Configuration, Layout, LOG_SHEET_COLUMNS};
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::commitment::{transparent::TransparentBits, BitsCommitmentProver};
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::key::StaticBytecode;
use binary_jolt_prover::plane::{BinaryJoltPlane, BinaryJoltWitness};
use binary_jolt_prover::prover::ProverPreprocessing;
use binary_jolt_prover::stages as prover_stages;
use binary_jolt_prover::stages::hosted::{HostedOutcome, HostedProver};
use binary_jolt_prover::stages::reduce::cycles::family::{
    column_values, evaluate, prove_columns_stream, FamilyProver,
};
use binary_jolt_prover::state::{
    Host, HostMembers, MemberGroup, QueuedMembers, TakeHostedOutcomes,
};
use binary_jolt_transcript::event::{EventId, Message, Sends};
use binary_jolt_transcript::schedule::Output;
use binary_jolt_transcript::LaneInspection;
use binary_jolt_transcript::ScriptedLaneInspection;
use binary_jolt_verifier::commitment::{BitsCommitmentScheme, BitsGeometry, BitsOpening};
use binary_jolt_verifier::grinding::{FrontEndSite, PhaseTable, RoundBatch, VectorProver};
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::points::equality_table;
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::proof::stream::{ProofChannel, Stream};
use binary_jolt_verifier::proof::{geometry as schedule, BatchProof, BitsColumns};
use binary_jolt_verifier::stages::engine::Decoded;
use binary_jolt_verifier::stages::hosted::HostSchedule;
use binary_jolt_verifier::stages::reduce::cycles as reduce_cycles;
use binary_jolt_verifier::stages::reduce::cycles::columns::{self, ColumnsClaim};
use binary_jolt_verifier::stages::reduce::cycles::family::{
    FamilyMember, TensorClaim, TensorRead, Window, FAMILY_DEGREE,
};
use binary_jolt_verifier::stages::reduce::cycles::verify::{verify_drawn, ReductionShape};
use binary_jolt_verifier::statement::{CheckedInputs, Statement};
use binary_jolt_verifier::transcript::{preamble, recorded_fixture, RecordedTranscript};
use binary_jolt_verifier::verifier::SheetFold;
use binary_jolt_verifier::whir::{params::ParameterSet, params::TraceOpening, WhirBits};
use jolt_field::{One, Zero, F128};
use jolt_kernels::KernelContext;
use jolt_poly::{CompressedPoly, UnivariatePoly};
use jolt_sumcheck::{ProveRounds, SumcheckError};
use jolt_transcript::{ClearDomain, FieldTranscript, Script, ScriptedTranscript, Transcript};
use rand::{rngs::StdRng, Rng, SeedableRng};
use std::borrow::Cow;
use std::fmt::Display;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
const LOG_T: usize = 6;
const REDUCE: &str = "reduce.cycles";
fn random(rng: &mut StdRng) -> F128 {
    F128::from_raw(rng.gen())
}
fn boolean(bit: bool) -> F128 {
    if bit {
        F128::one()
    } else {
        F128::zero()
    }
}
fn set(rows: &mut [BitsRow], (column, row): (usize, u64), bit: bool) {
    let word = &mut rows[row as usize][column / 64];
    *word = (*word & !(1 << (column % 64))) | (u64::from(bit) << (column % 64));
}

fn flip(rows: &mut [BitsRow], (column, row): (usize, u64)) {
    rows[row as usize][column / 64] ^= 1 << (column % 64);
}

/// Windows of every kind on `s` variables: `Eq` at a field point, `Eq` at a Boolean point
/// and `Table`, in rotation from `kind`.
fn windows(s: usize, kind: usize, rng: &mut StdRng) -> Vec<Window> {
    let mut windows = Vec::new();
    let (mut left, mut kind) = (s, kind);
    while left > 0 {
        let v = rng.gen_range(1..=4).min(left);
        windows.push(match kind % 3 {
            0 => Window::Eq((0..v).map(|_| random(rng)).collect()),
            1 => Window::Eq((0..v).map(|_| boolean(rng.gen())).collect()),
            _ => Window::Table((0..1 << v).map(|_| random(rng)).collect()),
        });
        left -= v;
        kind += 1;
    }
    windows
}

struct Fixture {
    statement: Statement,
    preprocessing: ProverPreprocessing<TransparentBits>,
    /// The program's witness, before any segment bit.
    base: BinaryJoltWitness,
    layout: Layout,
    placement: Placement,
    /// The committed table: the trace sheet with its segment bits, then the growth sheets.
    rows: Vec<BitsRow>,
    /// Synthetic claims valued on `rows`.
    claims: Vec<TensorClaim>,
}

fn fixture(exponents: &[u32], seed: u64) -> Fixture {
    let (statement, preprocessing, base) = program_fixture_under(
        Program::CountingLoop,
        LOG_T as u8,
        ProgramMode::Committed,
        Configuration::RV64I,
    );
    let layout = base.layout().clone();
    assert_eq!(layout.log_sheets(), 0, "the loop's trace is one sheet");
    let mut rng = StdRng::seed_from_u64(seed);
    let placement = Placement::new(&layout, LOG_T, exponents).unwrap();
    let mut rows = base.bits().to_vec();
    rows.resize((placement.committed_sheets() as usize) << LOG_T, [0; 4]);
    let mut claims = Vec::new();
    for (j, &rect) in placement.rects().iter().enumerate() {
        let size = (rect.log_columns + rect.log_rows) as usize;
        for x in 0..1u64 << size {
            set(&mut rows, rect.cell(x), rng.gen());
        }
        for kind in 0..2 {
            claims.push(TensorClaim {
                reads: vec![TensorRead {
                    rect,
                    windows: windows(size, j + kind, &mut rng),
                    omitted: (0..1usize << rect.log_columns)
                        .filter(|_| rng.gen_ratio(1, 5))
                        .collect(),
                }],
                value: F128::zero(),
            });
        }
    }
    for claim in &mut claims {
        claim.value = evaluate(claim, &rows);
    }
    Fixture {
        statement,
        preprocessing,
        base,
        layout,
        placement,
        rows,
        claims,
    }
}

/// `Σ_i γ_i v_i` with each `v_i` enumerated on `rows`: the sum the member's rounds prove.
fn true_sum(member: &FamilyMember, rows: &[BitsRow]) -> F128 {
    member
        .claims()
        .iter()
        .zip(member.gammas())
        .map(|(claim, &gamma)| gamma * evaluate(claim, rows))
        .sum()
}

/// A dishonest family member: honest rounds on its table, each shifted by the running
/// error `e·(1 − X)` so that the messages sum to its false claim. It reports `degrees`.
struct Shifted {
    inner: FamilyProver,
    claim: F128,
    error: F128,
    degrees: Vec<usize>,
}

impl ProveRounds<F128> for Shifted {
    fn num_rounds(&self) -> usize {
        self.degrees.len()
    }

    fn prove_round(
        &mut self,
        bind: Option<F128>,
        round: usize,
        previous_claim: F128,
    ) -> Result<UnivariatePoly<F128>, SumcheckError<F128>> {
        if let Some(r) = bind {
            self.error *= F128::one() - r;
        }
        let honest = self.inner.prove_round(bind, round, previous_claim)?;
        let mut coefficients = honest.coefficients().to_vec();
        coefficients.resize(coefficients.len().max(2), F128::zero());
        coefficients[0] += self.error;
        coefficients[1] -= self.error;
        Ok(UnivariatePoly::new(coefficients))
    }

    fn finish_rounds(&mut self, bind: F128) -> Result<(), SumcheckError<F128>> {
        self.inner.finish_rounds(bind)
    }
}

impl HostedProver for Shifted {
    fn absorbs_input(&self) -> bool {
        self.inner.absorbs_input()
    }

    fn degrees(&self) -> &[usize] {
        &self.degrees
    }

    fn reduces_family(&self) -> bool {
        self.inner.reduces_family()
    }

    fn input_claim(&self) -> F128 {
        self.claim
    }

    fn output_claims(&self) -> Result<Vec<F128>, SumcheckError<F128>> {
        self.inner.output_claims()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tamper {
    None,
    /// The verifier receives `C[y] + 1`.
    Column(usize),
    /// One stored coefficient of one `reduce.cycles` round changes, and with it `c_end`.
    Round(usize, usize),
    /// The verifier receives `u + 1` for `open.columns`.
    Residual,
    /// One endpoint partial is changed.
    Partial(usize),
    /// One stored coefficient of one `open.columns` round is changed.
    ColumnsRound(usize, usize),
    /// The first claim is false: sent and proved by a shifted member for synthetic
    /// claims, received by the verifier for `ℓ_start`.
    ClaimValue,
    /// A bit of this cell differs from the bits the claims were valued on; the prover
    /// commits and proves the changed table with a shifted member.
    SegmentBit((usize, u64)),
    /// The prover commits this cell changed and proves everything from the old table.
    StaleTable((usize, u64)),
    /// The family member reports one round more than the shape's.
    Widened,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ZeroWeight {
    Coefficient,
}

/// Armed after the family's gamma draws: four native batch coefficients precede
/// its coefficient.
struct ZeroChallenges {
    zero: Option<ZeroWeight>,
    armed: Arc<AtomicBool>,
    draws: usize,
}

impl Script<F128> for ZeroChallenges {
    const UNPRICED: bool = false;

    fn draw(&mut self, challenges: &mut [F128]) {
        if !self.armed.load(Ordering::Relaxed) {
            return;
        }
        for challenge in challenges {
            if let (Some(ZeroWeight::Coefficient), 4) = (self.zero, self.draws) {
                *challenge = F128::zero();
            }
            self.draws += 1;
        }
    }
}

struct Proved {
    zero: Option<ZeroWeight>,
    /// The family claims the verifier holds.
    claims: Vec<TensorClaim>,
    /// The table the prover proved from.
    proving: Vec<BitsRow>,
    /// The committed table.
    bits: Arc<[BitsRow]>,
    geometry: BitsGeometry,
    /// The transcript before the commitment, and the commitment.
    start: RecordedTranscript,
    commitment: <WhirBits as BitsCommitmentScheme>::Commitment,
    /// The transcript before any family claim is absorbed for `reduce.cycles`.
    before: RecordedTranscript,
    upstream: UpstreamBatches,
    proof: BatchProof<BitsColumns>,
    point: Vec<F128>,
    outcome: HostedOutcome,
    /// The transcript after `reduce.cycles`.
    after: LaneInspection,
    member: FamilyMember,
    /// The native `reduce.cycles` plan with the family member hosted.
    plan: PhaseTable,
    native_plan: PhaseTable,
}

fn checked<'a>(
    fixture: &'a Fixture,
    witness: &BinaryJoltWitness,
) -> CheckedInputs<'a, TransparentBits> {
    CheckedInputs::of_statement(
        &fixture.preprocessing,
        &fixture.statement,
        witness.trace_exponent().unwrap(),
        witness.layout().log_K_ram() as u8,
        witness.final_pc(),
    )
    .unwrap()
}

/// Proves every batch through `reduce.cycles` with the family member hosted.
fn pipeline(fixture: &Fixture, tamper: Tamper) -> Proved {
    pipeline_with_zero(fixture, tamper, None)
}

fn pipeline_with_zero(fixture: &Fixture, tamper: Tamper, zero: Option<ZeroWeight>) -> Proved {
    prove(fixture, tamper, zero).unwrap()
}

fn prove(
    fixture: &Fixture,
    tamper: Tamper,
    zero: Option<ZeroWeight>,
) -> Result<Proved, BinaryJoltProverError> {
    let mut proving = fixture.rows.clone();
    let mut committed = fixture.rows.clone();
    match tamper {
        Tamper::SegmentBit(cell) => {
            flip(&mut proving, cell);
            flip(&mut committed, cell);
        }
        Tamper::StaleTable(cell) => flip(&mut committed, cell),
        _ => {}
    }
    let witness = BinaryJoltWitness::from_bits(
        fixture.layout.clone(),
        StaticBytecode::new(Arc::clone(fixture.base.bytecode())).unwrap(),
        proving[..1 << LOG_T].into(),
        fixture.base.initial_ram().to_vec(),
        fixture.base.final_pc(),
    )
    .unwrap();
    let checked = checked(fixture, &witness);
    let mut transcript = preamble::<TransparentBits, RecordedTranscript>(&checked, 1).unwrap();
    let start = transcript.fork();
    let log_committed = fixture.placement.log_committed_sheets();
    let geometry = BitsGeometry {
        log_rows: LOG_T + log_committed,
    };
    let bits: Arc<[BitsRow]> = committed.into();
    let (parameters, public) = (ParameterSet::default(), TraceOpening::Public);
    let (commitment, _) = WhirBits::commit(
        &(),
        HashSuite::Sha3_256,
        &parameters,
        geometry,
        public,
        &bits,
        &mut transcript,
    )
    .unwrap();
    let mut vectors = VectorProver::for_statement(checked.phase_plan().unwrap());
    let backend = BinaryJoltBackend::optimized();
    let mut context = KernelContext::<_, _, BinaryJoltPlane, _>::with_plane(
        &backend,
        Box::new(narrow(&witness).plane_view()),
        proof_state(&fixture.preprocessing, &witness),
    );
    let up = upstream_batches(&checked, &mut context, &mut transcript, &mut vectors);

    let mut claims = fixture.claims.clone();
    let before = transcript.fork();
    if tamper == Tamper::ClaimValue {
        claims[0].value += F128::one();
    }
    for claim in &claims {
        transcript.append(&claim.value);
    }
    let armed = Arc::new(AtomicBool::new(false));
    let mut transcript = ScriptedTranscript::scripted_by(
        transcript,
        ZeroChallenges {
            zero,
            armed: Arc::clone(&armed),
            draws: 0,
        },
    );
    let mut drawn = None;
    let proved = prover_stages::reduce::cycles::prove_hosting(
        &checked,
        &mut context,
        &mut transcript,
        &up.router_slots.output,
        &up.router_cycles.output,
        &up.memory_read.output,
        &up.memory_value.output,
        &up.memory_bytecode.output,
        |transcript, context| {
            let member = FamilyMember::draw(
                claims.clone(),
                LOG_T,
                log_committed,
                fixture.layout.log_sheets(),
                transcript,
            )?;
            armed.store(true, Ordering::Relaxed);
            let family = FamilyProver::new(&member, &proving)?;
            let error = member.input_claim() - true_sum(&member, &proving);
            let mut degrees = member.degrees();
            if tamper == Tamper::Widened {
                degrees.push(FAMILY_DEGREE);
            }
            let hosted: Box<dyn HostedProver> = if error == F128::zero() && degrees.len() == LOG_T {
                Box::new(family)
            } else {
                Box::new(Shifted {
                    inner: family,
                    claim: member.input_claim(),
                    error,
                    degrees,
                })
            };
            context.apply_state(HostMembers {
                group: MemberGroup::Family,
                members: vec![hosted],
            });
            drawn = Some(member);
            Ok(())
        },
    );
    if tamper == Tamper::Widened {
        let queued = QueuedMembers(Host::Reduction, |member| member.degrees().len());
        assert_eq!(context.apply_state(queued).concat(), [LOG_T + 1]);
    }
    let (proof, output) = proved?;
    let mut outcomes = context.apply_state(TakeHostedOutcomes(MemberGroup::Family));
    assert_eq!(outcomes.len(), 1);
    let transcript = transcript.into_inner();
    let member = drawn.unwrap();

    let layout = checked.layout();
    let (t, b, a, m) = (
        checked.log_T(),
        layout.log_K_bytecode(),
        layout.log_K_ram(),
        checked.program_shape().log_image_words(),
    );
    let native_plan = PhaseTable::new(t, b, a, m).unwrap();
    let mut plan = native_plan.clone();
    let native = schedule(t, b, a, m).unwrap().reduce_cycles;
    let hosted = HostSchedule::new(
        &binary_jolt_verifier::stages::hosted::boolean_rounds(native.degree_schedule()),
        &[&member.degrees()],
    )
    .unwrap();
    plan.host(RoundBatch::Reduction, hosted.degrees()).unwrap();
    Ok(Proved {
        zero,
        claims,
        proving,
        bits,
        geometry,
        start,
        commitment,
        before,
        upstream: up,
        proof,
        point: output.point,
        outcome: outcomes.remove(0),
        after: transcript.state(),
        member,
        plan,
        native_plan,
    })
}

/// The family closure's branch and the endpoint of the hosted member.
#[derive(Debug)]
struct Run {
    grows: bool,
    point: Vec<F128>,
}

/// Verifies `reduce.cycles` with the family member hosted, its closure and the opening,
/// from the prover's transcript before the family claims. The prover's closure and
/// opening run on a fork of the verifier's transcript. `Err` is the verifier's rejection.
fn verify(fixture: &Fixture, proved: &Proved, tamper: Tamper) -> Result<Run, String> {
    let checked = checked(fixture, &fixture.base);
    let log_committed = fixture.placement.log_committed_sheets();
    let mut t = proved.before.fork();
    let claims = proved.claims.clone();
    for claim in &claims {
        t.append(&claim.value);
    }
    let up = &proved.upstream;
    let inputs = reduce_cycles::verify::from_upstream(
        &checked,
        &up.router_slots.output,
        &up.router_cycles.output,
        &up.memory_read.output,
        &up.memory_value.output,
        &up.memory_bytecode.output,
    )
    .map_err(at(REDUCE))?;
    let armed = Arc::new(AtomicBool::new(false));
    let mut t = ScriptedTranscript::scripted_by(
        t,
        ZeroChallenges {
            zero: proved.zero,
            armed: Arc::clone(&armed),
            draws: 0,
        },
    );
    let shape = ReductionShape::hosted(LOG_T);
    let challenges = inputs.batch.draw_challenges(&mut t).map_err(at(REDUCE))?;
    let member = FamilyMember::draw(
        claims,
        LOG_T,
        log_committed,
        fixture.layout.log_sheets(),
        &mut t,
    )
    .map_err(at("family"))?;
    armed.store(true, Ordering::Relaxed);

    let mut values = proved.proof.values.0.clone();
    let mut rounds = proved.proof.rounds.clone();
    match tamper {
        Tamper::Column(y) => values[y] += F128::one(),
        Tamper::Round(round, k) => {
            let polynomial = &mut rounds.round_polynomials[round];
            let mut coefficients = polynomial.coeffs_except_linear_term().to_vec();
            coefficients[k] += F128::one();
            *polynomial = CompressedPoly::new(coefficients);
        }
        _ => {}
    }
    inputs.batch.check_width(values.len()).map_err(at(REDUCE))?;
    let mut evidence = Decoded::hosted(REDUCE, &mut t, &rounds, values.clone());
    let reduced = verify_drawn(
        &shape,
        &mut evidence,
        inputs,
        &challenges,
        Some(member.clone()),
        &mut ClearDomain,
    )
    .map_err(at(REDUCE))?;
    let point = reduced.output.point;
    let mut t = t.into_inner();
    if tamper == Tamper::None {
        assert_eq!(
            t.state(),
            proved.after,
            "transcripts diverge after reduce.cycles"
        );
        assert_eq!(point, proved.point);
        assert_eq!(proved.outcome.point, point, "the family ends at r_6");
        assert_eq!(member, proved.member);
    }

    if matches!(tamper, Tamper::Round(_, _)) {
        assert_ne!(point, proved.point, "the changed round changes r_6");
    }
    let mut p = t.fork();
    let mut folded = None;
    let mut columns_claim = None;
    let opening = match reduced.deferred {
        None => {
            assert!(!member.grows());
            let prover_fold = SheetFold::new(&fixture.layout, &values, &point, &mut p).unwrap();
            let prover_rho = p.challenge_vector(LOG_SHEET_COLUMNS).unwrap();
            let fold =
                SheetFold::new(&fixture.layout, &values, &point, &mut t).map_err(at("fold"))?;
            let rho = t.challenge_vector(LOG_SHEET_COLUMNS).unwrap();
            assert_eq!(
                (&prover_fold.row_point, &prover_rho),
                (&fold.row_point, &rho)
            );
            let (fold, rho) = folded.insert((fold, rho));
            BitsOpening {
                geometry: proved.geometry,
                column_point: rho,
                row_point: &fold.row_point,
                columns: &fold.columns,
            }
        }
        Some(mut deferred) => {
            assert!(member.grows());
            assert_eq!(deferred.point, point);
            let weight = deferred.weight;
            let honest = honest_residual(&member, &proved.proving, &point, weight);
            if tamper == Tamper::None {
                assert_eq!(weight, proved.outcome.weight());
                assert_eq!(
                    deferred.residual,
                    proved.outcome.residual(),
                    "u = c_F·λ·c_end(F)"
                );
                assert_eq!(deferred.residual, honest);
            }
            if tamper == Tamper::Residual {
                deferred.residual += F128::one();
            }
            let honest_columns =
                column_values(&proved.proving, member.log_committed_sheets(), &point).unwrap();
            let mut wire = Output::default();
            let prover_claim = prove_columns_stream(
                &member,
                &proved.proving,
                &point,
                &honest_columns[..member.trace_columns()],
                weight,
                honest,
                (&mut p, &mut wire),
                &mut ColumnTamper(tamper),
            )
            .unwrap();
            let bytes = wire.into_bytes();
            let mut channel = ProofChannel {
                stream: Stream::new(&bytes, 0),
                transcript: t,
            };
            let verified =
                columns::verify_stream(&deferred, &values, &mut channel, &mut ClearDomain);
            t = channel.transcript;
            let (q, partials) = verified.map_err(at("open.columns"))?;
            let claim = ColumnsClaim::at(&point, &q, partials);
            assert_eq!(claim, prover_claim);
            let opening = columns_claim.insert(claim).opening();
            assert_eq!(opening.geometry, proved.geometry);
            opening
        }
    };
    let (geometry, parameters) = (proved.geometry, ParameterSet::default());
    let (mut commit, mut retain) = (proved.start.fork(), proved.start.fork());
    let mode = TraceOpening::Public;
    let (_, state) = WhirBits::commit(
        &(),
        HashSuite::Sha3_256,
        &parameters,
        geometry,
        mode,
        &proved.bits,
        &mut commit,
    )
    .unwrap();
    let retained = WhirBits::verify_commit(
        &(),
        HashSuite::Sha3_256,
        geometry,
        mode,
        &proved.commitment,
        &mut retain,
    )
    .unwrap();
    let opening_proof = WhirBits::open(&(), state, &opening, &mut p).unwrap();
    WhirBits::verify_opening(&(), retained, &opening, &opening_proof, &mut t)
        .map_err(at("opening"))?;
    assert_eq!(p.state(), t.state());
    Ok(Run {
        grows: member.grows(),
        point,
    })
}

/// Changes one sent field of `open.columns`: a partial or a round coefficient.
struct ColumnTamper(Tamper);

impl Sends<F128> for ColumnTamper {
    fn send<'f>(&mut self, event: &EventId<'_>, fields: &'f [F128]) -> Cow<'f, [F128]> {
        let at = match (self.0, event.message) {
            (Tamper::Partial(b), Message::Output) => b,
            (Tamper::ColumnsRound(round, k), Message::Round) if event.occurrence == round => k,
            _ => return Cow::Borrowed(fields),
        };
        let mut fields = fields.to_vec();
        fields[at] += F128::one();
        Cow::Owned(fields)
    }
}

fn at<E: Display>(step: &'static str) -> impl Fn(E) -> String {
    move |error| format!("{step}: {error}")
}

fn run(fixture: &Fixture, tamper: Tamper) -> Result<Run, String> {
    verify(fixture, &pipeline(fixture, tamper), tamper)
}

/// `u = c_F·λ·Σ_z Ω(r_6, z) A(z)`, from the committed table directly.
fn honest_residual(member: &FamilyMember, rows: &[BitsRow], r6: &[F128], weight: F128) -> F128 {
    let values = column_values(rows, member.log_committed_sheets(), r6).unwrap();
    let weights = member.column_weights(r6).unwrap();
    weight
        * weights
            .iter()
            .zip(&values)
            .map(|(&w, &a)| w * a)
            .sum::<F128>()
}

/// A cell of `rect` where one of `claims` on it has a nonzero weight.
fn segment_cell(claims: &[TensorClaim], rect: Rect) -> Option<(usize, u64)> {
    claims
        .iter()
        .flat_map(|claim| &claim.reads)
        .filter(|read| read.rect == rect)
        .find_map(|read| {
            (0..1u64 << read.variables())
                .map(|x| rect.cell(x))
                .find(|&(column, row)| read.lifted_at_cell(column, row) != F128::zero())
        })
}

const TRACE: &[u32] = &[5, 3, 1];
const GROWTH: &[u32] = &[LOG_T as u32 + 8, 4];
const TALL: &[u32] = &[LOG_T as u32 + 9, 6];

#[test]
fn the_fixture_layout_has_one_trace_sheet_and_spare_columns() {
    assert_eq!(fixture(TRACE, 1).placement.log_committed_sheets(), 0);
    assert_eq!(fixture(GROWTH, 2).placement.log_committed_sheets(), 1);
    let tall = fixture(TALL, 3);
    assert_eq!(tall.placement.log_committed_sheets(), 2);
    assert!(tall.placement.rects()[0].log_rows as usize > LOG_T);
}

/// The family member shares every `reduce.cycles` round at a degree the native maximum
/// covers, so hosting it leaves the round schedule and the plan unchanged.
fn assert_hosted_in_place(proved: &Proved) {
    assert_eq!(proved.outcome.point.len(), LOG_T);
    assert_eq!(proved.outcome.scale, F128::one());
    assert_eq!(proved.plan, proved.native_plan);
    let sites = proved
        .plan
        .nonce_sites()
        .filter(|(site, _)| {
            matches!(
                site,
                FrontEndSite::Round {
                    batch: RoundBatch::Reduction,
                    ..
                }
            )
        })
        .count();
    assert_eq!(sites, proved.proof.rounds.pow_nonces.len());
}

#[test]
fn trace_sheet_segments_open_through_the_t_branch_without_new_rounds() {
    for seed in 0..2 {
        let fixture = fixture(TRACE, 10 + seed);
        let proved = pipeline(&fixture, Tamper::None);
        assert_hosted_in_place(&proved);
        let run = verify(&fixture, &proved, Tamper::None).unwrap();
        assert!(!run.grows);
        assert_eq!(run.point, proved.point);
    }
}

#[test]
fn growth_segments_open_through_open_columns() {
    for (exponents, seed) in [(GROWTH, 20), (TALL, 22)] {
        let fixture = fixture(exponents, seed);
        let proved = pipeline(&fixture, Tamper::None);
        assert_hosted_in_place(&proved);
        let run = verify(&fixture, &proved, Tamper::None).unwrap();
        assert!(run.grows);
    }
}

#[test]
fn the_t_branch_terminal_is_the_direct_linear_functional_of_c() {
    let fixture = fixture(TRACE, 30);
    let member = FamilyMember::draw(
        fixture.claims.clone(),
        LOG_T,
        0,
        0,
        &mut recorded_fixture(b"segment-terminal"),
    )
    .unwrap();
    let mut rng = StdRng::seed_from_u64(31);
    let r6: Vec<F128> = (0..LOG_T).map(|_| random(&mut rng)).collect();
    let c = column_values(&fixture.rows, 0, &r6).unwrap();
    // Dense: Σ_z Ω(r_6, z)·Bits(r_6, z), each factor the cycle extension of its cells.
    let eqs = equality_table(&r6).unwrap();
    let mut dense = F128::zero();
    for column in 0..256 {
        let (mut weight, mut bits) = (F128::zero(), F128::zero());
        for (x, &e) in eqs.iter().enumerate() {
            weight += e * member.weight_at_cell(column, x as u64);
            if fixture.rows[x][column / 64] >> (column % 64) & 1 == 1 {
                bits += e;
            }
        }
        dense += weight * bits;
    }
    assert_eq!(member.trace_terminal(&r6, &c).unwrap(), dense);
    assert!(member.trace_terminal(&r6, &c[..255]).is_err());
}

mod rejection;
