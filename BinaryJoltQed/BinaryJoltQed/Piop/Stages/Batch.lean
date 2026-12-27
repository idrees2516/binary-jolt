import BinaryJoltQed.Piop.Stages.Scope
import BinaryJoltQed.Piop.Stages.Window
import BinaryJoltQed.Piop.Stages.Sumcheck

/-!
# One batch of Sum-checks as a stage

A *batch* runs several Sum-checks at once, on one combined polynomial over one set of rounds. Each
Sum-check of the batch is a *member*. Member `m` has an input claim `∑_{y ∈ {0,1}^ℓ_m} f_m(y) =
v_m` about a polynomial `f_m` in `ℓ_m` variables of the committed data. Its variables occupy `ℓ_m`
of the `n` rounds of the batch, its *window*, given by an injective map from its variables to the
rounds. Rounds are numbered in draw order from `0`, and round `j` binds the variable `X_j`. In
every round outside its window the member is idle: it is extended to all `n` rounds by the *idle
factor* `∏_{j ∉ window} (1 − X_j)`, which is `1` at `X_j = 0` and `0` at `X_j = 1`, so that the
extended polynomial `f̂_m` has the same sum over `{0,1}ⁿ` as `f_m` over `{0,1}^ℓ_m`.

The verifier runs the batch as follows.

1. It draws one *batching coefficient* `β_m` for every member, uniformly and independently. The
   *combined claim* is `∑_m β_m v_m`, the sum over `{0,1}ⁿ` of `g = ∑_m β_m f̂_m`.
2. The Sum-check over `g` reduces the combined claim to the claim `g(r) = v'` at the point
   `r = (r₀, …, r_{n−1})` of its challenges, the *batch point*.
3. The prover sends the values the members leave as output claims, of a type `SentOut`.
4. The *terminal check*: from these values the verifier computes each member's *term* `t_m`, the
   value of `f_m` at the member's point `r|_window` that they imply, and checks
   `v' = ∑_m β_m · s_m(r) · t_m`, where `s_m(r) = ∏_{j ∉ window} (1 − r_j)` is the idle factor at
   `r`. The *weight* of member `m` is `β_m · s_m(r)`.

A member may *defer* its terminal: then its term is not computed, the verifier checks nothing,
and it outputs the *residual* `v' − ∑_{m not deferred} β_m s_m(r) t_m`, which a later stage
checks against the deferred member's weighted value.

```
protocol
  input x
  verifier sends challenge β : B.Member → F128
  run e, oracles o' ← fun _ =>
    sumcheckWithSchedule (B.combinedPoly x β) B.degree ⟨B.combinedClaim x β⟩
  prover sends sent : B.SentOut := B.honestSent x (B.points x e.point) o'
  verifier checks "terminal" : B.Terminal x e.point β e.value sent
  output B.makeOutput x (B.points x e.point) β sent (B.residual x e.point β e.value sent),
    oracles o'
```

The `run` line is the Sum-check over `g` from the combined claim, and its output `e` is the
evaluation claim `g(e.point) = e.value`; `B.Terminal` is the terminal check above and
`B.residual` the residual.

**An example.** A batch of three members `a`, `b`, `c` over `n = 4` rounds, from the input
claims `v_a, v_b, v_c`: `f_a` in four variables on all rounds (`MemberWindow.full`); `f_b` in two
variables on rounds `2` and `3` (`MemberWindow.range 2 2 (by decide)`, a tail-aligned window); and
`f_c = eq(τ, ·) · p` with `p` in two variables on rounds `0` and `1`
(`MemberWindow.range 0 2 (by decide)`), for a challenge `τ` drawn before the batch. The proof in
`MemberWindow.range offset len fits` is `offset + len ≤ n`, here `2 + 2 ≤ 4` and `0 + 2 ≤ 4`. The
prover sends the evaluations `y_a = f_a(r)`, `y_b = f_b(r₂, r₃)` and `y_c = p(r₀, r₁)`. One writes:

* `In`: a record with the fields `τ`, `v_a`, `v_b`, `v_c`, and `claim` reads `v_a`, `v_b`, `v_c`.
* `summand`: `f_a`, `f_b`, and for `c` the whole product `eq(x.τ, ·) · p`. A member's polynomial
  is the polynomial whose sum its input claim states, so it includes the `eq` factor.
* `SentOut`: a record with the fields `y_a`, `y_b`, `y_c`.
* `Points`: a record with the members' points `r`, `(r₂, r₃)` and `(r₀, r₁)`, and `points x r`
  reads them from `r`.
* `term`: the value of each member's polynomial at its point that the sent values imply:
  `t_a = y_a`, `t_b = y_b` and `t_c = eq(τ, (r₀, r₁)) · y_c`, the verifier computing
  `eq(τ, (r₀, r₁))` itself. No term carries a coefficient or an idle factor.
* `makeOutput`: the claims `f_a(r) = y_a`, `f_b(r₂, r₃) = y_b` and `p(r₀, r₁) = y_c`.

The idle factors are `s_a(r) = 1`, `s_b(r) = (1 − r₀)(1 − r₁)` and `s_c(r) = (1 − r₂)(1 − r₃)`,
and the terminal check is
`v' = β_a y_a + β_b (1 − r₀)(1 − r₁) y_b + β_c (1 − r₂)(1 − r₃) eq(τ, (r₀, r₁)) y_c`.

**Where the input claims come from.** `In` holds everything the batch reads before its
coefficients, and the batch's `run` line builds it from names bound on earlier lines of the
block. A challenge such as `τ` comes from the one-draw stage `drawStage` on an earlier line,
whose output `drawn` holds it as `drawn.value`. A value that the prover sends before the batch,
such as an input claim of Rust's input message, comes from the one-send stage `sendStage`, whose
output `message` holds it as `message.value`. If the block's input `x` held `v_a` and `v_c` and
the prover sent `v_b`, the batch's line would read
`run e ← fun _ => B.stage.script ⟨drawn.value, x.v_a, message.value, x.v_c⟩`, with `B` the
batch.

**A deferred member.** If `b` deferred (`deferred := some b`), because a later stage checks
`f_b(r₂, r₃)`, the verifier would not read `t_b` and would check nothing at the end of the batch.
`makeOutput` would receive the residual
`ρ = v' − β_a y_a − β_c (1 − r₂)(1 − r₃) eq(τ, (r₀, r₁)) y_c` and output the claim
`ρ = β_b (1 − r₀)(1 − r₁) f_b(r₂, r₃)`, whose points and coefficient the later stage reads.

**A side family.** A batch may also carry a claim that is not a sum: a family of polynomials
in its rounds, of degree at most the round's degree in each variable, that the input claims say
are zero and the output claims say vanish at the batch point. The verifier does nothing more, and
the error is the batch's error. `BatchSide.lean` defines the family (`Batch.Side`), the stage
(`Batch.stageWithSide`) and its certificate (`Batch.stageWithSide_cert`).

## Main definitions

* `sumcheckWithSchedule`: the Sum-check with a degree for each round, from a sum claim to an
  evaluation claim.
* `BatchSpec`: the public data of a batch: its members, rounds, windows, degrees, input claims,
  terms and output claims.
* `Batch`: a batch with the members' polynomials, the honest prover's values and the meaning of
  its input and output claims.
* `BatchSpec.combinedClaim`, `Batch.combinedPoly`: the combined claim `∑_m β_m v_m` and the
  combined polynomial `g = ∑_m β_m f̂_m`.
* `Batch.script`: the batch, one `protocol` block; `Batch.stage`: the batch as a stage.
* `BatchSpec.expected`, `BatchSpec.Terminal`, `BatchSpec.residual`: the expected final value
  `∑_m β_m s_m(r) t_m`, the terminal check and the residual of a deferred member.
* `BatchSpec.spec`, `BatchSpec.degreeBound`: the messages and challenges of a batch, and the
  largest degree of a round.
* `BatchSpec.decode`, `BatchSpec.point`, `BatchSpec.finalValue`, `BatchSpec.roundChecks`: the
  decoded rounds from a claimed sum, the batch point, the final value and the round checks, each
  at the batch's own degree schedule.
* `BatchSpec.transcript`, `BatchSpec.checks`, `BatchSpec.output`: the transcript of a run, the
  verifier's checks on it and its output claims.
* `BatchSpec.rbrError`, `BatchSpec.errBound`: the error of each challenge and their sum.

## Main statements

* `eval_sumcheckWithSchedule`: the verifier of the Sum-check with a degree schedule makes the
  round checks of the decoded rounds and outputs the evaluation claim at their point.
* `Batch.script_eq_bind`: the block is the draw, the Sum-check and the terminal, by `rfl`.
* `Batch.eval_stage`: on a full transcript, the verifier's checks are the round checks and then
  the terminal check `v' = ∑_m β_m s_m(r) t_m`, and its output claims carry the residual of a
  deferred member; the statement writes the sum out.
* `BatchSpec.expected_of_full`: with every window full and no deferred member, the expected
  final value is `∑_m β_m t_m`.

`BatchCert.lean` proves that a batch is certified (`Batch.stage_cert`) from the facts that its
instance proves about its members (`Batch.MemberFacts`).

## Implementation notes

The coefficients are drawn as one challenge of type `Member → F`, which is the same distribution
as one draw per member. The rounds are `sumcheckWithSchedule`, the scheduled Sum-check loop
`Hosted.scheduledSumcheck` with its output named as an evaluation claim; round `j` has degree
`degree j`, and every round has degree at least one, for the idle factors. The loop takes the
degrees indexed by the number of variables left after a round (`degreeLeft`), so the statements
pass it `degreeLeft degree`. Here the sent values are a message before the terminal check, and
Rust appends them to the transcript after the check
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, line 799); no challenge falls between
the two, so the order changes no challenge.

**What `Batch` covers of Rust's `verify`.**
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 684-810) runs one batch.
`Batch` covers the coefficients and the combined claim (lines 723-728), the rounds (733-736), the
sent values (740-743), the weights, the terms and the terminal check (745-798), and the append of
the sent values (799). The claims of hosted members, which Rust computes from the inputs
(711-713), are `claim`. Two parts of `verify` are other stages, on the lines before the batch in
a block:

* The input message (lines 706-710), in which the prover sends input claims that Rust binds
  before the coefficients, is the one-send stage `sendStage`. The batch then starts at the draw of
  the coefficients, and its input claims `In` carry values already sent.
* A challenge that a stage draws before its batch, such as the `γ` of `memory.read`, is the
  one-draw stage `drawStage`, a draw of the transcript
  (`crates/binary-jolt-verifier/src/stages/engine.rs::Evidence::draw`, lines 49-52).

A hosted member whose terminal returns `None` defers, and `verify` rejects a second one (lines
768-778). With a deferred member, `verify` writes the final value minus the expected sum to its
endpoint (`expected.close`, line 793) in place of the terminal check (line 795).

The prefix mode, which `router.slots` uses when it has gathers, replaces the rounds by a head, an
exit message and a tail; it is outside `Batch`. In `verify` it is the gathers (lines 719-722) and
the call of `crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` in place of the
rounds (lines 729-737).

## References

* `crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 684-810), as above: the
  weights, each a coefficient times the member's idle factor (lines 748-753), and the deferral of
  a member (lines 766-796), whose residual is the final value minus the expected sum.
* `crates/binary-jolt-verifier/src/proof.rs::batch_prelude` (line 369): the macro that declares a
  batch's members and their order.
* `specs/stage-declarations.md`, "Windows and weights": the weight of a member; "Prefix mode".
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp PFunctor FreeM
open Sumcheck (sumcheckChallenges sumcheckTarget)
open Verifier.Transcript (F128)
open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation

/-! ## The Sum-check with a degree schedule -/

/-- **The Sum-check with a degree schedule** over a polynomial `g` of the committed data in `n`
variables, from the sum claim `∑_{y ∈ {0,1}ⁿ} g(y) = v` to the evaluation claim `g(r) = v'`.
Round `j` (round `0` is drawn first) binds the variable `X_j`: the prover sends the round
polynomial of degree at most `degree j` without its coefficient of `X`, and the verifier draws
`r_j`. The output claim is at the point `r` of the challenges with the final value `v'`. It is
the Sum-check stage `sumcheck` with a degree for each round: with at least one round and
`degree j = b` for every `j`, its rounds are those of `sumcheck`.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 733-736) -/
def sumcheckWithSchedule {O : OracleBundle} {n : ℕ} (g : O.Data → MvPolynomial (Fin n) F128)
    (degree : Fin n → ℕ) :
    Choreo.OracleScript SumClaim O (EvalClaim n) O
      (Hosted.scheduledSumcheckProtocolSpec (Finset.univ.sup degree) (degreeLeft degree) n)
      Unit Unit :=
  Choreo.liftContext
    (fun σ => Hosted.scheduledSumcheck (sumcheckSummand O (Finset.univ.sup degree))
      (degreeLeft degree) n Unit (σ, (fun d => Hosted.boundedInput _ (g d), [])))
    (evalClaimLift O (Finset.univ.sup degree))

/-- **The verifier of the Sum-check with a degree schedule** on the transcript `tr` from the sum
claim `c`: with `gᵢ`, `rᵢ` the decoded rounds from the claimed sum `v`, it makes the round checks
`gᵢ(0) + gᵢ(1) = targetᵢ`, outputs the evaluation claim at `r = (r₀, …, r_{n−1})` with the value
`v' = g_{n−1}(r_{n−1})`, and keeps the committed data. -/
theorem eval_sumcheckWithSchedule {O : OracleBundle} {n : ℕ}
    (g : O.Data → MvPolynomial (Fin n) F128) (degree : Fin n → ℕ) (c : SumClaim) (d : O.Data)
    (tr : OracleTranscript
      (Hosted.scheduledSumcheckProtocolSpec (Finset.univ.sup degree) (degreeLeft degree) n)) :
    (sumcheckWithSchedule g degree c).eval d tr =
      let rounds := decodeRounds (Finset.univ.sup degree) (degreeLeft degree) n c.value tr
      (roundChecks (Finset.univ.sup degree) n c.value rounds,
        ⟨sumcheckChallenges F128 (Finset.univ.sup degree) n rounds,
          sumcheckTarget F128 (Finset.univ.sup degree) n c.value rounds⟩, d) := by
  obtain ⟨checks, value, point, keeps⟩ := eval_recordedLoop (Finset.univ.sup degree)
    (degreeLeft degree) n c.value (fun d => Hosted.boundedInput _ (g d)) d tr
  exact (Choreo.eval_liftContext (m := .oracle) _ (evalClaimLift O _) c d tr).trans
    (Prod.ext checks (Prod.ext (congrArg₂ EvalClaim.mk point value) keeps))

/-! ## The batch -/

/-- **The public data of a batch**, from input claims of type `In` to output claims of type
`Out`: what the verifier knows before any proof. It models Rust's `Batch` with its prelude, the
members' windows and degrees; a hosted member of Rust is a member like any other here, whose claim
and term the fields give.
`crates/binary-jolt-verifier/src/stages/engine.rs::Batch` (lines 506-564) -/
structure BatchSpec (In Out : Type) where
  /-- The members, one Sum-check each: a finite type with one element per member, such as
  `Fin 3` or an inductive type that names them. -/
  Member : Type
  /-- The members are finitely many, so that the combined claim and the terminal sum over them. -/
  [fintype : Fintype Member]
  /-- Members can be compared, so that the verifier can tell the deferred member from the others. -/
  [decEq : DecidableEq Member]
  /-- The number of rounds `n`, the number of variables of the combined polynomial. -/
  rounds : ℕ
  /-- The window of each member: its variable `k` is bound in round `(window m).coords k`, where
  round `0` is drawn first. A Rust window `(offset, len)` is `MemberWindow.range offset len`; a
  hosted member is tail-aligned, at offset `n − len`, and a native member's offset is its offset in
  the native block plus the block's offset (`native_offset`,
  `crates/binary-jolt-verifier/src/stages/engine.rs::verify`, line 740). -/
  window : Member → MemberWindow rounds
  /-- The degree of the round polynomial in round `j`. It bounds the degree in `X_j` of every
  member, which `MemberFacts.degree_le` asks of the instance, and is Rust's degree schedule
  (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, line 734). -/
  degree : Fin rounds → ℕ
  /-- Every round has degree at least one, the degree of an idle factor. -/
  degree_pos : ∀ j, 1 ≤ degree j
  /-- The member `m₀` whose terminal is deferred, if any. The verifier then skips the terminal
  check, and the output claims carry the residual `v' − ∑_{m ≠ m₀} β_m s_m(r) t_m`, which a later
  stage checks against `β_{m₀} s_{m₀}(r) f_{m₀}(r|_window)`. -/
  deferred : Option Member
  /-- What the terms and the output claims read of the batch point `r`. They see `r` only through
  `points x r`, so `Points` must give each member's point `r|_window` that its term or output
  claim names, and what a later stage needs to recompute the weight of a deferred member. The
  simplest choice is `r` itself, `Fin n → F128`; a record of the members' points is Rust's
  `Batch::Points`. -/
  Points : Type
  /-- The values the prover sends after the rounds, of any type: for a concrete batch, a record or
  a function of the members with the evaluations that the output claims name. -/
  SentOut : Type
  /-- The points, from the input claims and the batch point `r`; Rust's `Batch::points`
  (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, line 740). -/
  points : In → (Fin rounds → F128) → Points
  /-- The input claim `v_m` of each member, read from the input claims. -/
  claim : In → Member → F128
  /-- The term `t_m` of each member: the value of `f_m` at its point `r|_window` that the sent
  values imply, read from the points. It is unweighted: it carries neither the coefficient `β_m`
  nor the idle factor `s_m(r)`, which the verifier applies. The term of a deferred member is not
  read. Rust's `Batch::native_terminal` and `Hosted::terminal`
  (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 754 and 768). -/
  term : In → Points → SentOut → Member → F128
  /-- The output claims, from the points, the coefficients `β`, the sent values and the residual.
  The residual is `none` when no member defers and `some (v' − ∑_{m ≠ m₀} β_m s_m(r) t_m)` when
  `m₀` defers; the coefficients are passed so that the output claim of a deferred member can say
  that the residual is `β_{m₀} s_{m₀}(r) f_{m₀}(r|_window)`. -/
  makeOutput : In → Points → (Member → F128) → SentOut → Option F128 → Out

attribute [instance] BatchSpec.fintype BatchSpec.decEq

/-- **A batch** over the committed data `O`: its public data, the polynomial `f_m` of each member,
the values the honest prover sends, and what the input and output claims say about the data. -/
structure Batch (O : OracleBundle) (In Out : Type) extends BatchSpec In Out where
  /-- The polynomial `f_m` of each member in its own `(window m).len` variables, from the input
  claims and the committed data. -/
  summand : In → O.Data → (m : Member) → MvPolynomial (Fin (window m).len) F128
  /-- The values the honest prover sends, from the input claims, the points and the committed
  data. -/
  honestSent : In → Points → O.Data → SentOut
  /-- The input claims are true of the committed data. `MemberFacts` asks that `Pre x d` hold
  exactly when `v_m = ∑_y f_m(y)` for every member, so `Pre` can say nothing else; a fact that
  does not follow from these sums belongs in the frame of the block (`Stage.Cert.bindScope`). -/
  Pre : In → O.Data → Prop
  /-- The output claims are true of the committed data. `MemberFacts` asks that true output
  claims give each member's value as its term, and the deferred member's weighted value as the
  residual. -/
  Post : Out → O.Data → Prop

namespace BatchSpec

variable {In Out : Type} (B : BatchSpec In Out)

/-- The largest degree of a round. -/
def degreeBound : ℕ :=
  Finset.univ.sup B.degree

/-- The messages and challenges of the rounds. -/
abbrev roundsSpec : OracleProtocolSpec :=
  Hosted.scheduledSumcheckProtocolSpec B.degreeBound (degreeLeft B.degree) B.rounds

/-- The messages and challenges after the coefficients: the rounds, then the sent values. -/
abbrev roundsThenSentSpec : OracleProtocolSpec :=
  B.roundsSpec.append fun _ => OracleProtocolSpec.message B.SentOut fun _ => .done

/-- **The messages and challenges of a batch**: the coefficients, the rounds, the sent values. -/
abbrev spec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (B.Member → F128) B.roundsThenSentSpec

/-- **The combined claim** `∑_m β_m v_m`. -/
def combinedClaim (x : In) (β : B.Member → F128) : F128 :=
  ∑ m, β m * B.claim x m

/-- **The decoded rounds of a batch**: the round polynomials `gᵢ` and the challenges `rᵢ` of the
transcript `rounds`, from the claimed sum `claim` of the first round, which is the combined
claim `∑_m β_m v_m`. The prover sends each `gᵢ` of degree at most `degree i` without its
coefficient of `X`, which the verifier recovers from the target of the round (`decodeRounds`). -/
abbrev decode (claim : F128) (rounds : OracleTranscript B.roundsSpec) :
    OracleTranscript (Sumcheck.sumcheckProtocolSpec F128 B.degreeBound B.rounds) :=
  decodeRounds B.degreeBound (degreeLeft B.degree) B.rounds claim rounds

/-- **The batch point** `r = (r₀, …, r_{n−1})`: the challenges of the decoded rounds `tr`, in draw
order. -/
abbrev point
    (tr : OracleTranscript (Sumcheck.sumcheckProtocolSpec F128 B.degreeBound B.rounds)) :
    Fin B.rounds → F128 :=
  sumcheckChallenges F128 B.degreeBound B.rounds tr

/-- **The final value** `v' = g_{n−1}(r_{n−1})` of the decoded rounds `tr` from the claimed sum
`claim`: the value that the rounds claim for the combined polynomial at the batch point. -/
abbrev finalValue (claim : F128)
    (tr : OracleTranscript (Sumcheck.sumcheckProtocolSpec F128 B.degreeBound B.rounds)) : F128 :=
  sumcheckTarget F128 B.degreeBound B.rounds claim tr

/-- **The round checks** of the decoded rounds `tr` from the claimed sum `claim`:
`gᵢ(0) + gᵢ(1) = targetᵢ`, where the target is `claim` in the first round and `gᵢ₋₁(rᵢ₋₁)` after
it. They pass on every decoded transcript (`roundChecks_decodeRounds`). -/
abbrev roundChecks (claim : F128)
    (tr : OracleTranscript (Sumcheck.sumcheckProtocolSpec F128 B.degreeBound B.rounds)) :
    List Choreo.VerifierCheck :=
  Stages.roundChecks B.degreeBound B.rounds claim tr

/-- **The expected final value** at the batch point `r`: `∑_m β_m s_m(r) t_m` over the members
that do not defer. -/
def expected (x : In) (r : Fin B.rounds → F128) (β : B.Member → F128) (sent : B.SentOut) :
    F128 :=
  ∑ m, if B.deferred = some m then 0 else
    β m * (B.window m).idleScale r * B.term x (B.points x r) sent m

/-- **The expected final value of a batch with full windows and no deferred member** is the plain
weighted sum `∑_m β_m t_m`: every idle factor is `1`. -/
theorem expected_of_full (full : ∀ m, B.window m = MemberWindow.full) (no_defer : B.deferred = none)
    (x : In) (r : Fin B.rounds → F128) (β : B.Member → F128) (sent : B.SentOut) :
    B.expected x r β sent = ∑ m, β m * B.term x (B.points x r) sent m := by
  refine Finset.sum_congr rfl fun m _ => ?_
  have idle : (B.window m).idleScale r = 1 := by
    rw [full m]
    exact Finset.prod_eq_one fun j hj => absurd rfl ((MemberWindow.full.mem_idle).mp hj j)
  simp only [no_defer, reduceCtorEq, ite_false, idle, mul_one]

/-- **The terminal check** on the final value `v'` of the rounds: `v'` is the expected value,
unless a member defers. -/
def Terminal (x : In) (r : Fin B.rounds → F128) (β : B.Member → F128) (value : F128)
    (sent : B.SentOut) : Prop :=
  B.deferred ≠ none ∨ value = B.expected x r β sent

instance (x : In) (r : Fin B.rounds → F128) (β : B.Member → F128) (value : F128)
    (sent : B.SentOut) : Decidable (B.Terminal x r β value sent) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- **The residual** of the deferred member: `v'` minus the expected value. -/
def residual (x : In) (r : Fin B.rounds → F128) (β : B.Member → F128) (value : F128)
    (sent : B.SentOut) : Option F128 :=
  B.deferred.map fun _ => value - B.expected x r β sent

/-- **The transcript of a batch**: the coefficients `β`, the transcript of the rounds, and the
sent values. -/
def transcript (β : B.Member → F128) (rounds : OracleTranscript B.roundsSpec)
    (sent : B.SentOut) : OracleTranscript B.spec :=
  ⟨β, Generic.Transcript.append _ (fun _ => _) rounds ⟨sent, ⟨⟩⟩⟩

/-- **The verifier's checks** on a transcript: with `gᵢ`, `rᵢ` the decoded rounds from the
combined claim, the round checks `gᵢ(0) + gᵢ(1) = targetᵢ`, then the terminal check at
`r = (r₀, …, r_{n−1})` with the final value `v' = g_{n−1}(r_{n−1})`. `Batch.eval_stage` writes
them out. -/
def checks (x : In) (β : B.Member → F128) (rounds : OracleTranscript B.roundsSpec)
    (sent : B.SentOut) : List Choreo.VerifierCheck :=
  let claim := B.combinedClaim x β
  let tr := B.decode claim rounds
  let r := B.point tr
  B.roundChecks claim tr ++ [⟨"terminal", decide (B.Terminal x r β (B.finalValue claim tr) sent)⟩]

/-- **The verifier's output claims** on a transcript, at the batch point `r` with the final value
`v'` of the decoded rounds. -/
def output (x : In) (β : B.Member → F128) (rounds : OracleTranscript B.roundsSpec)
    (sent : B.SentOut) : Out :=
  let claim := B.combinedClaim x β
  let tr := B.decode claim rounds
  let r := B.point tr
  B.makeOutput x (B.points x r) β sent (B.residual x r β (B.finalValue claim tr) sent)

/-- The errors of the rounds: `deg_j / |F|` at the challenge of round `j`. -/
def roundsError : ChallengeNode oracleRoles B.roundsThenSentSpec → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles B.roundsSpec _
    (Hosted.scheduledRbrError B.degreeBound (degreeLeft B.degree) B.rounds) fun _ _ => 0

/-- **The error of each challenge**: `1 / |F|` at the coefficients, and `deg_j / |F|` at the
challenge of round `j`. A challenge of `B.spec` is the draw of the coefficients (`.inl`), the
first node of the spec, or a challenge `c` of the rounds after the coefficients (`.inr ⟨β, c⟩`),
which `roundsError` prices. -/
def rbrError : ChallengeNode oracleRoles B.spec → ℝ≥0∞
  | ⟨.inl _, _⟩ => (Fintype.card F128 : ℝ≥0∞)⁻¹
  | ⟨.inr ⟨_, c⟩, h⟩ => B.roundsError ⟨c, h⟩

/-- **The total error of a batch**: `1 / |F| + ∑_j deg_j / |F|`. -/
def errBound : ℝ≥0∞ :=
  (Fintype.card F128 : ℝ≥0∞)⁻¹ +
    ∑ j : Fin B.rounds, (((B.degree j : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)

end BatchSpec

namespace Batch

variable {O : OracleBundle} {In Out : Type} (B : Batch O In Out)

/-- **The combined polynomial** `g = ∑_m β_m f̂_m` over all rounds. -/
def combinedPoly (x : In) (β : B.Member → F128) (d : O.Data) :
    MvPolynomial (Fin B.rounds) F128 :=
  ∑ m, MvPolynomial.C (β m) * (B.window m).embed (B.summand x d m)

/-- **The batch.** The verifier draws the coefficients `β`; the Sum-check over the combined
polynomial `g = ∑_m β_m f̂_m` reduces the combined claim `∑_m β_m v_m` to the evaluation claim
`g(r) = v'`, named `e`, at the batch point `r`; the prover sends the values `sent`; the verifier
checks `v' = ∑_m β_m s_m(r) t_m` (unless a member defers) and outputs the output claims with the
residual of the deferred member. -/
def script : Choreo.OracleScript In O Out O B.spec Unit Unit :=
  protocol
    input x
    verifier sends challenge β : B.Member → F128
    run e, oracles o' ← fun _ =>
      sumcheckWithSchedule (B.combinedPoly x β) B.degree ⟨B.combinedClaim x β⟩
    prover sends sent : B.SentOut := B.honestSent x (B.points x e.point) o'
    verifier checks "terminal" : B.Terminal x e.point β e.value sent
    output B.makeOutput x (B.points x e.point) β sent (B.residual x e.point β e.value sent),
      oracles o'

/-- **The block is the draw of the coefficients, the Sum-check and the terminal**, by definition:
the sent values, the terminal check and the output claims follow the Sum-check. -/
theorem script_eq_bind (x : In) :
    B.script x = Choreo.challenge (B.Member → F128) fun β =>
      (sumcheckWithSchedule (B.combinedPoly x β) B.degree ⟨B.combinedClaim x β⟩).bind fun e =>
        Choreo.send B.SentOut (fun _ d => pure ⟨B.honestSent x (B.points x e.point) d, ()⟩)
          fun sent => checkThenOutput "terminal" (decide (B.Terminal x e.point β e.value sent))
            (B.makeOutput x (B.points x e.point) β sent (B.residual x e.point β e.value sent)) :=
  rfl

/-- **The batch as a stage**, from the input claims `B.Pre` to the output claims `B.Post`, run by
`B.script`. The verifier charges `1 / |F|` at the coefficients and `deg_j / |F|` at the challenge
of round `j` (`rbrError`), so a run charges at most `errBound = 1 / |F| + ∑_j deg_j / |F|`.
`Batch.stage_cert` certifies it when the members satisfy `Batch.MemberFacts`. -/
def stage : Stage O In Out where
  spec := B.spec
  script := B.script
  Pre := B.Pre
  Post := B.Post
  err := B.rbrError
  errBound := B.errBound

/-- **The verifier's checks**, in transcript order. On the coefficients `β`, the rounds and the
sent values, let `gᵢ`, `rᵢ` be the decoded rounds from the combined claim `∑_m β_m v_m`
(`decode`), let `r = (r₀, …, r_{n−1})` be the batch point (`point`) and `v' = g_{n−1}(r_{n−1})`
the final value (`finalValue`). The verifier makes the round checks `gᵢ(0) + gᵢ(1) = targetᵢ`
(`roundChecks`), then the terminal check `v' = ∑_m β_m s_m(r) t_m` over the members that do not
defer, which passes at once when a member defers. It outputs the output claims at the points of
`r`, with the residual `v' − ∑_m β_m s_m(r) t_m` over the members that do not defer when a member
defers, and keeps the committed data.

The round checks pass on every transcript, since every round has degree at least one and the
verifier recovers each coefficient of `X` from the round's target (`roundChecks_decodeRounds`);
the batch's test is the terminal check. -/
theorem eval_stage (x : In) (d : O.Data) (β : B.Member → F128)
    (rounds : OracleTranscript B.roundsSpec) (sent : B.SentOut) :
    (B.stage.script x).eval d (B.transcript β rounds sent) =
      let claim := B.combinedClaim x β
      let tr := B.decode claim rounds
      let r := B.point tr
      let v' := B.finalValue claim tr
      let expected := ∑ m, if B.deferred = some m then 0 else
        β m * (B.window m).idleScale r * B.term x (B.points x r) sent m
      (B.roundChecks claim tr ++ [⟨"terminal", decide (B.deferred ≠ none ∨ v' = expected)⟩],
        B.makeOutput x (B.points x r) β sent (B.deferred.map fun _ => v' - expected), d) := by
  erw [Choreo.eval.eq_6, Choreo.eval_bind, eval_sumcheckWithSchedule]
  rfl

end Batch

end BinaryJoltQed.Piop.Stages
