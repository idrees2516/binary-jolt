import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.Seq

/-!
# Example: two batches of Sum-checks, the second on the evaluation claims of the first

This file is an example of the form of a protocol over the stage layer, not a part of Binary
Jolt's verifier. It runs two batches (`Batch`) one after the other, and the second batch reads
the output claims of the first. Let `f_m`, for `m` in a finite family (for example two), be
multilinear polynomials in `n` variables, computed from the committed data.

1. `sumsToEvals`: one batch reduces the sum claims `∑_{y ∈ {0,1}ⁿ} f_m(y) = v_m` to evaluation
   claims `f_m(r) = a_m` at the point `r` of its challenges.
2. `assemble`: the evaluation claims at `r` become sum claims against the equality polynomial,
   `∑_{y ∈ {0,1}ⁿ} eq(r, y) f_m(y) = a_m`. Since `f_m` is multilinear, the two say the same
   (`cubeSum_eqPolynomial_mul`).
3. `eqSumsToEvals`: a second batch reduces those sums to evaluation claims `f_m(r') = b_m` at the
   point `r'` of its own challenges. Its terminal check computes `eq(r, r')` itself.

```
protocol
  input c
  run e ← fun _ => (sumsToEvals f).stage.script c
  run e', oracles o ← fun _ => (eqSumsToEvals f).stage.script (assemble e)
  output e', oracles o
```

A batch whose prover sends its input claims is the one-send stage `sendStage` on the line before
it. If the prover sent the sums `v_m` with honest values `∑_y f_m(y)`, the block would start

```
protocol
  input u
  run s ← fun _ => (sendStage (ι → F128) (fun _ d m => Hosted.cubeSum (f m d))
    (fun _ _ => True) fun s d => SumClaims.Holds f ⟨s.value⟩ d).script u
  run e ← fun _ => (sumsToEvals f).stage.script ⟨s.value⟩
  …
```

The send stage outputs its input claims beside the sent sums (`WithValue`), and the batch's input
claims read the sums as `s.value`. `sendStage_cert` certifies the first line: the honest sums make
the output claims true, and the input claims `True` follow from any output claims.

## Main definitions

* `SumClaims`, `EvalClaims`, `EqSumClaims`: the claims of the protocol and what they say about
  the committed data.
* `sumsToEvals`, `eqSumsToEvals`: the two batches.
* `assemble`: the input claims of the second batch from the output claims of the first.
* `evalThenEvalStage`: the protocol as a stage, the two batches in sequence (`Stage.seq`);
  `evalThenEval`: the protocol, one `protocol` block.
* `wholeAndLow`: a batch with a member idle in its last round and a record of points, beside the
  protocol; `wholeAndLow_cert` certifies it.

## Main statements

* `cubeSum_eqPolynomial_mul`: `∑_y eq(r, y) p(y) = p(r)` for a multilinear `p`.
* `assemble_holds`, `holds_of_assemble`: the evaluation claims hold exactly when the assembled
  sum claims do.
* `evalThenEval_eq_seq`: the block is the sequence of the two batches, by `rfl`.
* `eval_evalThenEval`: the verifier's checks are the first batch's and then the second's, and its
  output is the second batch's.
* `evalThenEval_cert`: the protocol is perfectly complete and round-by-round sound, with total
  error at most the sum of the two batches' errors.

## Implementation notes

The certificate of the protocol is assembled from the certificates of the two batches: each
batch gives its members' facts as a `Batch.MemberFacts`, the seam between them is
`assemble_holds` (forward, for completeness) and `holds_of_assemble` (backward, for soundness),
and `Stage.Cert.seq` composes the two.

## References

* `crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 684-810), which runs each
  batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Examples

open Interactive Interaction OracleComp PFunctor FreeM
open Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {ι : Type} {n : ℕ} {O : OracleBundle}
  (f : ι → O.Data → MvPolynomial (Fin n) F128)

/-! ## The claims -/

variable (ι) in
/-- **The sum claims** `∑_{y ∈ {0,1}ⁿ} f_m(y) = v_m`, one for each member `m`. -/
structure SumClaims where
  /-- The claimed sum `v_m` of each member. -/
  value : ι → F128

variable (ι n) in
/-- **The evaluation claims** `f_m(r) = a_m` at one point `r`. -/
structure EvalClaims where
  /-- The point `r`. -/
  point : Fin n → F128
  /-- The claimed value `a_m` of each member at `r`. -/
  value : ι → F128

variable (ι n) in
/-- **The sum claims against the equality polynomial** `∑_{y ∈ {0,1}ⁿ} eq(r, y) f_m(y) = a_m`. -/
structure EqSumClaims where
  /-- The point `r` of the equality polynomial. -/
  point : Fin n → F128
  /-- The claimed sum `a_m` of each member. -/
  value : ι → F128

/-- The sum claims hold: `∑_{y ∈ {0,1}ⁿ} f_m(y) = v_m` for every member. -/
def SumClaims.Holds (c : SumClaims ι) (d : O.Data) : Prop :=
  ∀ m, Hosted.cubeSum (f m d) = c.value m

/-- The evaluation claims hold: `f_m(r) = a_m` for every member. -/
def EvalClaims.Holds (c : EvalClaims ι n) (d : O.Data) : Prop :=
  ∀ m, MvPolynomial.eval c.point (f m d) = c.value m

/-- The sum claims against the equality polynomial hold: `∑_y eq(r, y) f_m(y) = a_m` for every
member. -/
def EqSumClaims.Holds (c : EqSumClaims ι n) (d : O.Data) : Prop :=
  ∀ m, Hosted.cubeSum (MvPolynomial.eqPolynomial c.point * f m d) = c.value m

/-- **The input claims of the second batch** from the output claims of the first: the
evaluation claims `f_m(r) = a_m`, read as the sums `∑_y eq(r, y) f_m(y) = a_m`. -/
def assemble (c : EvalClaims ι n) : EqSumClaims ι n :=
  ⟨c.point, c.value⟩

/-- **The sum against the equality polynomial is the evaluation**: `∑_{y ∈ {0,1}ⁿ} eq(r, y) p(y)
= p(r)` for a polynomial `p` of degree at most one in each variable. -/
theorem cubeSum_eqPolynomial_mul (r : Fin n → F128) (p : MvPolynomial (Fin n) F128)
    (hp : ∀ k, p.degreeOf k ≤ 1) :
    Hosted.cubeSum (MvPolynomial.eqPolynomial r * p) = MvPolynomial.eval r p := by
  have key := MvPolynomial.aeval_multilinear_eq_sum_eqTilde (A := F128)
    ((MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr hp) r
  rw [show MvPolynomial.aeval r p = MvPolynomial.eval r p from rfl] at key
  rw [key, Hosted.cubeSum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : (![0, 1] : Fin 2 → F128) ∘ y = fun k => ((y k : ℕ) : F128) := funext fun k => by
    rw [Function.comp_apply]
    generalize y k = b
    fin_cases b <;> simp
  rw [hy, MvPolynomial.eval_mul, MvPolynomial.eqTilde, MvPolynomial.eqPolynomial_symm]
  rfl

variable {f}

/-- **Forward across the seam**: true evaluation claims give true assembled sum claims. -/
theorem assemble_holds (deg : ∀ m d k, (f m d).degreeOf k ≤ 1) {c : EvalClaims ι n}
    {d : O.Data} (h : c.Holds f d) : (assemble c).Holds f d := fun m =>
  (cubeSum_eqPolynomial_mul _ _ (deg m d)).trans (h m)

/-- **Backward across the seam**: true assembled sum claims give true evaluation claims. -/
theorem holds_of_assemble (deg : ∀ m d k, (f m d).degreeOf k ≤ 1) {c : EvalClaims ι n}
    {d : O.Data} (h : (assemble c).Holds f d) : c.Holds f d := fun m =>
  (cubeSum_eqPolynomial_mul _ _ (deg m d)).symm.trans (h m)

variable (f)

/-! ## The two batches -/

variable [Fintype ι] [DecidableEq ι]

/-- **The first batch**: every member is a Sum-check over all `n` rounds of degree one, from the
sum claim `∑_y f_m(y) = v_m`. The prover sends the values `a_m = f_m(r)`, the term of each member
is its sent value, and the output claims are `f_m(r) = a_m`. -/
def sumsToEvals : Batch O (SumClaims ι) (EvalClaims ι n) where
  Member := ι
  rounds := n
  window _ := MemberWindow.full
  degree _ := 1
  degree_pos _ := le_rfl
  deferred := none
  Points := Fin n → F128
  SentOut := ι → F128
  points _ r := r
  claim c := c.value
  term _ _ sent m := sent m
  makeOutput _ r _ sent _ := ⟨r, sent⟩
  summand _ d m := f m d
  honestSent _ r d m := MvPolynomial.eval r (f m d)
  Pre := SumClaims.Holds f
  Post := EvalClaims.Holds f

/-- **The second batch**: every member is a Sum-check over all `n` rounds of degree two, from the
sum claim `∑_y eq(r, y) f_m(y) = a_m` at the point `r = c.point` of the first batch. The prover
sends the values `b_m = f_m(r')` at the second batch's point `r'`, the term of each member is
`eq(r, r') · b_m`, and the output claims are `f_m(r') = b_m`. -/
def eqSumsToEvals : Batch O (EqSumClaims ι n) (EvalClaims ι n) where
  Member := ι
  rounds := n
  window _ := MemberWindow.full
  degree _ := 2
  degree_pos _ := by omega
  deferred := none
  Points := Fin n → F128
  SentOut := ι → F128
  points _ r' := r'
  claim c := c.value
  term c r' sent m := MvPolynomial.eval r' (MvPolynomial.eqPolynomial c.point) * sent m
  makeOutput _ r' _ sent _ := ⟨r', sent⟩
  summand c d m := MvPolynomial.eqPolynomial c.point * f m d
  honestSent _ r' d m := MvPolynomial.eval r' (f m d)
  Pre := EqSumClaims.Holds f
  Post := EvalClaims.Holds f

variable {f}

/-- **The first batch's members satisfy `MemberFacts`** when every `f_m` is multilinear, which
is the degree bound of its rounds; the other facts hold by the definitions, since each term is
the sent value and each claim states `f_m(r) = a_m` for it. -/
theorem sumsToEvals_memberFacts (deg : ∀ m d k, (f m d).degreeOf k ≤ 1) :
    (sumsToEvals f).MemberFacts where
  degree_le _ d m k := deg m d k
  claim_of_pre _ _ pre m := (pre m).symm
  pre_of_claim _ _ h m := (h m).symm
  honest_term _ _ _ _ _ _ := rfl
  honest_post _ _ _ _ _ _ := rfl
  term_of_post _ _ _ _ _ _ post m _ := (post m).symm
  residual_of_post _ _ _ _ _ _ _ _ h := nomatch h

/-- **The second batch's members satisfy `MemberFacts`** when every `f_m` is multilinear: then
`eq(r, ·) · f_m` has degree at most two in each variable, the degree of the rounds, and the term
`eq(r, r') · b_m` is the value of `eq(r, ·) · f_m` at `r'` when `f_m(r') = b_m`. -/
theorem eqSumsToEvals_memberFacts (deg : ∀ m d k, (f m d).degreeOf k ≤ 1) :
    (eqSumsToEvals f).MemberFacts where
  degree_le c d m k := (MvPolynomial.degreeOf_mul_le _ _ _).trans
    (add_le_add (MvPolynomial.eqPolynomial_degreeOf _ _) (deg m d k))
  claim_of_pre _ _ pre m := (pre m).symm
  pre_of_claim _ _ h m := (h m).symm
  honest_term _ _ _ _ _ _ := (MvPolynomial.eval_mul ..).symm
  honest_post _ _ _ _ _ _ := rfl
  term_of_post c d r _ sent _ post m _ := by
    have value : MvPolynomial.eval r (f m d) = sent m := post m
    exact (congrArg (_ * ·) value.symm).trans (MvPolynomial.eval_mul ..).symm
  residual_of_post _ _ _ _ _ _ _ _ h := nomatch h

variable (f)

/-! ## The protocol -/

/-- **The protocol as a stage**: the first batch, then the second on the assembled output claims
of the first (`Stage.seq`), from the sum claims to the evaluation claims at the second batch's
point. Each challenge is charged by the batch that draws it. -/
def evalThenEvalStage : Stage O (SumClaims ι) (EvalClaims ι n) :=
  (sumsToEvals f).stage.seq (eqSumsToEvals f).stage assemble

/-- **The protocol**: the first batch reduces the sum claims to evaluation claims at `r`, and the
second batch reduces those, read as sums against `eq(r, ·)`, to evaluation claims at `r'`. -/
def evalThenEval : Choreo.OracleScript (SumClaims ι) O (EvalClaims ι n) O
    (evalThenEvalStage f).spec Unit Unit :=
  protocol
    input c
    run e ← fun _ => (sumsToEvals f).stage.script c
    run e', oracles o ← fun _ => (eqSumsToEvals f).stage.script (assemble e)
    output e', oracles o

/-- **The block is the sequence of the two batches**, by definition. -/
theorem evalThenEval_eq_seq : evalThenEval f = (evalThenEvalStage f).script :=
  rfl

/-- **The verifier's checks.** On the first batch's coefficients `β`, rounds and sent values,
then the second batch's `β'`, rounds and sent values, the verifier makes the first batch's round
and terminal checks and then the second batch's, on the assembled output claims of the first.
It outputs the second batch's output claims and keeps the committed data. -/
theorem eval_evalThenEval (c : SumClaims ι) (d : O.Data)
    (β : ι → F128) (rounds : OracleTranscript (sumsToEvals f).roundsSpec) (sent : ι → F128)
    (β' : ι → F128) (rounds' : OracleTranscript (eqSumsToEvals f).roundsSpec) (sent' : ι → F128) :
    (evalThenEval f c).eval d ((sumsToEvals f).stage.seqTranscript (eqSumsToEvals f).stage
        ((sumsToEvals f).transcript β rounds sent)
        ((eqSumsToEvals f).transcript β' rounds' sent')) =
      ((sumsToEvals f).checks c β rounds sent ++ (eqSumsToEvals f).checks
          (assemble ((sumsToEvals f).output c β rounds sent)) β' rounds' sent',
        (eqSumsToEvals f).output (assemble ((sumsToEvals f).output c β rounds sent)) β' rounds'
          sent', d) := by
  refine (Stage.eval_seq (sumsToEvals f).stage (eqSumsToEvals f).stage assemble c d _ _).trans ?_
  dsimp only
  rw [Batch.eval_stage (sumsToEvals f) c d β rounds sent]
  dsimp only
  rw [Batch.eval_stage (eqSumsToEvals f) _ d β' rounds' sent']
  rfl

variable {f}

/-- **The protocol is certified**, for multilinear polynomials: from true sum claims every honest
run accepts with true evaluation claims, and from false sum claims a run ends with true
evaluation claims only through a bad challenge of one of the two batches. The seam holds in both
directions because every `f_m` is multilinear (`assemble_holds`, `holds_of_assemble`). -/
theorem evalThenEval_cert (deg : ∀ m d k, (f m d).degreeOf k ≤ 1) :
    (evalThenEvalStage f).Cert :=
  Stage.Cert.seq ((sumsToEvals f).stage_cert (sumsToEvals_memberFacts deg))
    ((eqSumsToEvals f).stage_cert (eqSumsToEvals_memberFacts deg))
    fun _ _ => ⟨assemble_holds deg, holds_of_assemble deg⟩

/-! ## A batch with a short member -/

/-- The two members of `wholeAndLow`. -/
inductive WholeOrLow
  /-- The member on all `n + 1` rounds. -/
  | whole
  /-- The member on the first `n` rounds, idle in the last. -/
  | low
  deriving DecidableEq

/-- The two members of `wholeAndLow` form a finite type, as `BatchSpec.Member` asks. -/
instance : Fintype WholeOrLow :=
  ⟨{.whole, .low}, fun m => by cases m <;> simp⟩

variable (n) in
/-- The window of the first `n` of `n + 1` rounds. -/
abbrev lowWindow : MemberWindow (n + 1) :=
  MemberWindow.range 0 n (Nat.le_succ_of_le (Nat.zero_add n).le)

/-- The short member is idle only in the last round, so its idle factor is `1 − r_n`. -/
theorem lowWindow_idleScale (r : Fin (n + 1) → F128) :
    (lowWindow n).idleScale r = 1 - r (Fin.last n) := by
  have idle : (lowWindow n).idle = {Fin.last n} := by
    ext j
    simp only [MemberWindow.mem_idle, Finset.mem_singleton, MemberWindow.range, ne_eq,
      Fin.ext_iff, Fin.val_last, zero_add]
    exact ⟨fun h => by_contra fun hj => h ⟨j, by omega⟩ rfl, fun hj k => by omega⟩
  rw [MemberWindow.idleScale, idle, Finset.prod_singleton]

variable (n) in
/-- **The points of `wholeAndLow`**: the batch point and the short member's point. -/
structure WholeAndLowPoints where
  /-- The batch point `r = (r₀, …, r_n)`. -/
  whole : Fin (n + 1) → F128
  /-- The short member's point `(r₀, …, r_{n−1})`. -/
  low : Fin n → F128

/-- **The values of `wholeAndLow`**, one for each member: the claimed sums `v = ∑_y g(y)` and
`w = ∑_y h(y)` of the input claims, or the evaluations `a = g(r)` and `b = h(r₀, …, r_{n−1})`
that the prover sends. -/
structure WholeAndLowValues where
  /-- The value of the member `g` on all rounds: `v` or `a`. -/
  whole : F128
  /-- The value of the short member `h`: `w` or `b`. -/
  low : F128

variable (n) in
/-- **The output claims of `wholeAndLow`**: `g(r) = a` and `h(r₀, …, r_{n−1}) = b`. -/
structure WholeAndLowEvals where
  /-- The members' points. -/
  points : WholeAndLowPoints n
  /-- The claimed value `a` of `g` at the batch point `r`. -/
  whole : F128
  /-- The claimed value `b` of `h` at the short member's point `(r₀, …, r_{n−1})`. -/
  low : F128

variable (g : O.Data → MvPolynomial (Fin (n + 1)) F128) (h : O.Data → MvPolynomial (Fin n) F128)

/-- **A batch with a short member**, over `n + 1` rounds of degree one, from the sums
`∑_y g(y) = v` and `∑_y h(y) = w`: `g` is bound on all rounds and `h` on the first `n`, idle in
round `n` (`lowWindow_idleScale`). The prover sends `a = g(r)` and `b = h(r₀, …, r_{n−1})`, the
terminal check is `v' = β_whole a + β_low (1 − r_n) b`, and the output claims are `g(r) = a` and
`h(r₀, …, r_{n−1}) = b`, at the two points of `WholeAndLowPoints`. -/
def wholeAndLow : Batch O WholeAndLowValues (WholeAndLowEvals n) where
  Member := WholeOrLow
  rounds := n + 1
  window | .whole => MemberWindow.full | .low => lowWindow n
  degree _ := 1
  degree_pos _ := le_rfl
  deferred := none
  Points := WholeAndLowPoints n
  SentOut := WholeAndLowValues
  points _ r := ⟨r, (lowWindow n).point r⟩
  claim c | .whole => c.whole | .low => c.low
  term _ _ sent | .whole => sent.whole | .low => sent.low
  makeOutput _ p _ sent _ := ⟨p, sent.whole, sent.low⟩
  summand _ d | .whole => g d | .low => h d
  honestSent _ p d := ⟨MvPolynomial.eval p.whole (g d), MvPolynomial.eval p.low (h d)⟩
  Pre c d := Hosted.cubeSum (g d) = c.whole ∧ Hosted.cubeSum (h d) = c.low
  Post y d := MvPolynomial.eval y.points.whole (g d) = y.whole ∧
    MvPolynomial.eval y.points.low (h d) = y.low

variable {g h}

/-- **The members of the batch with a short member satisfy `MemberFacts`** when `g` and `h` are
multilinear, the degree bound of the rounds; the other facts hold by the definitions, since each
term is the sent value. -/
theorem wholeAndLow_memberFacts (degG : ∀ d k, (g d).degreeOf k ≤ 1)
    (degH : ∀ d k, (h d).degreeOf k ≤ 1) : (wholeAndLow g h).MemberFacts where
  degree_le _ d m k := by cases m; exacts [degG d k, degH d k]
  claim_of_pre _ _ pre m := by cases m; exacts [pre.1.symm, pre.2.symm]
  pre_of_claim _ _ hc := ⟨(hc .whole).symm, (hc .low).symm⟩
  honest_term _ _ _ m _ _ := by cases m <;> rfl
  honest_post _ _ _ _ _ := ⟨rfl, rfl⟩
  term_of_post _ _ _ _ _ _ post m _ := by cases m; exacts [post.1.symm, post.2.symm]
  residual_of_post _ _ _ _ _ _ _ _ h := nomatch h

/-- **The batch with a short member is certified**, for multilinear `g` and `h`. -/
theorem wholeAndLow_cert (degG : ∀ d k, (g d).degreeOf k ≤ 1)
    (degH : ∀ d k, (h d).degreeOf k ≤ 1) : (wholeAndLow g h).stage.Cert :=
  (wholeAndLow g h).stage_cert (wholeAndLow_memberFacts degG degH)

end BinaryJoltQed.Piop.Stages.Examples
