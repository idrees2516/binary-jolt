import BinaryJoltQed.Piop.Stages.Stage
import BinaryJoltQed.Piop.Hosted.Proofs.Loop
import BinaryJoltQed.Piop.Hosted.Proofs.Statements
import ArkLib.ProofSystem.Sumcheck.BindingOrder

/-!
# The Sum-check as a stage

Let `f` be a polynomial in `n` variables of degree at most `b` in each, computed from the
committed data. The Sum-check protocol reduces the sum claim `∑_{x ∈ {0,1}ⁿ} f(x) = v` to the
evaluation claim `f(r) = v'`. Rounds are numbered from `0`. In round `i` the prover sends the
round polynomial `gᵢ` of degree at most `b`, the verifier checks `gᵢ(0) + gᵢ(1) = targetᵢ` and
draws `rᵢ`; the target of round `0` is `v` and the target of round `i + 1` is `gᵢ(rᵢ)`. The
output claim is at the point `r = (r₀, …, r_{n−1})` with the value `v' = g_{n−1}(r_{n−1})`.

## Main definitions

* `SumClaim`, `EvalClaim`: the claims `∑_{x ∈ {0,1}ⁿ} f(x) = v` and `f(r) = v`.
* `decodeRounds`: the round polynomials and challenges of a Sum-check transcript.
* `roundChecks`: the round checks `gᵢ(0) + gᵢ(1) = targetᵢ` of the decoded rounds.
* `degreeLeft`: a degree for each round, indexed as the round loop takes it, by the number of
  variables left after the round.
* `sumcheckSummand`, `sumcheckSchedule`, `sumcheckLoop`: the summand, the degree of each round
  and the Sum-check loop of `Hosted` over `f`.
* `evalClaimLift`: the lift that reads the sum claim and names the loop's output as an evaluation
  claim.
* `sumcheck`: the Sum-check as a stage.
* `sumcheckChecks`, `sumcheckOutput`: the verifier's checks and its output claim.

## Main statements

* `eval_scheduledSumcheck`: the verifier of the Sum-check with compressed round messages is the
  verifier of the plain Sum-check on the decoded round polynomials.
* `eval_recordedLoop`: the checks, the final target and the recorded point of the Sum-check loop
  over any polynomial of the committed data.
* `roundChecks_decodeRounds`, `sumcheckChecks_holds`: for a degree bound of at least one, every
  round check passes on every transcript.
* `eval_sumcheck`: the verifier's checks are `sumcheckChecks`, one `"sum"` check per round, and
  its output is `sumcheckOutput`.
* `sumcheck_cert`: the stage is perfectly complete and round-by-round sound, with total error at
  most `n · b / |F|`.

## Implementation notes

The prover sends each round polynomial without its coefficient of `X` (`Hosted.scheduledCodec`),
as the Rust verifier reads it, and the verifier recovers that coefficient from the target of the
round. The `"sum"` check of each round therefore holds on every transcript when `b ≥ 1`
(`sumcheckChecks_holds`); the Sum-check's test is the output claim `f(r) = v'`, which a later
stage checks. `sumcheckChecks` still lists the round checks, in the form of ArkLib's
`eval_spartan_rounds`, so that the transcript order is visible.

The stage's script is the scheduled Sum-check loop of `Hosted`, whose summand records the
challenges, run through a `Choreo.liftContext` that reads the sum claim and names the loop's
output as an evaluation claim at the recorded point.

## References

* C. Lund, L. Fortnow, H. Karloff and N. Nisan, *Algebraic methods for interactive proof
  systems*, J. ACM 39(4), 1992.
* `crates/binary-jolt-verifier/src/sumcheck.rs::RoundEvidence::reduce` (lines 32-46), the
  Sum-check rounds.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp PFunctor FreeM
open Sumcheck (sumcheckMessages sumcheckChallenges sumcheckRoundTargets sumcheckTarget)
open Sumcheck.Impl.Representation (Message evaluate)
open Verifier.Transcript (F128)
open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation

/-! ## The scheduled loop at one input -/

section Scheduled

open Sumcheck Interaction.TwoParty.Lens

variable {O : OracleBundle}

/-- A full-degree schedule permits ArkLib's soundness bound at every round. -/
private theorem scheduled_sound {b : ℕ} (S : Summand F128 b) (n : ℕ) (ds : Fin n → ℕ)
    (full : ∀ i, ds i = b) :
    (Choreo.oracleVerifier
      (Hosted.scheduledSumcheck S (Hosted.degreeLeftOf ds) n Unit)).rbrSoundnessUsing
      (S.language ![0, 1] n) (S.language ![0, 1] 0)
      ⟨Choreo.uniformDraw (Hosted.scheduledSumcheckProtocolSpec b (Hosted.degreeLeftOf ds) n)⟩
      (Hosted.scheduledRbrError b (Hosted.degreeLeftOf ds) n) := by
  let codec k := Hosted.scheduledCodec b (Hosted.degreeLeftOf ds k)
  refine Choreo.rbrSoundness_repeatDown (T := fun k => F128 × S.Stmt k) (B := S.Oracle)
    (W := fun _ => Unit) (p := fun k => (codec k).roundProtocolSpec) n
    (fun k => S.roundWith ![0, 1] (codec k) k)
    (S.sumcheckWith ![0, 1] (Hosted.scheduledCodec b 0) 0)
    (S.language ![0, 1]) (fun k _ =>
      (((Hosted.degreeLeftOf ds k : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞))
    ?_ (S.sumcheck_zero_rbrSoundness ![0, 1])
  intro k
  have eq : Hosted.degreeLeftOf ds k = b := by
    rw [Hosted.degreeLeftOf, dite_eq_left k.isLt, full]
  simpa only [eq] using S.roundWith_rbrSoundness ![0, 1] (codec k) k

/-- On any transcript, the scheduled loop fixes its statement at the draws in order. -/
private theorem scheduled_fixes {b : ℕ} (S : Summand F128 b) (degree : ℕ → ℕ) (n : ℕ)
    (input : F128 × S.Stmt n) (d : (S.Oracle n).Data)
    (tr : OracleTranscript (Hosted.scheduledSumcheckProtocolSpec b degree n)) :
    let out := (Hosted.scheduledSumcheck S degree n Unit input).eval d tr
    ∃ r : Fin n → F128, out.2.1.2 = S.fixStmts r input.2 ∧ out.2.2 = (S.fixOracles r).f d := by
  induction n with
  | zero => exact ⟨Fin.elim0, rfl, rfl⟩
  | succ n ih =>
    let spec := (Hosted.scheduledCodec b (degree n)).roundProtocolSpec
    let rest := fun _ : Path spec => Hosted.scheduledSumcheckProtocolSpec b degree n
    obtain ⟨⟨msg, r, ⟨⟩⟩, tail, rfl⟩ : ∃ first tail,
        tr = Generic.Transcript.append spec rest first tail :=
      ⟨_, _, (Generic.Transcript.append_split spec rest tr).symm⟩
    dsimp only [Hosted.scheduledSumcheck]
    erw [Choreo.repeatDown_succ, Choreo.eval_bind]
    let mid := (S.roundWith ![0, 1] (Hosted.scheduledCodec b (degree n)) n Unit input).eval
      d ⟨msg, r, ⟨⟩⟩
    obtain ⟨xs, stmt, data⟩ := ih mid.2.1 mid.2.2 tail
    refine ⟨Fin.cons r xs, ?_⟩
    rw [Summand.fixStmts, Summand.fixOracles, Fin.cons_zero, Fin.tail_cons]
    exact ⟨stmt, data⟩

/-- The symbolic loop preserves the oracles and records all draws in its list. -/
private theorem symbolic_fixes (b n : ℕ) (x : (O.Data → Sumcheck.Input F128 b n) × List F128)
    (r : Fin n → F128) (d : O.Data) :
    let S := (Hosted.symbolicSummand O b).recordChallenges
    (S.fixStmts r x).2 = x.2 ++ List.ofFn r ∧ (S.fixOracles r).f d = d := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.append_nil]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    let S := (Hosted.symbolicSummand O b).recordChallenges
    obtain ⟨stmt, data⟩ := ih (S.fixStmt (r 0) x) (Fin.tail r)
    refine ⟨stmt.trans ?_, data⟩
    simp only [S, Summand.recordChallenges, List.ofFn_succ, List.append_assoc,
      List.singleton_append]
    rfl

/-- A bounded Mathlib polynomial has the same evaluation as the input to the symbolic loop. -/
private theorem bounded_eval {n b : ℕ} (f : MvPolynomial (Fin n) F128)
    (deg : ∀ i, f.degreeOf i ≤ b) (r : Fin n → F128) :
    (Hosted.boundedInput b f).val.eval r = MvPolynomial.eval r f := by
  rw [Hosted.boundedInput, dite_eq_left deg, CPoly.eval_equiv, ← CPoly.coe_polyRingEquiv]
  exact congrArg (MvPolynomial.eval r) (RingEquiv.apply_symm_apply _ _)

/-- **The scheduled Sum-check loop at one input.** Let `f` have degree at most `b` in each
variable and let every round have the full degree `b`. From a claimed sum `t` with
`gate d ∧ t = ∑_{x ∈ {0,1}ⁿ} f(x)` false, an accepting run ends with `gate` true and the final
value equal to `f` at the recorded point only through a bad challenge, at ArkLib's Sum-check error
for each round. -/
theorem SoundAt.scheduled (b n : ℕ) (ds : Fin n → ℕ) (full : ∀ i, ds i = b)
    (f : O.Data → MvPolynomial (Fin n) F128) (deg : ∀ d i, (f d).degreeOf i ≤ b)
    (t : F128) (d : O.Data) (gate : O.Data → Prop) :
    SoundAt (Hosted.scheduledSumcheck (Hosted.symbolicSummand O b).recordChallenges
      (Hosted.degreeLeftOf ds) n Unit (t, (fun data => Hosted.boundedInput b (f data), [])))
      d (gate d ∧ t = Hosted.cubeSum (f d))
      (fun out data => gate data ∧ out.1 =
        MvPolynomial.eval (Hosted.pointOfChallenges n out.2.2) (f data))
      (Hosted.scheduledRbrError b (Hosted.degreeLeftOf ds) n) := by
  let S := (Hosted.symbolicSummand O b).recordChallenges
  let x := (fun data => Hosted.boundedInput b (f data), ([] : List F128))
  by_cases ok : gate d
  case neg =>
    refine SoundAt.impossible fun tr h => ok ?_
    obtain ⟨r, _, data⟩ := scheduled_fixes S (Hosted.degreeLeftOf ds) n (t, x) d tr
    exact (data.trans (symbolic_fixes b n x r d).2) ▸ (show gate _ from h.1)
  apply SoundAt.of_sound (scheduled_sound S n ds full)
  · intro h
    refine ⟨ok, ((S.mem_language ![0, 1] t x d).mp h).symm.trans ?_⟩
    exact Finset.sum_congr rfl fun _ _ => bounded_eval _ (deg d) _
  · intro tr h
    obtain ⟨r, stmt, data⟩ := scheduled_fixes S (Hosted.degreeLeftOf ds) n (t, x) d tr
    obtain ⟨record, same⟩ := symbolic_fixes b n x r d
    have point : Hosted.pointOfChallenges n (S.fixStmts r x).2 = r := by
      rw [record]
      funext i
      simp [x, Hosted.pointOfChallenges, List.getD]
    replace h := h.2
    erw [stmt, point, data, same] at h
    apply (S.mem_language_zero ![0, 1] _ _ _).mpr
    erw [stmt, data, S.eval_poly_fixStmts_fixOracles]
    exact (bounded_eval _ (deg d) r).trans h.symm

end Scheduled

/-! ## The claims -/

/-- **A sum claim** `∑_{x ∈ {0,1}ⁿ} f(x) = value` about a polynomial `f` of the committed
data. -/
structure SumClaim where
  /-- The claimed sum `v`. -/
  value : F128

/-- **An evaluation claim** `f(point) = value` about a polynomial `f` in `n` variables of the
committed data. -/
structure EvalClaim (n : ℕ) where
  /-- The point `r`. -/
  point : Fin n → F128
  /-- The claimed value `f(r)`. -/
  value : F128

variable {n : ℕ} {O : OracleBundle} (f : O.Data → MvPolynomial (Fin n) F128) (b : ℕ)

/-- The sum claim holds of the committed data `d`: `∑_{x ∈ {0,1}ⁿ} f(x) = v`. -/
def SumClaim.Holds (c : SumClaim) (d : O.Data) : Prop :=
  Hosted.cubeSum (f d) = c.value

/-- The evaluation claim holds of the committed data `d`: `f(r) = v`. -/
def EvalClaim.Holds (c : EvalClaim n) (d : O.Data) : Prop :=
  MvPolynomial.eval c.point (f d) = c.value

/-! ## The rounds -/

/-- **The decoded rounds of a Sum-check transcript**, from the target `σ` of the first round. The
prover sends each round polynomial `gᵢ` without its coefficient of `X`, and the verifier recovers
it from `gᵢ(0) + gᵢ(1) = targetᵢ`. This is the transcript of the plain Sum-check with the
recovered polynomials `gᵢ` and the same challenges `rᵢ`; the target of round `i + 1` is
`gᵢ(rᵢ)`. -/
def decodeRounds (bound : ℕ) (degreeLeft : ℕ → ℕ) :
    (k : ℕ) → F128 → OracleTranscript (Hosted.scheduledSumcheckProtocolSpec bound degreeLeft k) →
      OracleTranscript (Sumcheck.sumcheckProtocolSpec F128 bound k)
  | 0, _, _ => ⟨⟩
  | k + 1, σ, ⟨msg, r, tr⟩ =>
    let g := (Hosted.scheduledCodec bound (degreeLeft k)).decode (Sumcheck.Rule.grid ![0, 1]) σ msg
    ⟨g, r, decodeRounds bound degreeLeft k (evaluate F128 bound g r) tr⟩

/-- **The verifier of the Sum-check with compressed messages** is the verifier of the plain
Sum-check on the decoded rounds: on every transcript, also a rejected one, it makes the same
checks and outputs the same claim and oracle data. -/
theorem eval_scheduledSumcheck {bound : ℕ} (S : Sumcheck.Summand F128 bound)
    (degreeLeft : ℕ → ℕ) (k : ℕ) (W : Type) (c : F128 × S.Stmt k) (o : (S.Oracle k).Data)
    (tr : OracleTranscript (Hosted.scheduledSumcheckProtocolSpec bound degreeLeft k)) :
    (Hosted.scheduledSumcheck S degreeLeft k W c).eval o tr =
      (S.sumcheck ![0, 1] k W c).eval o (decodeRounds bound degreeLeft k c.1 tr) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨msg, r, tr⟩ := tr
    obtain ⟨σ, x⟩ := c
    let C := Hosted.scheduledCodec bound (degreeLeft k)
    let g := C.decode (Sumcheck.Rule.grid ![0, 1]) σ msg
    have h₁ := Choreo.eval_bind (S.roundWith ![0, 1] C k W (σ, x))
      (Hosted.scheduledSumcheck S degreeLeft k W) o
      (⟨msg, r, ⟨⟩⟩ : OracleTranscript C.roundProtocolSpec) tr
    have h₂ := Choreo.eval_bind (S.round ![0, 1] k W (σ, x)) (S.sumcheck ![0, 1] k W) o
      (⟨g, r, ⟨⟩⟩ : OracleTranscript (Sumcheck.roundProtocolSpec F128 bound))
      (decodeRounds bound degreeLeft k (evaluate F128 bound g r) tr)
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [Sumcheck.Summand.eval_roundWith, Sumcheck.Summand.eval_round]
    exact congrArg (fun e => ([_] ++ e.1, e.2.1, e.2.2))
      (ih (evaluate F128 bound g r, S.fixStmt r x) ((S.fixOracle r).f o) tr)

/-- The challenges recorded in draw order, read back as a point. -/
private theorem pointOfChallenges_ofFn (r : Fin n → F128) :
    Hosted.pointOfChallenges n (List.ofFn r) = r := by
  funext i
  simp [Hosted.pointOfChallenges, List.getD, i.isLt]

/-! ## The stage -/

/-- The summand of the Sum-check: the polynomial `f` of the committed data, of degree at most `b`
in each variable, which also records the challenges drawn so far, so that the output claim can
name its point `r`. -/
abbrev sumcheckSummand (O : OracleBundle) (b : ℕ) :=
  (Hosted.symbolicSummand O b).recordChallenges

/-- **The degree schedule as the round loop takes it.** The loop counts the variables left after
a round, not the rounds: `degreeLeft degree k` is the degree of round `n − 1 − k`, the round after
which `k` variables are left, and `0` when `k ≥ n`. So the first round has degree
`degreeLeft degree (n − 1) = degree 0`, and the last has `degreeLeft degree 0 = degree (n − 1)`. -/
abbrev degreeLeft {n : ℕ} (degree : Fin n → ℕ) : ℕ → ℕ :=
  Hosted.degreeLeftOf degree

variable (n) in
/-- The degree schedule of the Sum-check: `b` in every one of the `n` rounds. -/
abbrev sumcheckSchedule : ℕ → ℕ :=
  degreeLeft fun _ : Fin n => b

/-- Every run of the Sum-check over the summand keeps the committed data. -/
private theorem scheduledSumcheck_keeps (degree : ℕ → ℕ) :
    ∀ (k : ℕ) (input : F128 × (sumcheckSummand O b).Stmt k) (d : O.Data)
      (tr : OracleTranscript (Hosted.scheduledSumcheckProtocolSpec b degree k)),
      ((Hosted.scheduledSumcheck (sumcheckSummand O b) degree k Unit input).eval d tr).2.2 = d
  | 0, _, _, _ => rfl
  | k + 1, input, d, tr => by
    let spec := (Hosted.scheduledCodec b (degree k)).roundProtocolSpec
    let rest := fun _ : Path spec => Hosted.scheduledSumcheckProtocolSpec b degree k
    obtain ⟨⟨msg, r, ⟨⟩⟩, tail, rfl⟩ : ∃ first tail,
        tr = Generic.Transcript.append spec rest first tail :=
      ⟨_, _, (Generic.Transcript.append_split spec rest tr).symm⟩
    dsimp only [Hosted.scheduledSumcheck]
    erw [Choreo.repeatDown_succ, Choreo.eval_bind]
    let mid := ((sumcheckSummand O b).roundWith ![0, 1] (Hosted.scheduledCodec b (degree k)) k Unit
      input).eval d ⟨msg, r, ⟨⟩⟩
    exact scheduledSumcheck_keeps degree k mid.2.1 mid.2.2 tail

/-- The Sum-check loop over `f` from the claimed sum `σ`, with no challenge recorded yet. -/
abbrev sumcheckLoop (σ : F128) :=
  Hosted.scheduledSumcheck (sumcheckSummand O b) (sumcheckSchedule n b) n Unit
    (σ, (fun d => Hosted.boundedInput b (f d), []))

variable (O) in
/-- The loop reads the claimed sum, and its output is the evaluation claim at the point of its
recorded challenges with the final target as the value. -/
def evalClaimLift : Choreo.ContextLift SumClaim F128 (EvalClaim n)
    (F128 × (sumcheckSummand O b).Stmt 0) O O Unit Unit Unit Unit where
  proj := SumClaim.value
  lift _ y := ⟨Hosted.pointOfChallenges n y.2.2, y.1⟩
  get _ _ := ()
  put _ _ _ := ()

/-- **The Sum-check** over `f`, from the sum claim `∑_{x ∈ {0,1}ⁿ} f(x) = v` to the evaluation
claim `f(r) = v'`. In each of the `n` rounds the prover sends a round polynomial `g` of degree at
most `b`, the verifier checks that `g(0) + g(1)` is the running claim and draws the next
coordinate of `r`. The prover sends `g` without its coefficient of `X`, which the verifier
recovers from the running claim, so for `b ≥ 1` this check holds on every transcript
(`sumcheckChecks_holds`) and the Sum-check's test is the output claim. A round charges the error
`b / |F|`.
`crates/binary-jolt-verifier/src/sumcheck.rs::RoundEvidence::reduce` (lines 32-46) -/
def sumcheck : Stage O SumClaim (EvalClaim n) where
  spec := Hosted.scheduledSumcheckProtocolSpec b (sumcheckSchedule n b) n
  script := Choreo.liftContext (sumcheckLoop f b) (evalClaimLift O b)
  Pre := SumClaim.Holds f
  Post := EvalClaim.Holds f
  err := Hosted.scheduledRbrError b (sumcheckSchedule n b) n
  errBound := n * (((b : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)

/-- **The round checks of a Sum-check** on the decoded rounds `rounds` from the claimed sum `σ`:
in round `i`, `gᵢ(0) + gᵢ(1)` is the target of round `i`, which is `σ` for the first round and
`gᵢ₋₁(rᵢ₋₁)` after it. -/
def roundChecks (bound k : ℕ) (σ : F128)
    (rounds : OracleTranscript (Sumcheck.sumcheckProtocolSpec F128 bound k)) :
    List Choreo.VerifierCheck :=
  List.ofFn fun i =>
    ⟨"sum", decide (evaluate F128 bound (sumcheckMessages F128 bound k rounds i) 0 +
      evaluate F128 bound (sumcheckMessages F128 bound k rounds i) 1 =
        sumcheckRoundTargets F128 bound k σ rounds i)⟩

/-- The decoded round polynomials meet their targets: `gᵢ(0) + gᵢ(1) = targetᵢ`. -/
private theorem decodeRounds_sum {bound : ℕ} (pos : 1 ≤ bound) (degreeLeft : ℕ → ℕ) :
    (k : ℕ) → (σ : F128) →
    (tr : OracleTranscript (Hosted.scheduledSumcheckProtocolSpec bound degreeLeft k)) →
    (i : Fin k) →
      evaluate F128 bound
          (sumcheckMessages F128 bound k (decodeRounds bound degreeLeft k σ tr) i) 0 +
        evaluate F128 bound
          (sumcheckMessages F128 bound k (decodeRounds bound degreeLeft k σ tr) i) 1 =
        sumcheckRoundTargets F128 bound k σ (decodeRounds bound degreeLeft k σ tr) i
  | 0, _, _, i => i.elim0
  | k + 1, σ, ⟨msg, r, tr⟩, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · have one : (1 : Fin (bound + 1)).val = 1 := Nat.mod_eq_of_lt (show 1 < bound + 1 by omega)
      have determines := (Sumcheck.Codec.omitCoeff_determines_iff (1 : Fin (bound + 1))
        (Sumcheck.Rule.grid (![0, 1] : Fin 2 → F128))).mpr
        (Sumcheck.Rule.coeffWeight_boolean_of_ne_zero
          (Fin.val_ne_zero_iff.mp (by rw [one]; exact one_ne_zero))) σ
        (fun index : Fin bound => if h : (index : ℕ) < degreeLeft k then msg ⟨index, h⟩ else 0)
      rw [Sumcheck.Rule.apply_grid, Fin.sum_univ_two] at determines
      exact determines
    · exact decodeRounds_sum pos degreeLeft k _ tr i

/-- **Every round check passes when the degree bound is positive.** From every claimed sum `σ`
and on every transcript `tr`, each decoded round polynomial `gᵢ` satisfies
`gᵢ(0) + gᵢ(1) = targetᵢ`, because the verifier recovers the coefficient of `X` of `gᵢ` from this
equation, in which that coefficient has weight one. With `bound = 0` the omitted coefficient is
the constant one, of weight `1 + 1 = 0`, and the check fails whenever `σ ≠ 0`. -/
theorem roundChecks_decodeRounds {bound : ℕ} (pos : 1 ≤ bound) (degreeLeft : ℕ → ℕ) (k : ℕ)
    (σ : F128) (tr : OracleTranscript (Hosted.scheduledSumcheckProtocolSpec bound degreeLeft k)) :
    ∀ chk ∈ roundChecks bound k σ (decodeRounds bound degreeLeft k σ tr), chk.holds = true := by
  intro chk mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
  exact decide_eq_true (decodeRounds_sum pos degreeLeft k σ tr i)

/-- **The Sum-check loop over a polynomial of the committed data**, on the transcript `tr` from
the claimed sum `σ`, makes the round checks of the decoded rounds, ends with the final target
`g_{k−1}(r_{k−1})`, records the challenges `r` and keeps the committed data. -/
theorem eval_recordedLoop (degree : ℕ → ℕ) (k : ℕ) (σ : F128)
    (p : O.Data → Sumcheck.Input F128 b k) (d : O.Data)
    (tr : OracleTranscript (Hosted.scheduledSumcheckProtocolSpec b degree k)) :
    let run := (Hosted.scheduledSumcheck (sumcheckSummand O b) degree k Unit (σ, (p, []))).eval d tr
    let rounds := decodeRounds b degree k σ tr
    run.1 = roundChecks b k σ rounds ∧ run.2.1.1 = sumcheckTarget F128 b k σ rounds ∧
      Hosted.pointOfChallenges k run.2.1.2.2 = sumcheckChallenges F128 b k rounds ∧
      run.2.2 = d := by
  have keeps := scheduledSumcheck_keeps b degree k (σ, (p, [])) d tr
  have loop := eval_scheduledSumcheck (sumcheckSummand O b) degree k Unit (σ, (p, [])) d tr
  dsimp only
  rw [loop] at keeps ⊢
  have point := (Hosted.symbolicSummand O b).eval_sumcheck_recordChallenges_point ![0, 1] k Unit
    σ p [] d (decodeRounds b degree k σ tr)
  rw [List.nil_append] at point
  refine ⟨(sumcheckSummand O b).eval_sumcheck_checks_boolean k Unit _ d _,
    (sumcheckSummand O b).eval_sumcheck_target ![0, 1] k Unit (σ, (p, [])) d _, ?_, keeps⟩
  exact (congrArg (Hosted.pointOfChallenges k) point).trans (pointOfChallenges_ofFn _)

variable (n) in
/-- **The checks of the Sum-check** on the transcript `tr` from the sum claim `c`: with `gᵢ` and
`rᵢ` the round polynomials and the challenges of `tr`, decoded from the claimed sum `v`
(`decodeRounds`), the round checks `gᵢ(0) + gᵢ(1) = targetᵢ` (`roundChecks`). For `b ≥ 1` each
round check holds on every transcript (`sumcheckChecks_holds`), since the verifier recovers the
coefficient of `X` from the target; the Sum-check's test is the output claim `f(r) = v'`. -/
def sumcheckChecks (c : SumClaim)
    (tr : OracleTranscript (Hosted.scheduledSumcheckProtocolSpec b (sumcheckSchedule n b) n)) :
    List Choreo.VerifierCheck :=
  roundChecks b n c.value (decodeRounds b (sumcheckSchedule n b) n c.value tr)

variable (n) in
/-- **The output claim of the Sum-check** on the transcript `tr` from the sum claim `c`: the
evaluation claim at `r = (r₀, …, r_{n−1})` with the value `v' = g_{n−1}(r_{n−1})`. -/
def sumcheckOutput (c : SumClaim)
    (tr : OracleTranscript (Hosted.scheduledSumcheckProtocolSpec b (sumcheckSchedule n b) n)) :
    EvalClaim n :=
  let rounds := decodeRounds b (sumcheckSchedule n b) n c.value tr
  ⟨sumcheckChallenges F128 b n rounds, sumcheckTarget F128 b n c.value rounds⟩

/-- **The verifier's checks.** On the transcript `tr` from the sum claim `c`, the verifier makes
the round checks `sumcheckChecks`, outputs the evaluation claim `sumcheckOutput` and keeps the
committed data. For `b ≥ 1` each round check holds on every transcript (`sumcheckChecks_holds`),
since the verifier recovers the coefficient of `X` from the target; the Sum-check's test is the
output claim `f(r) = v'`. -/
theorem eval_sumcheck (c : SumClaim) (d : O.Data)
    (tr : OracleTranscript (Hosted.scheduledSumcheckProtocolSpec b (sumcheckSchedule n b) n)) :
    ((sumcheck f b).script c).eval d tr =
      (sumcheckChecks n b c tr, sumcheckOutput n b c tr, d) := by
  obtain ⟨checks, value, point, keeps⟩ :=
    eval_recordedLoop b (sumcheckSchedule n b) n c.value (fun d => Hosted.boundedInput b (f d)) d tr
  have lifted : ((sumcheck f b).script c).eval d tr =
      let run := (Hosted.scheduledSumcheck (sumcheckSummand O b) (sumcheckSchedule n b) n Unit
        (c.value, (fun d => Hosted.boundedInput b (f d), []))).eval d tr
      (run.1, ⟨Hosted.pointOfChallenges n run.2.1.2.2, run.2.1.1⟩, run.2.2) :=
    Choreo.eval_liftContext (sumcheckLoop f b) (evalClaimLift O b) c d tr
  rw [lifted]
  exact Prod.ext checks (Prod.ext (congrArg₂ EvalClaim.mk point value) keeps)

variable (n) in
/-- **Every check of the Sum-check passes** for a degree bound `b ≥ 1`, on every transcript `tr`
from every sum claim `c` (`roundChecks_decodeRounds`). The verifier's test is the output claim
`f(r) = v'`, which a later stage checks. -/
theorem sumcheckChecks_holds (pos : 1 ≤ b) (c : SumClaim)
    (tr : OracleTranscript (Hosted.scheduledSumcheckProtocolSpec b (sumcheckSchedule n b) n)) :
    ∀ chk ∈ sumcheckChecks n b c tr, chk.holds = true :=
  roundChecks_decodeRounds pos _ n c.value tr

/-- Every round of the schedule has degree at most `b`. -/
private theorem sumcheckSchedule_le (k : ℕ) : sumcheckSchedule n b k ≤ b := by
  unfold sumcheckSchedule degreeLeft Hosted.degreeLeftOf
  split_ifs
  exacts [le_rfl, Nat.zero_le _]

/-- **The Sum-check is certified**, for a polynomial of degree at most `b ≥ 1` in each variable:
it is perfectly complete (`Hosted.scheduledPerfectlyComplete`), round-by-round sound
(`SoundAt.scheduled`, soundness at each input), and its errors along a run sum to at
most `n · b / |F|`. -/
theorem sumcheck_cert (pos : 1 ≤ b) (deg : ∀ d i, (f d).degreeOf i ≤ b) :
    (sumcheck f b).Cert where
  keeps x d tr := by
    have lifted := Choreo.eval_liftContext (sumcheckLoop f b) (evalClaimLift O b (n := n)) x d tr
    exact (congrArg (fun r => r.2.2) lifted).trans (scheduledSumcheck_keeps b _ n _ d tr)
  complete d := Choreo.PerfectlyComplete.liftContext
    (Hosted.scheduledPerfectlyComplete (O := O) (fun _ : Fin n => b) f (· = d) (fun _ => pos)
      (fun _ => le_rfl) deg Hosted.scheduled_codec_recovers)
    (fun x e _ h => by
      obtain ⟨same, sum⟩ := h
      subst same
      exact ⟨rfl, sum.symm⟩)
    fun _ _ _ o _ _ out => by
      obtain ⟨same, value⟩ := out
      refine ⟨same, ?_⟩
      rw [← same]
      exact value.symm
  sound := SoundAt.sound fun x d => by
    have inner := SoundAt.scheduled b n (fun _ => b) (fun _ => rfl) f deg x.value d fun _ => True
    exact soundAt_liftContext (inner.weaken (fun h => h.2.symm) fun _ _ h => h)
      fun _ _ h => And.intro trivial h.symm
  bound path := by
    refine (Choreo.sum_challengeNodesOn_repeatDownNodes_le n OracleProtocolSpec.done _ _
      (fun k => (((sumcheckSchedule n b k : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)) 0
      (fun k => (Hosted.scheduledCodec b
        (sumcheckSchedule n b k)).sum_challengeNodesOn_roundProtocolSpec_le _)
      (fun tail => by rcases tail with ⟨⟩; simp) path).trans ?_
    rw [add_zero]
    refine (Finset.sum_le_card_nsmul _ _ (((b : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)
      fun k _ => ?_).trans_eq (by simp [nsmul_eq_mul, sumcheck])
    exact ENNReal.coe_le_coe.mpr (by gcongr; exact_mod_cast sumcheckSchedule_le b k)

end BinaryJoltQed.Piop.Stages
