import BinaryJoltQed.Piop.Stages.Batch

/-!
# A batch of Sum-checks is certified

This file proves that a batch (`Batch`) is a certified stage, from facts that the instance proves
about its members (`Batch.MemberFacts`).

Completeness: from true input claims the combined claim `∑_m β_m v_m` is the sum of the combined
polynomial `g = ∑_m β_m f̂_m` over the cube at every `β`, the honest Sum-check ends with
`v' = g(r)`, and the honest sent values pass the terminal check and give true output claims.

Soundness has two bad events, one per kind of challenge, and the terminal check adds none.

* The coefficients: from false input claims, the combined claim is true only if `β` is a zero of
  the nonzero linear form `∑_m β_m (v_m − ∑_y f_m(y))`, which has probability `1 / |F|`.
* The rounds: from a false combined claim, the Sum-check ends with a true evaluation claim only
  through a bad challenge of round `j`, of probability at most `deg_j / |F|`.
* None at the terminal check: if `v' ≠ g(r)`, the terminal check and true output claims cannot
  both hold (`Batch.value_of_post`).

## Main definitions

* `Batch.MemberFacts`: what an instance proves about its members.

## Main statements

* `completeAt_sumcheckWithSchedule`, `soundAt_sumcheckWithSchedule`: the Sum-check with a degree
  schedule is complete and sound.
* `sum_scheduledRbrError_le`: the errors of a Sum-check with a degree schedule sum to at most
  `∑_j deg_j / |F|` along every path.
* `Batch.value_of_post`: the terminal check and true output claims give `v' = g(r)`.
* `Batch.MemberFacts.ofHonest`: the member facts of a batch with no deferred member whose output
  claims say that the sent values are the honest ones, from the degrees and the honest terms.
* `Batch.completeAt_script`, `Batch.prob_combinedClaim_le`: the honest run accepts with true
  output claims, and from false input claims the combined claim holds with probability at most
  `1 / |F|`.
* `Batch.stage_cert`: a batch whose members satisfy `Batch.MemberFacts` is certified.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp PFunctor FreeM
open Verifier.Transcript (F128)
open scoped ENNReal NNReal

/-! ## The Sum-check with a degree schedule -/

/-- **The Sum-check with a degree schedule is complete**: from a true sum claim, for a polynomial
of degree at most `degree j ≥ 1` in each variable `X_j`, every honest run accepts with a true
evaluation claim and keeps the data. -/
theorem completeAt_sumcheckWithSchedule {O : OracleBundle} {n : ℕ}
    {g : O.Data → MvPolynomial (Fin n) F128} {degree : Fin n → ℕ}
    (pos : ∀ j, 1 ≤ degree j) (deg : ∀ d j, (g d).degreeOf j ≤ degree j)
    {c : SumClaim} {d : O.Data} (sum : c.Holds g d) :
    CompleteAt (sumcheckWithSchedule g degree c) d fun e o => o = d ∧ e.value =
      MvPolynomial.eval e.point (g o) := by
  have full := Hosted.scheduledPerfectlyComplete (O := O) (bound := Finset.univ.sup degree)
    degree g (· = d) pos (fun j => Finset.le_sup (Finset.mem_univ j)) deg
    Hosted.scheduled_codec_recovers
  have lifted := Choreo.PerfectlyComplete.liftContext (L := evalClaimLift O _)
    (relIn' := holdsAt (SumClaim.Holds g) d)
    (relOut' := {z | z.1.2 = d ∧ z.1.1.value = MvPolynomial.eval z.1.1.point (g z.1.2)}) full
    (fun _ _ _ h => by obtain ⟨rfl, sum⟩ := h; exact ⟨rfl, sum.symm⟩) fun _ _ _ _ _ _ out => out
  exact fun obs hobs => lifted (c, d) () ⟨rfl, sum⟩ obs hobs

/-- **The Sum-check with a degree schedule is sound**: from a false sum claim, for a polynomial of
degree at most `degree j ≥ 1` in each variable `X_j`, an accepting run ends with a true evaluation
claim only through a round `j` whose challenge is bad, which has probability at most
`degree j / |F|`. The fact `A` about the committed data is carried to the output claim unchanged,
since the Sum-check keeps the data; a block passes the claims in scope there, or `True`. The claim
`state` before the Sum-check holds whenever `A` holds and the sum claim is true (`start`). So when
`state` is false, `A` fails or the sum claim is false, and the rounds start from there. -/
theorem soundAt_sumcheckWithSchedule {O : OracleBundle} {n : ℕ}
    {g : O.Data → MvPolynomial (Fin n) F128} {degree : Fin n → ℕ}
    (pos : ∀ j, 1 ≤ degree j) (deg : ∀ d j, (g d).degreeOf j ≤ degree j)
    {c : SumClaim} {d : O.Data} (A : O.Data → Prop) {state : Prop}
    (start : A d ∧ c.value = Hosted.cubeSum (g d) → state) :
    SoundAt (sumcheckWithSchedule g degree c) d state
      (fun e o => A o ∧ e.value = MvPolynomial.eval e.point (g o))
      (Hosted.scheduledRbrError (Finset.univ.sup degree) (degreeLeft degree) n) :=
  soundAt_liftContext (SoundAt.of_sound (Hosted.scheduledSound (O := O)
      (bound := Finset.univ.sup degree) degree g A pos
      (fun j => Finset.le_sup (Finset.mem_univ j)) deg Hosted.decodedDegree)
    (a := c.value) start fun _ hp => hp) fun _ _ h => h

/-! ## The errors of a scheduled Sum-check -/

/-- **The errors of the Sum-check with a degree schedule** sum to at most `∑_j deg_j / |F|` along
every path: round `j` charges `deg_j / |F|`. -/
theorem sum_scheduledRbrError_le {n : ℕ} (degree : Fin n → ℕ)
    (path : Path (Hosted.scheduledSumcheckProtocolSpec (Finset.univ.sup degree)
      (degreeLeft degree) n)) :
    ∑ c ∈ challengeNodesOn oracleRoles (Hosted.scheduledSumcheckProtocolSpec
        (Finset.univ.sup degree) (degreeLeft degree) n) path,
      Hosted.scheduledRbrError (Finset.univ.sup degree) (degreeLeft degree) n c ≤
      ∑ j, (((degree j : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞) := by
  refine (Choreo.sum_challengeNodesOn_repeatDownNodes_le n OracleProtocolSpec.done _ _
    (fun k => (((Hosted.degreeLeftOf degree k : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)) 0
    (fun k => (Hosted.scheduledCodec (Finset.univ.sup degree)
      (Hosted.degreeLeftOf degree k)).sum_challengeNodesOn_roundProtocolSpec_le _)
    (fun tail => by rcases tail with ⟨⟩; simp) path).trans ?_
  rw [add_zero]
  refine le_of_eq (Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_)
  simp only [Hosted.degreeLeftOf, k.isLt, dite_true, Fin.revPerm_apply, Fin.rev]
  congr 5
  omega

/-! ## The batch -/

namespace Batch

variable {O : OracleBundle} {In Out : Type} (B : Batch O In Out)

/-- **The value of member `m` at the batch point**: `f_m(r|_window)`. -/
def memberValue (x : In) (d : O.Data) (r : Fin B.rounds → F128) (m : B.Member) : F128 :=
  MvPolynomial.eval ((B.window m).point r) (B.summand x d m)

/-- **What an instance proves about its members.** Each member's polynomial has degree at most
the round degree in each variable. The input claims hold exactly when each member's claim is the
sum of its polynomial over the Boolean cube. The honest prover's values give each member that
does not defer its value at the batch point as its term, and true output claims, with the
deferred member's weighted value as the residual. Conversely, true output claims give each
member that does not defer its value as its term, and the deferred member's weighted value as
the residual. -/
structure MemberFacts : Prop where
  /-- Each variable of a member has at most the degree of the round in which it is bound. -/
  degree_le : ∀ x d m (k : Fin (B.window m).len),
    (B.summand x d m).degreeOf k ≤ B.degree ((B.window m).coords k)
  /-- True input claims are the sums of the members' polynomials. -/
  claim_of_pre : ∀ x d, B.Pre x d → ∀ m, B.claim x m = Hosted.cubeSum (B.summand x d m)
  /-- The input claims are true when they are the sums of the members' polynomials. -/
  pre_of_claim : ∀ x d, (∀ m, B.claim x m = Hosted.cubeSum (B.summand x d m)) → B.Pre x d
  /-- The honest values give each member that does not defer its value as its term. -/
  honest_term : ∀ x d r m, B.Pre x d → B.deferred ≠ some m →
    B.term x (B.points x r) (B.honestSent x (B.points x r) d) m = B.memberValue x d r m
  /-- The honest values give true output claims, with the deferred member's weighted value
  `β_m s_m(r) f_m(r|_window)` as the residual. -/
  honest_post : ∀ x d r β, B.Pre x d →
    B.Post (B.makeOutput x (B.points x r) β (B.honestSent x (B.points x r) d)
      (B.deferred.map fun m => β m * (B.window m).idleScale r * B.memberValue x d r m)) d
  /-- True output claims give each member that does not defer its value as its term. -/
  term_of_post : ∀ x d r β sent residual,
    B.Post (B.makeOutput x (B.points x r) β sent residual) d →
      ∀ m, B.deferred ≠ some m → B.term x (B.points x r) sent m = B.memberValue x d r m
  /-- True output claims give the deferred member's weighted value as the residual. -/
  residual_of_post : ∀ x d r β sent residual,
    B.Post (B.makeOutput x (B.points x r) β sent residual) d →
      ∀ m, B.deferred = some m →
        residual = some (β m * (B.window m).idleScale r * B.memberValue x d r m)

/-- **The member facts of a batch whose sent values are the honest ones.** Suppose that no member
defers, that the input claims hold exactly when each member's claim is the sum of its polynomial
over the cube, and that the output claims hold exactly when the sent values are the honest
prover's. Then the members satisfy `MemberFacts` once each member's polynomial has degree at most
the round degree in each variable and the honest values give each member its value at the batch
point as its term. -/
theorem MemberFacts.ofHonest (no_defer : B.deferred = none)
    (pre : ∀ x d, B.Pre x d ↔ ∀ m, B.claim x m = Hosted.cubeSum (B.summand x d m))
    (post : ∀ x d r β sent residual, sent = B.honestSent x (B.points x r) d ↔
      B.Post (B.makeOutput x (B.points x r) β sent residual) d)
    (degree_le : ∀ x d m (k : Fin (B.window m).len),
      (B.summand x d m).degreeOf k ≤ B.degree ((B.window m).coords k))
    (honest_term : ∀ x d r m,
      B.term x (B.points x r) (B.honestSent x (B.points x r) d) m = B.memberValue x d r m) :
    B.MemberFacts where
  degree_le := degree_le
  claim_of_pre x d := (pre x d).mp
  pre_of_claim x d := (pre x d).mpr
  honest_term x d r m _ _ := honest_term x d r m
  honest_post x d r β _ := (post x d r β _ _).mp rfl
  term_of_post x d r β sent residual h m _ := by
    rw [(post x d r β sent residual).mpr h]
    exact honest_term x d r m
  residual_of_post _ _ _ _ _ _ _ _ h := nomatch no_defer.symm.trans h

/-- The combined polynomial at `r` is `∑_m β_m s_m(r) f_m(r|_window)`. -/
theorem eval_combinedPoly (x : In) (β : B.Member → F128) (d : O.Data) (r : Fin B.rounds → F128) :
    MvPolynomial.eval r (B.combinedPoly x β d) =
      ∑ m, β m * (B.window m).idleScale r * B.memberValue x d r m := by
  simp only [combinedPoly, map_sum, map_mul, MvPolynomial.eval_C, MemberWindow.eval_embed,
    memberValue, mul_assoc]

/-- The sum of the combined polynomial over the Boolean cube is `∑_m β_m ∑_y f_m(y)`. -/
theorem cubeSum_combinedPoly (x : In) (β : B.Member → F128) (d : O.Data) :
    Hosted.cubeSum (B.combinedPoly x β d) = ∑ m, β m * Hosted.cubeSum (B.summand x d m) := by
  unfold Hosted.cubeSum combinedPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have same := (B.window m).cubeSum_embed (B.summand x d m)
  unfold Hosted.cubeSum at same
  rw [← Finset.mul_sum, same]

/-- The combined polynomial has degree at most `deg j` in round `j`. -/
theorem degreeOf_combinedPoly_le (h : B.MemberFacts) (x : In) (β : B.Member → F128) (d : O.Data)
    (j : Fin B.rounds) : (B.combinedPoly x β d).degreeOf j ≤ B.degree j := by
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m _ => ?_)
  exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
    ((B.window m).degreeOf_embed_le B.degree B.degree_pos _ (h.degree_le x d m) j)

/-- The expected value, with each term of a member that does not defer replaced by its value. -/
private theorem expected_eq {x : In} {d : O.Data} {r : Fin B.rounds → F128} {β : B.Member → F128}
    {sent : B.SentOut}
    (terms : ∀ m, B.deferred ≠ some m → B.term x (B.points x r) sent m = B.memberValue x d r m) :
    B.expected x r β sent = ∑ m, if B.deferred = some m then 0 else
      β m * (B.window m).idleScale r * B.memberValue x d r m :=
  Finset.sum_congr rfl fun m _ => by
    by_cases hm : B.deferred = some m
    · simp only [hm, ite_true]
    · simp only [hm, ite_false, terms m hm]

/-- A sum over the members is the sum over the members that do not defer plus the deferred
member's summand. -/
private theorem sum_eq_add_deferred (f : B.Member → F128) {m₀ : B.Member}
    (hm : B.deferred = some m₀) :
    ∑ m, f m = (∑ m, if B.deferred = some m then 0 else f m) + f m₀ := by
  have split (m : B.Member) :
      f m = (if B.deferred = some m then 0 else f m) + if m₀ = m then f m else 0 := by
    rw [hm]
    by_cases same : m₀ = m <;> simp [same]
  rw [Finset.sum_congr rfl fun m _ => split m, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

/-- **The final value from the terminal check and the output claims.** If the terminal check
passes and the output claims are true, then the final value is the combined polynomial at the
batch point. -/
theorem value_of_post (h : B.MemberFacts) {x : In} {d : O.Data} {r : Fin B.rounds → F128}
    {β : B.Member → F128} {value : F128} {sent : B.SentOut}
    (terminal : B.Terminal x r β value sent)
    (post : B.Post (B.makeOutput x (B.points x r) β sent (B.residual x r β value sent)) d) :
    value = MvPolynomial.eval r (B.combinedPoly x β d) := by
  have terms := h.term_of_post x d r β sent _ post
  rw [B.eval_combinedPoly]
  rcases hdef : B.deferred with _ | m₀
  · rcases terminal with none | same
    · exact absurd hdef none
    · rw [same, B.expected_eq terms]
      simp [hdef]
  · have residual := h.residual_of_post x d r β sent _ post m₀ hdef
    rw [BatchSpec.residual, hdef, Option.map_some, Option.some.injEq] at residual
    rw [B.sum_eq_add_deferred _ hdef, ← B.expected_eq terms, ← residual, add_sub_cancel]

/-- **The honest run passes the terminal check** and leaves the deferred member's weighted value
as the residual. -/
private theorem honest_terminal (h : B.MemberFacts) {x : In} {d : O.Data} (pre : B.Pre x d)
    {r : Fin B.rounds → F128} {β : B.Member → F128} {value : F128}
    (hv : value = MvPolynomial.eval r (B.combinedPoly x β d)) :
    B.Terminal x r β value (B.honestSent x (B.points x r) d) ∧
      B.residual x r β value (B.honestSent x (B.points x r) d) =
        B.deferred.map fun m => β m * (B.window m).idleScale r * B.memberValue x d r m := by
  have terms := fun m => h.honest_term x d r m pre
  rw [B.eval_combinedPoly] at hv
  cases hdef : B.deferred with
  | none =>
    refine ⟨Or.inr ?_, by simp only [BatchSpec.residual, hdef, Option.map_none]⟩
    rw [hv, B.expected_eq terms]
    simp [hdef]
  | some m₀ =>
    refine ⟨Or.inl (by simp [hdef]), ?_⟩
    simp only [BatchSpec.residual, hdef, Option.map_some, Option.some.injEq]
    rw [hv, B.sum_eq_add_deferred _ hdef, ← B.expected_eq terms, add_sub_cancel_left]

/-- **The honest run of a batch is complete**: from true input claims at the table `d`, every
honest run accepts, keeps `d`, and leaves true output claims. It also leaves true any fact `Q` of
the output claims that holds of every output the verifier forms, `B.makeOutput` at any batch
point, coefficients, sent values and residual. -/
theorem completeAt_script (h : B.MemberFacts) {x : In} {d : O.Data} (pre : B.Pre x d)
    {Q : Out → Prop}
    (extra : ∀ r β sent residual, Q (B.makeOutput x (B.points x r) β sent residual)) :
    CompleteAt (B.script x) d fun y e => e = d ∧ B.Post y d ∧ Q y := by
  refine CompleteAt.challenge fun β => ?_
  have sum : B.combinedClaim x β = Hosted.cubeSum (B.combinedPoly x β d) := by
    rw [B.cubeSum_combinedPoly]
    exact Finset.sum_congr rfl fun m _ => congrArg (β m * ·) (h.claim_of_pre x d pre m)
  refine CompleteAt.bind (completeAt_sumcheckWithSchedule B.degree_pos
    (B.degreeOf_combinedPoly_le h x β) sum.symm) fun e o mid => ?_
  obtain ⟨rfl, value⟩ := mid
  obtain ⟨terminal, residual⟩ := B.honest_terminal h pre value
  refine CompleteAt.send
    (completeAt_finish_check (decide_eq_true terminal) ⟨rfl, ?_, extra _ _ _ _⟩)
  erw [residual]
  exact h.honest_post x o _ β pre

/-- **The coefficients rarely make the combined claim true** from false input claims: the
combined claim `∑_m β_m v_m = ∑_y g(y)` holds with probability at most `1 / |F|` over uniform
coefficients `β`, since it says that `β` is a zero of the nonzero linear form
`∑_m β_m (v_m − ∑_y f_m(y))`. -/
theorem prob_combinedClaim_le (h : B.MemberFacts) {x : In} {d : O.Data} (npre : ¬ B.Pre x d) :
    Pr{let β ← $ᵗ (B.Member → F128)}[
      B.combinedClaim x β = Hosted.cubeSum (B.combinedPoly x β d)] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  have hv : (fun m => B.claim x m) - (fun m => Hosted.cubeSum (B.summand x d m)) ≠ 0 :=
    fun h0 => npre (h.pre_of_claim x d fun m => sub_eq_zero.mp (congrFun h0 m))
  have hProb := CoreDefinitions.prob_dotProduct_independentGenerator_eq_zero _ hv
  simp only [CoreDefinitions.independentGenerator, dotProduct_sub, sub_eq_zero,
    one_div] at hProb
  simp only [B.cubeSum_combinedPoly, BatchSpec.combinedClaim]
  exact hProb.le

/-- **A batch is certified** when its members satisfy `Batch.MemberFacts`. It is perfectly complete.
From false input claims, the coefficients make the combined claim true with probability at most
`1 / |F|`, since a nonzero linear form in independent uniform coefficients vanishes with that
probability; from a false combined claim, a round of degree `deg_j` makes it true with
probability at most `deg_j / |F|`; and from a false final claim, the terminal check and true
output claims cannot both hold. The errors along a run sum to `B.errBound`. -/
theorem stage_cert (h : B.MemberFacts) : B.stage.Cert := by
  refine Stage.Cert.of_inputs (fun x d tr => ?_) (fun x d pre => ?_) (fun x d => ?_) fun path => ?_
  · obtain ⟨β, rounds, sent, rfl⟩ : ∃ β rounds sent, tr = B.transcript β rounds sent :=
      ⟨tr.1, _, _, (congrArg (Sigma.mk tr.1) (Generic.Transcript.append_split _ _ tr.2).symm)⟩
    exact congrArg (fun e => e.2.2) (B.eval_stage x d β rounds sent)
  · exact fun obs hobs => (B.completeAt_script h pre (Q := fun _ => True)
      (fun _ _ _ _ => trivial) obs hobs).imp_right fun p => ⟨p.1, p.2.1⟩
  · refine SoundAt.draw (fun β => B.combinedClaim x β = Hosted.cubeSum (B.combinedPoly x β d))
      (fun npre => B.prob_combinedClaim_le h npre) fun β => ?_
    refine SoundAt.bind_of_accepts (soundAt_sumcheckWithSchedule B.degree_pos
      (B.degreeOf_combinedPoly_le h x β) (fun _ => True) fun hin => hin.2)
      fun tr _ => SoundAt.message fun sent => soundAt_done fun checks post =>
        ⟨trivial, B.value_of_post h (of_decide_eq_true (checks _ List.mem_cons_self)) post⟩
  · change ∑ c ∈ challengeNodesOn oracleRoles
      (OracleProtocolSpec.challenge (B.Member → F128) B.roundsThenSentSpec) path, B.rbrError c ≤ _
    obtain ⟨β, path⟩ := path
    rw [sum_challengeNodesOn_receiver (h := rfl)]
    refine add_le_add le_rfl ((sum_challengeNodesOn_combineDraw _ _ _ _ path).le.trans ?_)
    rw [Finset.sum_const_zero, add_zero]
    exact sum_scheduledRbrError_le B.degree _

end Batch

end BinaryJoltQed.Piop.Stages
