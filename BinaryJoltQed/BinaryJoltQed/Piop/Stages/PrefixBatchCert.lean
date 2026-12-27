import BinaryJoltQed.Piop.Stages.PrefixBatch
import BinaryJoltQed.Piop.Stages.BatchSide

/-!
# The prefix-mode batch is certified

This file proves that a prefix batch (`PrefixBatch`) is a certified stage, from facts that the
instance proves about its polynomials (`PrefixBatch.MemberFacts`), and adds a side family.

Completeness: from true input claims, the combined claim `β v_N + α v_G` is the sum of the head
polynomial `P = β ∑_z N(·, z) + α G`, the honest head ends with `v_head = P(r_h)`, the honest exit
claim `c_native = β ∑_z N(r_h, z)` is the sum of the tail polynomial, the honest tail ends with
`v' = β N(r_h, r_t)`, and the honest values pass `v' = β t_N` with the residual
`v_head − c_native = α G(r_h)`.

Soundness has three bad events, and the exit message and the terminal check add none.

* The coefficients: from false input claims, the combined claim is true only if `(β, α)` is a zero
  of the nonzero linear form `β (v_N − ∑ N) + α (v_G − ∑ G)`, of probability `1 / |F|`.
* The head rounds: from a false combined claim, the head ends with `v_head = P(r_h)` only through
  a bad challenge of head round `j`, of probability at most `max(degNat j, degGath j) / |F|`.
* The tail rounds: if `v_head = P(r_h)` is false, then the residual claim
  `v_head − c_native = α G(r_h)` is false or `c_native` is not the sum of the tail polynomial; in
  the second case the tail ends with a true claim only through a bad challenge of tail round `k`,
  of probability at most `degNat (e + k) / |F|`.
* None at the exit and the terminal check: true output claims give the residual claim and, with
  the terminal check, `v' = β N(r_h, r_t)`.

**A side family.** As for a batch (`BatchSide.lean`), a prefix batch may carry polynomials `h_i`
in all its rounds that the input claims say are zero and the output claims say vanish at the
batch point. In the head, the polynomials `h_i(·, y)` for every tail point `y` are reduced to the
head point; in the tail, the polynomials `h_i(r_h, ·)` are reduced to the tail point. The side
family adds no message, no challenge and no check, and no error.

## Main definitions

* `PrefixBatch.MemberFacts`: what an instance proves about its polynomials.
* `PrefixBatch.Side`, `PrefixBatch.stageWithSide`: a side family and the stage that carries it.

## Main statements

* `PrefixBatch.eq_zero_of_atTail`: a polynomial of degree below `|F|` in each variable whose
  restriction to every tail point is zero is zero.
* `PrefixBatch.completeAt_script`, `PrefixBatch.prob_combinedClaim_le`,
  `PrefixBatch.soundAt_script`: completeness, the error of the coefficients, and soundness with a
  family of zero polynomials beside the input claims.
* `PrefixBatch.stage_cert`: a prefix batch whose polynomials satisfy `PrefixBatch.MemberFacts` is
  certified.
* `PrefixBatch.stageWithSide_cert`: so is the prefix batch with a side family, at the same errors,
  when the native degrees are below `|F|`.

## Implementation notes

The side family's polynomials in the head are the restrictions `h_i(·, y)` to every tail point
`y ∈ F^t`, not to the Boolean cube: from `h_i(r_h, y) = 0` at every `y` the tail starts from
`h_i(r_h, ·) = 0`, and conversely a polynomial whose restrictions all vanish is zero when its
degree in each variable is below `|F|` (Mathlib's
`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`). This is why `stageWithSide_cert` asks the
native degrees to be below `|F|`; every round of Rust's prefix batches has degree at most a small
constant (`crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::GATHER_DEGREES`, line 37).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp PFunctor FreeM
open Verifier.Transcript (F128)
open scoped ENNReal NNReal

namespace PrefixBatch

open PrefixBatchSpec

/-- **The errors of the Sum-check with a degree schedule** sum to at most `∑_j deg_j / |F|` along
every path: the lemma `Stages.sum_scheduledRbrError_le` that the batch also uses. -/
alias sum_scheduledRbrError_le := Stages.sum_scheduledRbrError_le

/-- **A polynomial whose restrictions to every tail point vanish is zero**, when its degree in
each variable is below `|F|`: it vanishes at every point of `F^{e+t}`. -/
theorem eq_zero_of_atTail {e t : ℕ} (p : MvPolynomial (Fin (e + t)) F128)
    (small : ∀ i, p.degreeOf i < Fintype.card F128) (zero : ∀ y, atTail y p = 0) : p = 0 := by
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset p (fun _ => Finset.univ)
    (fun i => by rw [Finset.card_univ]; exact small i) fun z _ => ?_
  rw [← Fin.append_castAdd_natAdd (f := z), ← eval_atTail, zero, map_zero]

variable {O : OracleBundle} {In Out : Type} (B : PrefixBatch O In Out)

/-! ## The polynomials of the head and the tail -/

/-- The head polynomial has the sum `β ∑ N + α ∑ G`. -/
theorem cubeSum_headPoly (x : In) (c : Fin 2 → F128) (d : O.Data) :
    Hosted.cubeSum (B.headPoly x c d) =
      c 0 * Hosted.cubeSum (B.natSummand x d) + c 1 * Hosted.cubeSum (B.gathSummand x d) := by
  rw [← cubeSum_tailSum (B.natSummand x d)]
  simp only [headPoly, Hosted.cubeSum, map_add, map_mul, MvPolynomial.eval_C,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- The head polynomial at the head point is `β ∑_z N(r_h, z) + α G(r_h)`. -/
theorem eval_headPoly (x : In) (c : Fin 2 → F128) (d : O.Data) (r : Fin B.exit → F128) :
    MvPolynomial.eval r (B.headPoly x c d) =
      c 0 * Hosted.cubeSum (atHead r (B.natSummand x d)) +
        c 1 * MvPolynomial.eval r (B.gathSummand x d) := by
  simp only [headPoly, map_add, map_mul, MvPolynomial.eval_C, eval_tailSum]

/-- The tail polynomial has the sum `β ∑_z N(r_h, z)`. -/
theorem cubeSum_tailPoly (x : In) (β : F128) (r : Fin B.exit → F128) (d : O.Data) :
    Hosted.cubeSum (B.tailPoly x β r d) = β * Hosted.cubeSum (atHead r (B.natSummand x d)) := by
  simp only [tailPoly, Hosted.cubeSum, map_mul, MvPolynomial.eval_C, Finset.mul_sum]

/-- The tail polynomial at the tail point is `β N(r_h, r_t)`. -/
theorem eval_tailPoly (x : In) (β : F128) (rh : Fin B.exit → F128) (rt : Fin B.tail → F128)
    (d : O.Data) :
    MvPolynomial.eval rt (B.tailPoly x β rh d) =
      β * MvPolynomial.eval (Fin.append rh rt) (B.natSummand x d) := by
  simp only [tailPoly, map_mul, MvPolynomial.eval_C, eval_atHead]

/-! ## The member facts -/

/-- **What an instance proves about its polynomials.** The native and the gathers' polynomials
have at most the declared degree in each variable. The input claims hold exactly when `v_N` and
`v_G` are their sums. The honest exit claim is `β ∑_z N(r_h, z)`, the honest values give
`N(r)` as the native term, and they give true output claims with the residual `α G(r_h)`.
Conversely, true output claims give `N(r)` as the native term and `α G(r_h)` as the residual. -/
structure MemberFacts : Prop where
  /-- The native polynomial has degree at most `degNat j` in the variable of round `j`. -/
  natDeg_le : ∀ x d j, (B.natSummand x d).degreeOf j ≤ B.degNat j
  /-- The gathers' polynomial has degree at most `degGath j` in the variable of head round `j`. -/
  gathDeg_le : ∀ x d j, (B.gathSummand x d).degreeOf j ≤ B.degGath j
  /-- True input claims are the sums of the two polynomials. -/
  claims_of_pre : ∀ x d, B.Pre x d →
    B.natClaim x = Hosted.cubeSum (B.natSummand x d) ∧
      B.gathClaim x = Hosted.cubeSum (B.gathSummand x d)
  /-- The input claims are true when they are the sums of the two polynomials. -/
  pre_of_claims : ∀ x d, B.natClaim x = Hosted.cubeSum (B.natSummand x d) →
    B.gathClaim x = Hosted.cubeSum (B.gathSummand x d) → B.Pre x d
  /-- The honest exit claim is the native running claim `β ∑_z N(r_h, z)`. -/
  honest_exit : ∀ x d r β α, B.Pre x d →
    B.nativeClaim (B.honestExit x r β α d) = β * Hosted.cubeSum (atHead r (B.natSummand x d))
  /-- The honest values give `N(r)` as the native term. -/
  honest_term : ∀ x d r, B.Pre x d →
    B.natTerm x r (B.honestOut x r d) = MvPolynomial.eval r (B.natSummand x d)
  /-- The honest values give true output claims, with the residual `α G(r_h)`. -/
  honest_post : ∀ x d rh rt β α, B.Pre x d →
    B.Post (B.makeOutput x (Fin.append rh rt) β α (B.honestExit x rh β α d)
      (B.honestOut x (Fin.append rh rt) d) (α * MvPolynomial.eval rh (B.gathSummand x d))) d
  /-- True output claims give `N(r)` as the native term. -/
  term_of_post : ∀ x d rh rt β α ex sent ρ,
    B.Post (B.makeOutput x (Fin.append rh rt) β α ex sent ρ) d →
      B.natTerm x (Fin.append rh rt) sent = MvPolynomial.eval (Fin.append rh rt) (B.natSummand x d)
  /-- True output claims give `α G(r_h)` as the residual. -/
  residual_of_post : ∀ x d rh rt β α ex sent ρ,
    B.Post (B.makeOutput x (Fin.append rh rt) β α ex sent ρ) d →
      ρ = α * MvPolynomial.eval rh (B.gathSummand x d)

variable {B}

/-- The head polynomial has at most the head degree in each head variable. -/
theorem degreeOf_headPoly_le (h : B.MemberFacts) (x : In) (c : Fin 2 → F128) (d : O.Data)
    (j : Fin B.exit) : (B.headPoly x c d).degreeOf j ≤ B.headDeg j :=
  (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le_max
    ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans
      ((degreeOf_tailSum_le _ j).trans (h.natDeg_le x d _)))
    ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans (h.gathDeg_le x d j)))

/-- The tail polynomial has at most the native degree in each tail variable. -/
theorem degreeOf_tailPoly_le (h : B.MemberFacts) (x : In) (β : F128) (r : Fin B.exit → F128)
    (d : O.Data) (k : Fin B.tail) : (B.tailPoly x β r d).degreeOf k ≤ B.tailDeg k :=
  (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
    ((degreeOf_atHead_le r _ k).trans (h.natDeg_le x d _))

variable (B)

/-! ## Completeness -/

/-- **Every run keeps the committed data.** -/
theorem keeps (x : In) (d : O.Data) (tr : OracleTranscript B.spec) :
    ((B.script x).eval d tr).2.2 = d := by
  obtain ⟨c, tr⟩ := tr
  erw [Choreo.eval.eq_6]
  refine eval_bind_keeps (fun tr => by rw [eval_sumcheckWithSchedule]) (fun e tr => ?_) tr
  obtain ⟨ex, tr⟩ := tr
  erw [Choreo.eval.eq_3]
  refine eval_bind_keeps (fun tr => by rw [eval_sumcheckWithSchedule]) (fun t tr => ?_) tr
  obtain ⟨sent, ⟨⟩⟩ := tr
  rfl

/-- **The honest run of a prefix batch is complete**: from true input claims at the table `d`,
every honest run accepts, keeps `d`, and leaves true output claims. It also leaves true any fact
`Q` of every output that the verifier forms, `B.makeOutput` at any batch point, coefficients,
exit message, sent values and residual. -/
theorem completeAt_script (h : B.MemberFacts) {x : In} {d : O.Data} (pre : B.Pre x d)
    {Q : Out → Prop}
    (extra : ∀ rh rt β α ex sent ρ, Q (B.makeOutput x (Fin.append rh rt) β α ex sent ρ)) :
    CompleteAt (B.script x) d fun y o => o = d ∧ B.Post y d ∧ Q y := by
  obtain ⟨natSum, gathSum⟩ := h.claims_of_pre x d pre
  refine CompleteAt.challenge fun c => ?_
  have sum : B.combinedClaim x c = Hosted.cubeSum (B.headPoly x c d) := by
    rw [B.cubeSum_headPoly, combinedClaim, natSum, gathSum]
  refine CompleteAt.bind (completeAt_sumcheckWithSchedule B.headDeg_pos
    (degreeOf_headPoly_le h x c) sum.symm) fun e o mid => ?_
  obtain ⟨rfl, value⟩ := mid
  have exit := h.honest_exit x o e.point (c 0) (c 1) pre
  have tailSum : B.nativeClaim (B.honestExit x e.point (c 0) (c 1) o) =
      Hosted.cubeSum (B.tailPoly x (c 0) e.point o) := by
    rw [exit, B.cubeSum_tailPoly]
  refine CompleteAt.send (CompleteAt.bind (completeAt_sumcheckWithSchedule B.tailDeg_pos
    (degreeOf_tailPoly_le h x (c 0) e.point) tailSum.symm) fun t o' mid => ?_)
  obtain ⟨rfl, tvalue⟩ := mid
  have residual : e.value - B.nativeClaim (B.honestExit x e.point (c 0) (c 1) o') =
      c 1 * MvPolynomial.eval e.point (B.gathSummand x o') := by
    rw [value, B.eval_headPoly, exit, add_sub_cancel_left]
  refine CompleteAt.send (completeAt_finish_check (decide_eq_true ?_)
    ⟨rfl, ?_, extra _ _ _ _ _ _ _⟩)
  · rw [tvalue, B.eval_tailPoly, h.honest_term x o' _ pre]
  · rw [residual]
    exact h.honest_post x o' e.point t.point (c 0) (c 1) pre

/-! ## Soundness -/

/-- **The coefficients rarely make the combined claim true** from false input claims: the
combined claim `β v_N + α v_G = β ∑ N + α ∑ G` holds with probability at most `1 / |F|` over
uniform `(β, α)`, since it says that `(β, α)` is a zero of a nonzero linear form. -/
theorem prob_combinedClaim_le (h : B.MemberFacts) {x : In} {d : O.Data} (npre : ¬ B.Pre x d) :
    Pr{let c ← $ᵗ (Fin 2 → F128)}[B.combinedClaim x c = Hosted.cubeSum (B.headPoly x c d)] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  have hv : ![B.natClaim x - Hosted.cubeSum (B.natSummand x d),
      B.gathClaim x - Hosted.cubeSum (B.gathSummand x d)] ≠ 0 := by
    intro h0
    have h₀ := congrFun h0 0
    have h₁ := congrFun h0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_eq_zero] at h₀ h₁
    exact npre (h.pre_of_claims x d h₀ h₁)
  have same (c : Fin 2 → F128) :
      (CoreDefinitions.independentGenerator (Fin 2) F128 c ⬝ᵥ
          ![B.natClaim x - Hosted.cubeSum (B.natSummand x d),
            B.gathClaim x - Hosted.cubeSum (B.gathSummand x d)] = 0) =
        (B.combinedClaim x c = Hosted.cubeSum (B.headPoly x c d)) := by
    rw [B.cubeSum_headPoly, combinedClaim]
    simp only [CoreDefinitions.independentGenerator, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact propext ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩
  have hProb := CoreDefinitions.prob_dotProduct_independentGenerator_eq_zero _ hv
  simp only [same, one_div] at hProb
  exact hProb.le

/-- **Soundness after the tail**, at the head claim `e`, the exit message `ex` and the tail claim
`t`: true output claims and the terminal check give the residual claim `v_head − c_native =
α G(r_h)` and `v' = β N(r_h, r_t)`; a fact `Q` of the output claims gives that each zero
polynomial `h_i` vanishes at the batch point. -/
theorem soundAt_afterTail (h : B.MemberFacts) {ι : Type}
    (poly : In → O.Data → ι → MvPolynomial (Fin (B.exit + B.tail)) F128) {Q : Out → O.Data → Prop}
    (hQ : ∀ x o rh rt β α ex sent ρ, Q (B.makeOutput x (Fin.append rh rt) β α ex sent ρ) o →
      ∀ i, MvPolynomial.eval (Fin.append rh rt) (poly x o i) = 0)
    (x : In) (c : Fin 2 → F128) (e : EvalClaim B.exit) (ex : B.SentExit)
    (t : EvalClaim B.tail) (o : O.Data)
    {err : ChallengeNode oracleRoles
      (OracleProtocolSpec.message B.SentOut fun _ => .done) → ℝ≥0∞} :
    SoundAt (B.afterTail x c e ex t) o
      (((e.value - B.nativeClaim ex = c 1 * MvPolynomial.eval e.point (B.gathSummand x o)) ∧
          t.value = MvPolynomial.eval t.point (B.tailPoly x (c 0) e.point o)) ∧
        ∀ i, MvPolynomial.eval t.point (atHead e.point (poly x o i)) = 0)
      (fun y o' => B.Post y o' ∧ Q y o') err := by
  refine SoundAt.message fun sent => soundAt_done fun checks post => ⟨⟨?_, ?_⟩, fun i => ?_⟩
  · exact h.residual_of_post x o e.point t.point (c 0) (c 1) ex sent _ post.1
  · have terminal : t.value = c 0 * B.natTerm x (Fin.append e.point t.point) sent :=
      of_decide_eq_true (checks _ List.mem_cons_self)
    rw [terminal, h.term_of_post x o e.point t.point (c 0) (c 1) ex sent _ post.1,
      B.eval_tailPoly]
  · rw [eval_atHead]
    exact hQ x o e.point t.point (c 0) (c 1) ex sent _ post.2 i

/-- **Soundness after the head**, at the head claim `e`: if `v_head = P(r_h)` is false, the
residual claim is false or the exit claim `c_native` is not the sum of the tail polynomial, and
the tail Sum-check catches the second case; if some `h_i(r_h, ·)` is nonzero, the tail rounds
catch it at the same errors. -/
theorem soundAt_afterHead (h : B.MemberFacts) {ι : Type}
    (poly : In → O.Data → ι → MvPolynomial (Fin (B.exit + B.tail)) F128)
    (deg : ∀ x d i j, (poly x d i).degreeOf j ≤ B.degNat j) {Q : Out → O.Data → Prop}
    (hQ : ∀ x o rh rt β α ex sent ρ, Q (B.makeOutput x (Fin.append rh rt) β α ex sent ρ) o →
      ∀ i, MvPolynomial.eval (Fin.append rh rt) (poly x o i) = 0)
    (x : In) (c : Fin 2 → F128) (e : EvalClaim B.exit) (o : O.Data) :
    SoundAt (B.afterHead x c e) o
      ((True ∧ e.value = MvPolynomial.eval e.point (B.headPoly x c o)) ∧
        ∀ iy : ι × (Fin B.tail → F128),
          MvPolynomial.eval e.point (atTail iy.2 (poly x o iy.1)) = 0)
      (fun y o' => B.Post y o' ∧ Q y o') B.exitThenTailError := by
  refine SoundAt.message fun ex => SoundAt.bind_of_accepts
    (((soundAt_sumcheckWithSchedule B.tailDeg_pos (degreeOf_tailPoly_le h x (c 0) e.point)
      (fun o' => e.value - B.nativeClaim ex = c 1 * MvPolynomial.eval e.point (B.gathSummand x o'))
      (state := True ∧ e.value = MvPolynomial.eval e.point (B.headPoly x c o))
      fun hin => ⟨trivial, ?_⟩).and
      (soundAt_sumcheckWithSchedule_side (fun o' i => atHead e.point (poly x o' i))
        (fun d i k => (degreeOf_atHead_le _ _ k).trans (deg x d i _)) _ o)).weaken
      (fun hin => ⟨hin.1, fun iy => ?_⟩) fun _ _ p => p)
    fun tr _ => B.soundAt_afterTail h poly hQ x c e ex _ _
  · obtain ⟨residual, sum⟩ := hin
    change B.nativeClaim ex = _ at sum
    rw [B.eval_headPoly, ← B.cubeSum_tailPoly, ← sum, ← residual, add_sub_cancel]
  · rw [eval_atTail, ← eval_atHead, hin.2 iy.1, map_zero]

/-- **Soundness of a prefix batch with zero polynomials beside its input claims.** From false
input claims or a nonzero `h_i`, an accepting run ends with true output claims and a fact `Q`
that says each `h_i` vanishes at the batch point only through a bad challenge: the coefficients
at `1 / |F|`, head round `j` at `max(degNat j, degGath j) / |F|` and tail round `k` at
`degNat (e + k) / |F|`. Each `h_i` has degree at most `degNat j` in round `j`, and is zero when
its restrictions to all tail points are (`zero`). -/
theorem soundAt_script (h : B.MemberFacts) {ι : Type}
    (poly : In → O.Data → ι → MvPolynomial (Fin (B.exit + B.tail)) F128)
    (deg : ∀ x d i j, (poly x d i).degreeOf j ≤ B.degNat j)
    (zero : ∀ x d i, (∀ y, atTail y (poly x d i) = 0) → poly x d i = 0)
    {Q : Out → O.Data → Prop}
    (hQ : ∀ x o rh rt β α ex sent ρ, Q (B.makeOutput x (Fin.append rh rt) β α ex sent ρ) o →
      ∀ i, MvPolynomial.eval (Fin.append rh rt) (poly x o i) = 0)
    (x : In) (d : O.Data) :
    SoundAt (B.script x) d (B.Pre x d ∧ ∀ i, poly x d i = 0) (fun y o => B.Post y o ∧ Q y o)
      B.rbrError := by
  refine SoundAt.draw (fun c => B.combinedClaim x c = Hosted.cubeSum (B.headPoly x c d) ∧
    ∀ i, poly x d i = 0) (fun npre => ?_) fun c => ?_
  · by_cases allZero : ∀ i, poly x d i = 0
    · exact (prEvent_mono _ _ _ fun _ hc => hc.1).trans
        (B.prob_combinedClaim_le h fun pre => npre ⟨pre, allZero⟩)
    · exact (prEvent_eq_zero_of_forall_not _ _ fun _ hc => allZero hc.2).trans_le bot_le
  refine SoundAt.bind_of_accepts (((soundAt_sumcheckWithSchedule B.headDeg_pos
    (degreeOf_headPoly_le h x c) (fun _ => True) fun hin => hin.2).and
    (soundAt_sumcheckWithSchedule_side
      (fun o (iy : ι × (Fin B.tail → F128)) => atTail iy.2 (poly x o iy.1))
      (fun o iy j => (degreeOf_atTail_le _ _ j).trans ((deg x o _ _).trans (le_max_left _ _)))
      _ d)).weaken
    (fun hin => ⟨hin.1, fun i => zero x d i fun y => hin.2 (i, y)⟩) fun _ _ p => p)
    fun tr _ => B.soundAt_afterHead h poly deg hQ x c _ _

/-! ## The certificate -/

/-- The errors after the exit message sum to at most `∑_k degNat (e + k) / |F|` along every
path: the exit message charges nothing, and the tail rounds their degrees. -/
theorem sum_exitThenTailError_le (path : Path B.exitThenTailSpec) :
    ∑ c ∈ challengeNodesOn oracleRoles B.exitThenTailSpec path, B.exitThenTailError c ≤
      ∑ k, (((B.tailDeg k : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨ex, path⟩ := path
  rw [sum_challengeNodesOn_sender (h := rfl)]
  refine (sum_challengeNodesOn_combineDraw _ _ _ _ path).le.trans ?_
  rw [Finset.sum_const_zero, add_zero]
  exact sum_scheduledRbrError_le B.tailDeg _

/-- **The errors of a prefix batch** sum to at most `errBound` along every path. -/
theorem sum_rbrError_le (path : Path B.spec) :
    ∑ c ∈ challengeNodesOn oracleRoles B.spec path, B.rbrError c ≤ B.errBound := by
  obtain ⟨c, path⟩ := path
  rw [sum_challengeNodesOn_receiver (h := rfl)]
  exact add_le_add le_rfl ((sum_challengeNodesOn_combineDraw _ _ _ _ path).le.trans
    (add_le_add (sum_scheduledRbrError_le B.headDeg _) (B.sum_exitThenTailError_le _)))

/-- **A prefix batch is certified** when its polynomials satisfy `PrefixBatch.MemberFacts`. It is
perfectly complete; from false input claims, the coefficients make the combined claim true with
probability at most `1 / |F|`, a head round of degree `max(degNat j, degGath j)` or a tail round
of degree `degNat (e + k)` makes a false claim true with probability at most its degree over
`|F|`, and the exit message and the terminal check add nothing. The errors sum to
`B.errBound`, which `stage_errBound` writes in closed form. -/
theorem stage_cert (h : B.MemberFacts) : B.stage.Cert := by
  refine Stage.Cert.of_inputs (fun x d tr => B.keeps x d tr) (fun x d pre => ?_)
    (fun x d => ?_) fun path => B.sum_rbrError_le path
  · exact fun obs hobs => (B.completeAt_script h pre (Q := fun _ => True)
      (fun _ _ _ _ _ _ _ => trivial) obs hobs).imp_right fun p => ⟨p.1, p.2.1⟩
  · exact (B.soundAt_script h (ι := Empty) (fun _ _ => Empty.elim) (fun _ _ i => i.elim)
      (fun _ _ i => i.elim) (Q := fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ i => i.elim)
      x d).weaken (fun p => p.1) fun _ _ p => ⟨p, trivial⟩

/-! ## A side family -/

/-- **A side family of a prefix batch**, indexed by `ι`: polynomials `h_i` in all the batch's
rounds, read from the input claims and the committed data, of degree at most the native degree
in each variable. The side claim is that each `h_i` is the zero polynomial; the side output claim
`post` says, on every output that the verifier forms, that each `h_i` vanishes at the batch
point. -/
structure Side (ι : Type) where
  /-- The polynomial `h_i` in all rounds, from the input claims and the committed data. -/
  poly : In → O.Data → ι → MvPolynomial (Fin (B.exit + B.tail)) F128
  /-- `h_i` has degree at most `degNat j` in the variable of round `j`, so a round's error covers
  it. It holds for every input and data, also where the claims are false. -/
  degree_le : ∀ x d i j, (poly x d i).degreeOf j ≤ B.degNat j
  /-- The side output claim, as a predicate on the output record and the data. -/
  post : Out → O.Data → Prop
  /-- On the output that the verifier forms at the batch point `r = (r_h, r_t)`, the side output
  claim says exactly that every `h_i` vanishes at `r`. -/
  post_iff : ∀ x d rh rt β α ex sent ρ,
    post (B.makeOutput x (Fin.append rh rt) β α ex sent ρ) d ↔
      ∀ i, MvPolynomial.eval (Fin.append rh rt) (poly x d i) = 0

variable {ι : Type}

/-- **The prefix batch with a side family as a stage.** It runs the batch's script and charges
the batch's errors. Its input claims are the batch's and `h_i = 0` for every `i`; its output
claims are the batch's and the side output claim. -/
def stageWithSide (S : B.Side ι) : Stage O In Out where
  spec := B.spec
  script := B.script
  Pre x d := B.Pre x d ∧ ∀ i, S.poly x d i = 0
  Post y d := B.Post y d ∧ S.post y d
  err := B.rbrError
  errBound := B.errBound

/-- **A prefix batch with a side family is certified** when its polynomials satisfy
`PrefixBatch.MemberFacts` and its native degrees are below `|F|`, at the batch's errors. In the
head, a nonzero `h_i` has a tail point `y` at which `h_i(·, y)` is nonzero (`eq_zero_of_atTail`),
which a head round makes zero with probability at most the round's degree over `|F|`; in the
tail, a nonzero `h_i(r_h, ·)` is caught the same way. -/
theorem stageWithSide_cert (h : B.MemberFacts) (small : ∀ j, B.degNat j < Fintype.card F128)
    (S : B.Side ι) : (B.stageWithSide S).Cert := by
  refine Stage.Cert.of_inputs (B.stage_cert h).keeps (fun x d pre => ?_) (fun x d => ?_)
    (B.stage_cert h).bound
  · exact B.completeAt_script h pre.1 fun rh rt β α ex sent ρ =>
      (S.post_iff x d rh rt β α ex sent ρ).mpr fun i => by rw [pre.2 i, map_zero]
  · exact B.soundAt_script h S.poly S.degree_le
      (fun x d i => eq_zero_of_atTail _ fun j => (S.degree_le x d i j).trans_lt (small j))
      (Q := S.post) (fun x o rh rt β α ex sent ρ => (S.post_iff x o rh rt β α ex sent ρ).mp) x d

end PrefixBatch

end BinaryJoltQed.Piop.Stages
