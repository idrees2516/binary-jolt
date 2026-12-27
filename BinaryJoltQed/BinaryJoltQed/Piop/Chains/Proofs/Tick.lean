import BinaryJoltQed.Piop.Chains.Proofs.Algebra
import BinaryJoltQed.Piop.Chains.Proofs.Composition
import BinaryJoltQed.Piop.Chains.Defs.TailSound

/-!
# Security of a shared tick

A shared tick is complete and round-by-round sound with the error `tickError`, whenever both of
its layers are sound (`Layer.Sound`). The proof composes the two openings, the coefficient draw,
the batched rounds, the reports and the two closings. The terminal check yields honest reports
as the intermediate claim; each closing must catch a dishonest report.

## Main statements

* `tickSumcheck_secure`: the batched rounds, the reports and the closings, from the combined claim.
* `tick_secure`: a shared tick is complete and sound.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor CoreDefinitions Verifier.Transcript
  MvPolynomial
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X Y : Type}

/-! ### The pieces of a shared tick -/

/-- The batching coefficients have error one over the field size. -/
private theorem drawSecure (value : O.Data → Fin 2 → F128) :
    Secure True (drawCoefficients (O := O)) {x | ∀ i, x.1 i = value x.2 i}
      {x | x.1.1 = x.1.2.1 ⬝ᵥ value x.2} {x | x.1.1 = x.1.2.1 ⬝ᵥ value x.2}
      (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) := by
  let claimValue := fun i (_ : Unit) (d : O.Data) => value d i
  let gen := independentGenerator (Fin 2) F128
  refine Secure.specialize (X := Fin 2 → F128) (O := O)
    (input := {x | ∀ i, x.1 i = value x.2 i})
    (s := fun _ => Batching.combineClaims (Stmt := fun _ => Unit) (B := O) gen Unit)
    (mid := fun _ => Batching.claimsLanguage (B := O) claimValue)
    (fun claims i => (claims i, ())) (fun _ _ => Iff.rfl) fun _ => ?_
  constructor
  · exact fun _ => Batching.combineClaims_perfectlyComplete (B := O) claimValue gen Unit
  · refine Batching.combineClaims_rbrSoundness (B := O) claimValue gen
      (ε := (Fintype.card F128 : ℝ≥0∞)⁻¹) ?_
    intro w hw
    rw [prob_dotProduct_independentGenerator_eq_zero w hw, one_div]

/-- Honest reports pass the terminal check, and passing it with honest reports proves the final
claim of the rounds. -/
private theorem reportsSecure {u : Layer O X} {v : Layer O Y}
    (hu : ∀ c point data, u.term c point (u.report c point data) =
      MvPolynomial.eval point (u.summand c data))
    (hv : ∀ c point data, v.term c point (v.report c point data) =
      MvPolynomial.eval point (v.summand c data))
    (cu : u.Claim) (cv : v.Claim) (coefficients : Fin 2 → F128) :
    Secure True (tickReports u v cu cv coefficients)
      (finalLanguage (O := O) (tickBound u v) (tickPolynomial u v cu cv coefficients)
        (fun _ => True))
      (pairLanguage u.reportLanguage v.reportLanguage)
      (pairLanguage u.reportLanguage v.reportLanguage)
      (fun _ => 0) := by
  constructor
  · rintro _ ⟨⟨t, x, challenges⟩, d⟩ w ⟨_, ht⟩ obs hobs
    have hCheck : t = tickExpected u v cu cv coefficients (tickPoint u v challenges)
        (u.report cu (firstPoint u v (tickPoint u v challenges)) d)
        (v.report cv (secondPoint u v (tickPoint u v challenges)) d) := by
      dsimp only at ht
      rw [ht, tickPolynomial_eval, tickExpected, hu, hv, tickPoint]
    simp only [Choreo.jointRun, tickReports, Choreo.withInputOracles, Choreo.jointRunAux_send,
      Choreo.jointRunAux_finish, mem_support_bind_iff, Choreo.support_liftUnif,
      Choreo.support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
    obtain ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩ := hobs
    refine ⟨?_, rfl, rfl⟩
    simp only [Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_check,
      Choreo.VerifierComp.eval_monadPure, OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp,
      OracleMap.id, Function.comp_apply, hCheck, decide_true, List.append_nil,
      List.all_cons, List.all_nil, Bool.and_true, ite_true]
  · refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _
      fun ⟨⟨t, x, ch⟩, d⟩ hx => .messageKeep fun ru => .messageKeep fun rv => .done fun _ hAcc => hx ?_
    rw [Choreo.oracleVerifier_validAcceptance_iff] at hAcc
    have hCheck : t = tickExpected u v cu cv coefficients (tickPoint u v ch) ru rv :=
      of_decide_eq_true (hAcc.1 _ List.mem_cons_self)
    have hru : ru = u.report cu (firstPoint u v (tickPoint u v ch)) d := hAcc.2.1
    have hrv : rv = v.report cv (secondPoint u v (tickPoint u v ch)) d := hAcc.2.2
    refine ⟨trivial, hCheck.trans ?_⟩
    rw [tickExpected, hru, hrv, hu, hv, tickPolynomial_eval, tickPoint]

/-- The reports, the terminal check and the closings. -/
private theorem afterSecure {u : Layer O X} {v : Layer O Y} {outX : Set (X × O.Data)}
    {outY : Set (Y × O.Data)} (hu : u.TailSound outX) (hv : v.TailSound outY)
    (cu : u.Claim) (cv : v.Claim) (coefficients : Fin 2 → F128) :
    Secure True (tickAfterRounds u v cu cv coefficients)
      (finalLanguage (O := O) (tickBound u v) (tickPolynomial u v cu cv coefficients)
        (fun _ => True))
      (pairLanguage outX outY) (pairLanguage outX outY)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (tickReportsSpec u v)
        (fun _ => tickClosingSpec u v) (fun _ => 0) fun _ =>
          combineDraw (m := fun _ => ℝ≥0∞) oracleRoles u.closeSpec (fun _ => v.closeSpec)
            u.closeError fun _ => v.closeError) :=
  (reportsSecure hu.report_term hv.report_term cu cv coefficients).bind
    (secureSeqFirst (t := frameSecond v.closing) hu.closing (secureFrameSecond hv.closing))

/-- **The batched rounds, the reports and the closings are secure.** Start from the claims `cu`
and `cv` of the two layers and a combined claim. The combined claim is right when its value is
the coefficients against the two sums over the cube. From a right combined claim the tick
reaches `outX` and `outY`. The error is that of the rounds, then the two closings.

Read the input language as the combined claims `x.1` whose value `x.1.1` equals the coefficients
`x.1.2.1` against the two cube sums.

The premises `hu` and `hv` are the facts about each layer after its opening
(`Layer.TailSound`). The openings are not used, so a tick with another opening reuses this.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
theorem tickSumcheck_secure {u : Layer O X} {v : Layer O Y} {outX : Set (X × O.Data)}
    {outY : Set (Y × O.Data)} (hu : u.TailSound outX) (hv : v.TailSound outY)
    (cu : u.Claim) (cv : v.Claim) :
    Secure True (tickSumcheck u v cu cv)
      {x | x.1.1 = x.1.2.1 ⬝ᵥ ![cubeSum (u.summand cu x.2), cubeSum (v.summand cv x.2)]}
      (pairLanguage outX outY) (pairLanguage outX outY)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (tickRoundsSpec u v)
        (fun _ => tickAfterSpec u v)
        (scheduledRbrError (tickBound u v) (degreeLeftOf (tickSchedule u v)) (tickRounds u v))
        fun _ => combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (tickReportsSpec u v)
          (fun _ => tickClosingSpec u v) (fun _ => 0) fun _ =>
            combineDraw (m := fun _ => ℝ≥0∞) oracleRoles u.closeSpec (fun _ => v.closeSpec)
              u.closeError fun _ => v.closeError) := by
  let P := tickPolynomial u v cu cv
  have pos (j : Fin (tickRounds u v)) : 1 ≤ tickSchedule u v j := by
    refine le_max_of_le_left ?_
    unfold headDegree
    split
    · exact hu.degrees_pos _
    · exact le_rfl
  have tail (c : Combined) :=
    (roundsSecure (O := O) (bound := tickBound u v) True (tickSchedule u v) (P c.2.1)
      (fun _ => True) pos (fun j => Finset.le_sup (f := tickSchedule u v) (Finset.mem_univ j))
      (fun d j => tickPolynomial_degreeOf_le u v hu.degreeOf_summand_le hv.degreeOf_summand_le
        cu cv c.2.1 d j)).bind (afterSecure hu hv cu cv c.2.1)
  refine Secure.specialize (s := fun c : Combined => fun t : F128 =>
      (runRounds (O := O) (tickBound u v) (tickSchedule u v) (P c.2.1) t).bind
        (tickAfterRounds u v cu cv c.2.1))
    (mid := fun c => {q | True ∧ q.1 = cubeSum (P c.2.1 q.2)}) (fun c => c.1) (fun c d => ?_) tail
  change (True ∧ c.1 = cubeSum (tickPolynomial u v cu cv c.2.1 d)) ↔
    c.1 = c.2.1 ⬝ᵥ ![cubeSum (u.summand cu d), cubeSum (v.summand cv d)]
  rw [true_and, tickPolynomial_cubeSum]
  simp [dotProduct, Fin.sum_univ_two]

/-- The coefficient draw and everything after it, from two true Sum-check claims. -/
private theorem batchSecure {u : Layer O X} {v : Layer O Y} {inX outX : Set (X × O.Data)}
    {inY outY : Set (Y × O.Data)} (hu : u.Sound inX outX) (hv : v.Sound inY outY) :
    Secure True (tickBatch u v) (pairLanguage u.claimLanguage v.claimLanguage)
      (pairLanguage outX outY) (pairLanguage outX outY)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
        (Batching.combineClaimsProtocolSpec (Fin 2 → F128)) (fun _ => tickSumcheckSpec u v)
        (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) fun _ =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (tickRoundsSpec u v)
        (fun _ => tickAfterSpec u v)
        (scheduledRbrError (tickBound u v) (degreeLeftOf (tickSchedule u v)) (tickRounds u v))
        fun _ => combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (tickReportsSpec u v)
          (fun _ => tickClosingSpec u v) (fun _ => 0) fun _ =>
            combineDraw (m := fun _ => ℝ≥0∞) oracleRoles u.closeSpec (fun _ => v.closeSpec)
              u.closeError fun _ => v.closeError) := by
  let value := fun (c : u.Claim × v.Claim) (d : O.Data) =>
    ![cubeSum (u.summand c.1 d), cubeSum (v.summand c.2 d)]
  refine Secure.specialize (s := fun c : u.Claim × v.Claim => fun claims : Fin 2 → F128 =>
      (drawCoefficients claims).bind (tickSumcheck u v c.1 c.2))
    (mid := fun c => {x | ∀ i, x.1 i = value c x.2 i})
    (fun c => ![u.claimedSum c.1, v.claimedSum c.2]) (fun c d => ?_)
    fun c => (drawSecure (value c)).bind (tickSumcheck_secure hu.tail hv.tail c.1 c.2)
  simp [value, Fin.forall_fin_two, pairLanguage, Layer.claimLanguage]

/-- **A shared tick is complete and round-by-round sound.** If the first layer is sound from
`inX` to `outX` and the second from `inY` to `outY`, the tick reduces the pair of claims in
`inX` and `inY` to the pair in `outX` and `outY`. Its error is `tickError`. -/
theorem tick_secure {u : Layer O X} {v : Layer O Y} {inX outX : Set (X × O.Data)}
    {inY outY : Set (Y × O.Data)} (hu : u.Sound inX outX) (hv : v.Sound inY outY) :
    Secure True (tick u v) (pairLanguage inX inY) (pairLanguage outX outY)
      (pairLanguage outX outY) (tickError u v) :=
  secureSeqFirst
    (t := fun w : u.Claim × Y => (v.opening w.2).bind fun cv => tickBatch u v (w.1, cv))
    hu.opening (secureSeqSecond hv.opening (batchSecure hu hv))

end BinaryJoltQed.Piop.Chains
