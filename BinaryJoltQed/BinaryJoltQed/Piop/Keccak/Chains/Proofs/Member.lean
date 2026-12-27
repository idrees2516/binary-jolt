import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Alone
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Summand
import BinaryJoltQed.Piop.Chains.Proofs.Composition

/-!
# The member form of a Keccak GKR layer

In a shared tick a Keccak GKR layer runs as an opening, rounds on `layerSummand`, a report and a
closing. This file proves the facts about the opening, the report and the closing that
`Layer.Sound` asks for.

* The opening is secure from a claim at level `k` to a true Sum-check claim. Its only error is
  the product point `s`.
* The honest report gives the summand's value at the final point.
* The closing is secure from an honest report to a claim at level `k + 1`. A dishonest report
  leads to a true claim for at most two values of `β`.

## Main statements

* `layerOpening_secure`, `layerReport_term`, `layerClosing_secure`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal
open Interactive Interaction OracleComp Choreo MvPolynomial
open BinaryJoltQed.Piop.Hosted BinaryJoltQed.Piop.Chains BinaryJoltQed.Verifier.Transcript

variable {shape : Shape} (params : Params F128) (k : Fin shape.depth)
  [SampleableType params.productPoints]

/-- **The honest report gives the summand's value.** The term of the honest terminal values at a
point is the summand at that point. -/
theorem layerReport_term (opened : OpenedLayer shape)
    (point : Fin (shape.yVars + localVars) → F128) (tables : KeccakTables) :
    (chainLayer params k).term opened point ((chainLayer params k).report opened point tables) =
      eval point ((chainLayer params k).summand opened tables) := by
  show _ = eval point (layerSummand (stepFrame params k opened.state.claim tables opened.productPoint))
  rw [eval_layerSummand]
  rfl

variable (hcorrect : params.rmfe.Correct)

omit [SampleableType params.productPoints] in
include hcorrect in
/-- **The honest product of a true claim.** It passes the product check, and at every product
point it gives the true first pack relation. -/
theorem stepProduct_spec (claim : Claim shape F128) (tables : KeccakTables)
    (h : claim.Holds (levelStates shape tables.start k)) :
    checkProduct params.rmfe k claim (stepProduct params k claim tables) ∧
      ∀ s, (stepFrame params k claim tables s).PackHolds 0 0
        (polyEval (stepProduct params k claim tables) s) := by
  refine ⟨(packedProduct_check (projectProduct_embedding hcorrect) k claim
    (levelStates shape tables.start (k.val + 1))).mpr ?_,
    packedProduct_eval hcorrect (polyEval_embedding params.rmfe) claim _⟩
  rw [levelStates_succ shape tables.start k.isLt]
  exact h

/-- The statement after the product point of the opening, for the layer state `state`: the
first pack relation holds at the product polynomial, and the side condition holds. -/
def OpenedHolds (extra : KeccakTables → Prop) (state : LayerState shape F128) :
    Set (((Fin params.rmfe.productBits → F128) × params.productPoints) × KeccakTables) :=
  {y | (stepFrame params k state.claim y.2 y.1.2).PackHolds 0 0 (polyEval y.1.1 y.1.2) ∧ extra y.2}

include hcorrect in
/-- The opening at a fixed layer state is secure to `OpenedHolds`. -/
theorem openLayer_secure (extra : KeccakTables → Prop) (state : LayerState shape F128) :
    Secure True (openLayer (S := LayerState shape F128) params k state.claim
        fun tables => stepProduct params k state.claim tables)
      {y | (state, y.2) ∈ restrict (streamLanguage shape k) extra}
      (OpenedHolds params k extra state) (OpenedHolds params k extra state)
      (fun _ => ((params.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) /
        (params.productPoints.card : ℝ≥0∞)) where
  complete _ := openLayer_complete params k state.claim _
    (fun d product s => (stepFrame params k state.claim d s).PackHolds 0 0 (polyEval product s) ∧
      extra d)
    fun x hx => ⟨(stepProduct_spec params k hcorrect state.claim x.1.2 hx.1).1,
      fun s => ⟨(stepProduct_spec params k hcorrect state.claim x.1.2 hx.1).2 s, hx.2⟩⟩
  sound := openLayer_sound params hcorrect extra k state.claim _

include hcorrect in
/-- **The opening is secure.** From a claim at level `k`, it reaches a true Sum-check claim. A
false claim with a passing product check gives a true Sum-check claim for at most a
`(productBits - 1) / |S|` share of product points. -/
theorem layerOpening_secure (extra : KeccakTables → Prop) :
    Secure True (chainLayer params k).opening (restrict (streamLanguage shape k) extra)
      (restrict (chainLayer params k).claimLanguage extra)
      (restrict (chainLayer params k).claimLanguage extra) (chainLayer params k).openError := by
  refine Secure.specialize (s := fun state : LayerState shape F128 => fun x =>
      (openLayer params k state.claim (fun tables => stepProduct params k state.claim tables)
        x).mapStmt fun opened => (⟨state, opened.2, polyEval opened.1 opened.2⟩ : OpenedLayer shape))
    (mid := fun state => {y | (state, y.2) ∈ restrict (streamLanguage shape k) extra}) id
    (fun _ _ => ?_) fun state => ?_
  · exact Iff.rfl
  refine secureMapStmt ?_ ?_ (openLayer_secure params k hcorrect extra state)
  · rintro y d ⟨hy, hExtra⟩
    exact ⟨(packHolds_zero_iff _ 0 _).mp hy, hExtra⟩
  · rintro y d ⟨hy, hExtra⟩
    exact ⟨(packHolds_zero_iff _ 0 _).mpr hy, hExtra⟩

/-- From a dishonest report, the next claim holds at level `k + 1` for at most a `2 / |F|` share
of `β`. The next claim combines the terminals with `β` as a quadratic, so two distinct reports
agree for at most two values of `β`. -/
theorem closing_bound (extra : KeccakTables → Prop) (opened : OpenedLayer shape)
    (point : Fin (shape.yVars + localVars) → F128) (t : Fin 3 → F128) (d : KeccakTables)
    (hx : ((opened, point, t), d) ∉ restrict (chainLayer params k).reportLanguage extra) :
    uniformProb Finset.univ (fun beta => (nextClaim (shape := shape)
        (instanceWeights params.rmfe opened.productPoint) (tickPack point) (tickLocal point) beta
          t).Holds (levelStates shape d.start (k.val + 1)) ∧ extra d) ≤ fieldShare F128 2 := by
  by_cases hs : extra d
  · have hne : t ≠ layerReport params k opened point d := fun h => hx ⟨h, hs⟩
    have eval3 (u : Fin 3 → F128) (x : F128) : polyEval u x = u 0 + x * (u 1 + x * u 2) := by
      simp [polyEval, Fin.sum_univ_succ]
      ring
    refine (uniformProb_mono fun _ h => h.1).trans ?_
    rw [fieldShare_eq, Nat.cast_ofNat, ← Finset.card_univ,
      show (2 : ℝ≥0∞) = ((3 - 1 : ℕ) : ℝ≥0∞) by norm_num]
    refine coefficient_collision _ _ t (layerReport params k opened point d) fun beta hb =>
      ⟨hne, ?_⟩
    rw [eval3, eval3]
    exact (nextClaim_iff (stepFrame params k opened.state.claim d opened.productPoint)
      (tickPack point) (tickLocal point) t beta).mp hb
  · exact uniformProb_le_of_forall_not (fun _ h => hs h.2) _

/-- **The closing is secure.** From an honest report, every `β` gives a claim that holds at level
`k + 1`. A dishonest report gives such a claim for at most a `2 / |F|` share of `β`. -/
theorem layerClosing_secure (extra : KeccakTables → Prop) :
    Secure True (chainLayer params k).closing
      (restrict (chainLayer params k).reportLanguage extra)
      (restrict (streamLanguage shape (k.val + 1)) extra)
      (restrict (streamLanguage shape (k.val + 1)) extra) (chainLayer params k).closeError where
  complete _ := by
    rintro ⟨⟨opened, point, t⟩, d⟩ w ⟨ht, hExtra⟩ obs hobs
    simp only [jointRun, chainLayer, layerClosing, withInputOracles, jointRunAux_challenge,
      jointRunAux_finish, simulateQ_pure, pure_bind] at hobs
    obtain ⟨beta, _, hc⟩ := OracleComp.mem_support_bind_peel _ _ hobs
    obtain rfl := OracleComp.eq_of_mem_support_pure _ hc
    refine ⟨rfl, ?_, hExtra⟩
    exact (nextClaim_iff (stepFrame params k opened.state.claim d opened.productPoint)
      (tickPack point) (tickLocal point) t beta).mpr
      (by rw [show t = layerReport params k opened point d from ht]; rfl)
  sound := RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨⟨opened, point, t⟩, d⟩ hx =>
    .oracleChallenge
      (fun beta => (nextClaim (shape := shape) (instanceWeights params.rmfe opened.productPoint)
          (tickPack point) (tickLocal point) beta t).Holds (levelStates shape d.start (k.val + 1)) ∧
        extra d)
      (fun _ => (prob_uniform _).trans_le (closing_bound params k extra opened point t d hx))
      fun _ => .done fun bad acc => bad (accepted_mem acc)

end BinaryJoltQed.Piop.Keccak
