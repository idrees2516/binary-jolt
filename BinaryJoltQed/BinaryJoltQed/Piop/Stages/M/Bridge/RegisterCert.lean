import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Coverage
import BinaryJoltQed.Piop.Stages.SheetFoldCert

/-!
# The certificates of M registration

Each registered claim has a *discrepancy* (`RegisterView.claimError`), its claimed value minus
its weighted claim on its source. An endpoint's discrepancy does not depend on the membership
point. The `Advice` and `Imm` discrepancies at $\tau$ are the multilinear extensions at $\tau$ of
the per-record membership errors, so a failed membership leaves a nonzero multilinear polynomial
in $\tau$, which vanishes with probability at most $m/q$. A gather's discrepancy is the
combination, with the gather coefficients, of the discrepancies of its source's claims, so the
discrepancy of the summed gather claim is the combination of all claim discrepancies; a false
claim survives the uniform coefficients with probability at most $1/q$.

## Main statements

* `membershipDrawStage_cert`: the membership draw is certified with error $m/q$.
* `gatherCombineStage_cert`: the gather draw is certified with error $1/q$.
* `registerIntegerStage_cert`, `registerIntegerStage_errBound`: M registration is certified with
  error $m/q + 1/q$.
* `RegisterView.ofBridge_pre_iff`, `RegisterView.ofBridge_gathers_iff`: on a bridge view the
  input claims and the true gathers are the languages of `Integer.Bridge.coverageProtocol`.
* `RegisterView.gatherSumHolds_of_gathersHold`: true gathers give the stage's summed claim.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.M

open Interactive OracleComp CoreDefinitions ProbabilityTheory
open Verifier.Transcript (F128)
open Integer.Bridge (virtualClaim gatherWeight gatherValue BridgeView coverageInputLanguage
  coverageOutputLanguage)
open scoped ENNReal ProbabilityTheory

variable {O : OracleBundle} {A : Type} (view : RegisterView O) (data : O.Data)
  (values : Fin view.endpointCount → F128) (point : Fin view.logRecords → F128)

/-- The discrepancy of the summed gather claim is the coefficients' combination of all claim
discrepancies, since each claim belongs to exactly one source. -/
private lemma gatherSum_error (coefficients : Fin (view.endpointCount + 2) → F128) :
    ∑ source, gatherValue view.registration view.live point coefficients values source -
      ∑ source, virtualClaim (gatherWeight view.registration view.live point coefficients source)
        (view.virtualSource source data) =
    coefficients ⬝ᵥ view.claimError data values point := by
  rw [← Finset.sum_sub_distrib]
  simp only [view.gatherValue_sub_virtualClaim data values point coefficients, dotProduct, mul_ite,
    mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- True registered claims give a true summed gather claim at every coefficient vector. -/
private lemma gatherSumHolds_of_claims (hold : view.ClaimsHold data values point)
    (coefficients : Fin (view.endpointCount + 2) → F128) :
    view.GatherSumHolds
      ⟨point, coefficients, gatherValue view.registration view.live point coefficients values⟩
      data := by
  refine sub_eq_zero.mp ((gatherSum_error view data values point coefficients).trans ?_)
  rw [(view.claimsHold_iff_claimError_eq_zero data values point).mp hold]
  exact dotProduct_zero _

/-- From a false registered claim, the summed gather claim is true at uniform coefficients with
probability at most $1/q$: its discrepancy is a nonzero linear form in the coefficients. -/
private lemma gatherSumHolds_prob_le (hfalse : ¬ view.ClaimsHold data values point) :
    Pr{let c ← $ᵗ (Fin (view.endpointCount + 2) → F128)}[view.GatherSumHolds
      ⟨point, c, gatherValue view.registration view.live point c values⟩ data] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  have hne : view.claimError data values point ≠ 0 :=
    fun h => hfalse ((view.claimsHold_iff_claimError_eq_zero data values point).mpr h)
  have hprob := prob_dotProduct_independentGenerator_eq_zero _ hne
  rw [one_div] at hprob
  refine (prEvent_mono _ _ _ ?_).trans hprob.le
  intro c h
  change c ⬝ᵥ view.claimError data values point = 0
  rw [← gatherSum_error view data values point c]
  exact sub_eq_zero.mpr h

variable (Arith : A → O.Data → Prop)

/-- **The membership draw is certified** with error $m/q$. From true endpoints, class membership
and true arithmetic claims, every registered claim holds at every point $\tau$. From a false
endpoint or a failed membership, the registered claims all hold at a uniform $\tau$ with
probability at most $m/q$; false arithmetic claims stay false. -/
theorem membershipDrawStage_cert : (membershipDrawStage view Arith).Cert := by
  refine drawStage_cert (fun x d τ pre =>
    ⟨view.claimsHold_of_endpoints_of_membership d x.endpoints τ pre.1 pre.2.1, pre.2.2⟩)
    fun x d bad => ?_
  by_cases arith : Arith x.arithmetic d
  · refine (prEvent_mono _ _ _ fun τ h =>
      (view.claimsHold_iff_claimError_eq_zero d x.endpoints τ).mp h.1).trans
      (view.prob_claimError_eq_zero_le d x.endpoints fun h => bad ⟨h.1, h.2, arith⟩)
  · exact (prEvent_mono _ _ (fun _ => False) fun _ h => arith h.2).trans (by simp)

/-- **The gather draw is certified** with error $1/q$. True registered claims give a true summed
gather claim at every coefficient vector. From a false registered claim, the summed claim is true
at uniform coefficients with probability at most $1/q$; false arithmetic claims stay false. -/
theorem gatherCombineStage_cert : (gatherCombineStage view Arith).Cert := by
  refine drawMapStage_cert (fun y d c pre =>
    ⟨gatherSumHolds_of_claims view d y.claims.endpoints y.value pre.1 c, pre.2⟩) fun y d bad => ?_
  by_cases arith : Arith y.claims.arithmetic d
  · refine (prEvent_mono _ _ _ fun c h => h.1).trans
      (gatherSumHolds_prob_le view d y.claims.endpoints y.value fun h => bad ⟨h, arith⟩)
  · exact (prEvent_mono _ _ (fun _ => False) fun _ h => arith h.2).trans (by simp)

/-- **M registration is certified**: from true endpoints, class membership and true arithmetic
claims every honest run accepts with a true summed gather claim and the arithmetic claims; from
false input claims an accepting run ends with true output claims only through a bad membership
point or bad gather coefficients. -/
theorem registerIntegerStage_cert : (registerIntegerStage view Arith).Cert :=
  (membershipDrawStage_cert view Arith).seq (gatherCombineStage_cert view Arith)
    fun _ _ => Iff.rfl

/-- **The error of M registration** is $m/q + 1/q$. -/
theorem registerIntegerStage_errBound : (registerIntegerStage view Arith).errBound =
    (view.logRecords : ℝ≥0∞) / Fintype.card F128 + (Fintype.card F128 : ℝ≥0∞)⁻¹ :=
  rfl

/-- On a bridge view, true endpoints and class membership are the true inputs of
`Integer.Bridge.coverageProtocol`. -/
theorem RegisterView.ofBridge_pre_iff (bridge : BridgeView O)
    (values : Fin bridge.registration.endpointCount → F128) (d : O.Data) :
    ((RegisterView.ofBridge bridge).EndpointsHold values d ∧
      (RegisterView.ofBridge bridge).MembershipHolds d) ↔
      (values, d) ∈ coverageInputLanguage bridge :=
  Iff.rfl

/-- On a bridge view, true gathers are the true outputs of `Integer.Bridge.coverageProtocol`. -/
theorem RegisterView.ofBridge_gathers_iff (bridge : BridgeView O)
    (output : Integer.Bridge.CoverageOutput bridge.logRecords bridge.sourceCount
      bridge.registration.endpointCount) (d : O.Data) :
    (RegisterView.ofBridge bridge).GathersHold output d ↔
      (output, d) ∈ coverageOutputLanguage bridge :=
  Iff.rfl

/-- **True gathers give the summed gather claim**, the output claim of M registration. The
converse fails: with two sources, adding the same nonzero error to both gather values keeps the
sum in characteristic two. -/
theorem RegisterView.gatherSumHolds_of_gathersHold
    (output : Integer.Bridge.CoverageOutput view.logRecords view.sourceCount view.endpointCount)
    (hold : view.GathersHold output data) : view.GatherSumHolds output data :=
  Finset.sum_congr rfl fun source _ => hold source

end BinaryJoltQed.Piop.Stages.M
