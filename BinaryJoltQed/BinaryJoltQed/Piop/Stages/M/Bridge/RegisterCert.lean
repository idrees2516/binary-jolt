import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Coverage
import BinaryJoltQed.Piop.Stages.SheetFoldCert
import BinaryJoltQed.Piop.Stages.Keeps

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
* `registerIntegerStage_cert`, `registerIntegerStage_errBound`: M registration, with each
  endpoint's weight read from its claim, is certified with error $m/q + 1/q$.
* `registerIntegerStage_keeps`: M registration passes on its input.
* `eval_registerInteger`: M registration checks nothing and outputs the gathers of the endpoint
  claims and the membership claims.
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

variable {O : OracleBundle} (view : RegisterView O) (data : O.Data)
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

/-- From true endpoint claims and class membership, every registered claim holds at every
point, at the weights read from the claims. -/
private lemma membershipDraw_complete (claims : Fin view.endpointCount → RegisteredClaim)
    (d : O.Data) (τ : Fin view.logRecords → F128)
    (pre : view.ClaimsTrue claims d ∧ view.MembershipHolds d) :
    (view.withClaims claims).ClaimsHold d (claimValues claims) τ :=
  (view.withClaims claims).claimsHold_of_endpoints_of_membership d _ τ pre.1
    ((view.withClaims_membershipHolds claims d).mpr pre.2)

/-- From a false endpoint claim or a failed membership, the registered claims all hold at a
uniform point with probability at most $m/q$. -/
private lemma membershipDraw_sound (claims : Fin view.endpointCount → RegisteredClaim)
    (d : O.Data) (bad : ¬ (view.ClaimsTrue claims d ∧ view.MembershipHolds d)) :
    Pr{let τ ← $ᵗ (Fin view.logRecords → F128)}[
      (view.withClaims claims).ClaimsHold d (claimValues claims) τ] ≤
      (view.logRecords : ℝ≥0∞) / Fintype.card F128 :=
  (prEvent_mono _ _ _ fun τ h =>
    ((view.withClaims claims).claimsHold_iff_claimError_eq_zero d _ τ).mp h).trans
    ((view.withClaims claims).prob_claimError_eq_zero_le d _ fun h =>
      bad ⟨h.1, (view.withClaims_membershipHolds claims d).mp h.2⟩)

variable {I : Type} (claimsOf : I → Fin view.endpointCount → RegisteredClaim)

/-- **The membership draw is certified** with error $m/q$. From true endpoint claims and class
membership, every registered claim holds at every point $\tau$, at the weights read from the
claims. From a false endpoint claim or a failed membership, the registered claims all hold at a
uniform $\tau$ with probability at most $m/q$: the claims and their weights are fixed before
$\tau$. -/
theorem membershipDrawStage_cert : (membershipDrawStage view claimsOf).Cert :=
  drawStage_cert (fun x d τ pre => membershipDraw_complete view (claimsOf x) d τ pre)
    fun x d bad => membershipDraw_sound view (claimsOf x) d bad

/-- **The gather draw is certified** with error $1/q$. True registered claims give a true summed
gather claim at every coefficient vector. From a false registered claim, the summed claim is true
at uniform coefficients with probability at most $1/q$. -/
theorem gatherCombineStage_cert : (gatherCombineStage view claimsOf).Cert :=
  drawMapStage_cert (fun y d c pre =>
      gatherSumHolds_of_claims (view.withClaims (claimsOf y.claims)) d _ y.value pre c)
    fun y d bad => gatherSumHolds_prob_le (view.withClaims (claimsOf y.claims)) d _ y.value bad

/-- **M registration is certified**: from true endpoint claims and class membership every honest
run accepts with a true summed gather claim at the claims' weights; from false input claims an
accepting run ends with a true summed gather claim only through a bad membership point or bad
gather coefficients. -/
theorem registerIntegerStage_cert : (registerIntegerStage view claimsOf).Cert :=
  (membershipDrawStage_cert view claimsOf).seq (gatherCombineStage_cert view claimsOf)
    fun _ _ => Iff.rfl

/-- **The error of M registration** is $m/q + 1/q$, as with weights fixed in advance: the weights
are read from claims fixed before both draws, so the discrepancy of an endpoint claim does not
depend on $\tau$ or on the coefficients. -/
theorem registerIntegerStage_errBound : (registerIntegerStage view claimsOf).errBound =
    (view.logRecords : ℝ≥0∞) / Fintype.card F128 + (Fintype.card F128 : ℝ≥0∞)⁻¹ :=
  rfl

/-- **M registration passes on its input**: the output's `input` is the input. -/
theorem registerIntegerStage_keeps :
    (registerIntegerStage view claimsOf).Keeps id Registered.input :=
  (drawStage_keeps id).seq (fun _ _ tr => by obtain ⟨c, ⟨⟩⟩ := tr; rfl) fun _ => rfl

/-- **The checks of M registration.** On an input `x` with endpoint claims `claimsOf x`, the
membership point $\tau$ and the gather coefficients $c$, the verifier makes no check and outputs
`x`, $\tau$, $c$ and, for each source $j$, the gather value
$$G_j = \sum_{e \to j} c_e\,v_e,$$
the sum over the registered claims $e$ of source $j$ (`gatherValue`): the endpoint claims with
their values $v_e$, then the `Advice` and `Imm` membership claims with the values that $\tau$
determines (`registeredValue`). It keeps the committed data.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:86-134` (`RegisteredCoverage::register`)
and `crates/binary-jolt-verifier/src/bitz/bridge/verify.rs:69-90` (`combine_gathers`) -/
theorem eval_registerInteger (x : I) (d : O.Data) (τ : Fin view.logRecords → F128)
    (c : Fin (view.endpointCount + 2) → F128) :
    ((registerIntegerStage view claimsOf).script x).eval d
        (registerIntegerTranscript view claimsOf τ c) =
      ([], ⟨x, τ, c, gatherValue (view.withClaims (claimsOf x)).registration view.live τ c
        (claimValues (claimsOf x))⟩, d) := by
  erw [Stage.eval_seq]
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
