import BinaryJoltQed.Piop.Hosted.Proofs.Statements
import BinaryJoltQed.Piop.Memory.Fold.Proofs
import BinaryJoltQed.Piop.Memory.Image.Defs.Protocol

/-!
# Security of the image batch

The image reduction is the host batch of one native claim followed by the column draw. The host
batch is complete and sound by `Hosted.hostSecure`, once the terminal term is the summand at
every point (`imageTermsAgree`). The column draw is complete, and sound with error $1/q$: a false
column value changes one partial claim affinely in the last column coordinate $\rho_7$
(`Fold.columnPartials_agree_le`).

## Main statements

* `imageReduction_secure`: completeness and soundness of `imageReduction` in the composable
  form of `Hosted.Secure`.
* `imageReduction_complete`, `imageReduction_round_by_round_sound`,
  `imageReduction_knowledge_sound`: the ArkLib statements.

The batch with the prover's claim first is in `Image.Proofs.Batch`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Image

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor MvPolynomial Hosted
open BinaryJoltQed.Verifier.Transcript

variable {O : OracleBundle} {shape : ImageShape}

/-! ### The terminal term -/

/-- **The terminal term is the summand.** At every point, with the true column values, the
verifier's terminal value `imageTerm` is the image summand at that point. Without hosted members,
this is the premise `Hosted.TermsAgree` of the host batch. -/
theorem imageTermsAgree (view : ImageView O shape) (point : ImagePoint shape) :
    TermsAgree (imageNative view point) noMembers := by
  refine ⟨fun data (u : Fin (2 + shape.rowBits) → F128) _ => ?_, fun member => member.elim0⟩
  show imageTerm shape point u (imageColumnValues view data (rowPoint u)) =
    MvPolynomial.eval u (imageSummand view point data)
  rw [imageSummand, MvPolynomial.eval_mul, MvPolynomial.eval_sum, imageTerm]
  congr 1
  refine Finset.sum_congr rfl fun lane _ => ?_
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_rename,
    MvPolynomial.eval_rename, MvPolynomial.eval_C]
  rfl

/-! ### The column draw -/

/-- **The column draw is complete.** From a true host output (true column values and no
residual), the column draw accepts, and its output reports the true column values. -/
theorem columnStep_complete (view : ImageView O shape) (input : ImagePoint shape × F128) :
    Choreo.PerfectlyComplete (columnStep (O := O) shape input)
      {pair | pair.1 ∈ hostOutputLanguage (imageNative view input.1) noMembers}
      {pair | pair.1 ∈ imageHonestOutput view} := by
  rintro ⟨host, data⟩ w ⟨hColumns, -, hResidual⟩ obs hObs
  have hNone : host.2.2.2.2 = none := hResidual
  simp only [Choreo.jointRun, columnStep, Choreo.withInputOracles] at hObs
  rw [Choreo.jointRunAux_challenge] at hObs
  simp only [Choreo.jointRunAux_finish, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_check,
    Choreo.VerifierComp.eval_monadPure] at hObs
  obtain ⟨_, ⟨draw, -, rfl⟩, rfl⟩ := hObs
  dsimp only [OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply]
  simp only [hNone, Option.isNone_none, decide_true]
  exact ⟨rfl, hColumns⟩

/-- **The column draw is sound.** From a false host output, the verifier accepts with true
partial claims only if the column point is bad, with probability at most $1/q$. -/
theorem columnStep_sound (view : ImageView O shape) (input : ImagePoint shape × F128) :
    (Choreo.oracleVerifier (columnStep (O := O) shape input)).rbrSoundnessUsing
      (hostOutputLanguage (imageNative view input.1) noMembers) (imagePartialOutput view)
      ⟨Choreo.uniformDraw columnProtocolSpec⟩ fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨host, data⟩ hfalse => ?_
  let good (columnPoint : Fin 8 → F128) : Prop :=
    host.2.2.2.2.isNone = true ∧ Fold.columnPartials host.2.2.1 (columnPoint 7) =
      Fold.columnPartials
        (imageColumnValues view data (rowPoint (tailPoint (2 + shape.rowBits) host.1)))
        (columnPoint 7)
  refine .oracleChallenge good (fun _ => ?_) fun ρ => .done fun hbad hacc => hbad ?_
  · change Pr{let ρ ← $ᵗ (Fin 8 → F128)}[good ρ] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹
    by_cases hNone : host.2.2.2.2.isNone = true
    · have hColumns : host.2.2.1 ≠
          imageColumnValues view data (rowPoint (tailPoint (2 + shape.rowBits) host.1)) :=
        fun hEq => hfalse ⟨hEq, fun member => member.elim0, Option.isNone_iff_eq_none.mp hNone⟩
      exact (prEvent_mono _ _ _ fun _ hρ => hρ.2).trans
        (Fold.columnPartials_agree_le _ _ hColumns)
    · exact (prEvent_eq_zero_of_forall_not _ _ fun _ hρ => hNone hρ.1).trans_le bot_le
  · rw [Choreo.oracleVerifier_validAcceptance_iff] at hacc
    exact ⟨of_decide_eq_true (hacc.1 _ (.head _)), hacc.2⟩

/-! ### The image reduction -/

/-- For a fixed input point and claim, the host batch on that claim followed by the column draw
is complete and sound from the true host claims. -/
private theorem claimStep_secure (view : ImageView O shape) (input : ImagePoint shape × F128) :
    Secure (deferralCount ([] : List MemberShape) ≤ 1)
      (fun claims => (hostProtocol (imageNative view input.1) noMembers claims).bind
        (columnStep shape input))
      (hostInputLanguage (imageNative view input.1) noMembers) (imageHonestOutput view)
      (imagePartialOutput view) (imageRoundError shape) :=
  (hostSecure (imageNative view input.1) noMembers (imageTermsAgree view input.1)).bind
    ⟨fun _ => columnStep_complete view input, columnStep_sound view input⟩

/-- The host claims built from the image claim are true exactly when the image claim is true. -/
private theorem claimInput_iff (view : ImageView O shape) (input : ImagePoint shape × F128)
    (data : O.Data) :
    ((fun _ => input.2 : Fin ((imageNativeShape shape).claimCount +
        ([] : List MemberShape).length) → F128), data) ∈
        hostInputLanguage (imageNative view input.1) noMembers ↔
      (input, data) ∈ imageClaimLanguage view :=
  ⟨fun h => h.1 ⟨0, Nat.zero_lt_one⟩, fun h => ⟨fun _ => h, fun member => member.elim0⟩⟩

/-- **The image reduction is complete and sound**, in the composable form of `Hosted.Secure`:
* completeness: from a true claim, the honest prover makes the verifier accept, and the reported
  column values are the true values at the row point (`imageHonestOutput`);
* soundness: from a false claim, the verifier accepts with true partial claims
  (`imagePartialOutput`) only after a bad challenge, with the errors of `imageRoundError`.

The side condition `deferralCount [] ≤ 1` of the host batch holds, since there is no member. -/
theorem imageReduction_secure (view : ImageView O shape) :
    Secure (deferralCount ([] : List MemberShape) ≤ 1) (imageReduction view)
      (imageClaimLanguage view) (imageHonestOutput view) (imagePartialOutput view)
      (imageRoundError shape) := by
  have h := Secure.specialize
    (s := fun (input : ImagePoint shape × F128) claims =>
      (hostProtocol (imageNative view input.1) noMembers claims).bind (columnStep shape input))
    (fun input _ => input.2) (claimInput_iff view) (claimStep_secure view)
  exact h

/-- **Completeness with error 0.** For every image table and challenge oracle, ArkLib's oracle
reduction of `imageReduction` is complete with error 0 from the true claims
(`imageClaimLanguage`) to the honest outputs (`imageHonestOutput`). -/
theorem imageReduction_complete (view : ImageView O shape)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (imageProtocolSpec shape))) :
    (Choreo.oracleReduction (imageReduction view)).completeness oracle
      {pair | pair.1 ∈ imageClaimLanguage view} {pair | pair.1 ∈ imageHonestOutput view} 0 :=
  ((imageReduction_secure view).complete (by decide)).completeness oracle

/-- **Round-by-round soundness.** The verifier of `imageReduction` with uniform challenges is
round-by-round sound from the true claims to the true partial claims, with the error of each
challenge given by `imageRoundError`: $1/q$ for the batching coefficient, $2/q$ for each of the
$m$ rounds and $1/q$ for the column point. -/
theorem imageReduction_round_by_round_sound (view : ImageView O shape) :
    (Choreo.oracleVerifier (imageReduction view)).rbrSoundness (imageClaimLanguage view)
      (imagePartialOutput view) (imageRoundError shape) :=
  (imageReduction_secure view).sound

/-- **Round-by-round knowledge soundness**, with the errors of
`imageReduction_round_by_round_sound`. The auxiliary witness is empty (`Unit`): the image table is
attached as oracle data, so nothing is left to extract. -/
theorem imageReduction_knowledge_sound (view : ImageView O shape) :
    (Choreo.oracleVerifier (imageReduction view)).rbrKnowledgeSoundness
      (fun input (_ : Unit) => input ∈ imageClaimLanguage view)
      (fun _ _ output (_ : Unit) => output ∈ imagePartialOutput view) (imageRoundError shape) :=
  Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (imageReduction_round_by_round_sound view)

end BinaryJoltQed.Piop.Memory.Image
