import BinaryJoltQed.Piop.Keccak.Chains.Stream
import BinaryJoltQed.Piop.Keccak.ArkLib.LayerVerifier
import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.Layer
import BinaryJoltQed.Piop.Keccak.ArkLib.Complete.Layer

/-!
# The lone form of a Keccak GKR layer

The lone form `layerAlone` of layer `k` is secure from `streamLanguage k` to
`streamLanguage (k + 1)`, under any side condition on the tables. Its verifier is that of
`keccakLayer` (`oracleVerifier_layerAlone`), so it has the same errors `layerRoundError`.

## Main statements

* `layerAlone_complete`: the honest prover of the claim makes the layer accept.
* `layerAlone_sound`: round-by-round soundness with the errors `layerRoundError`.
* `oracleVerifier_layerAlone`: the lone form has the verifier of `keccakLayer`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal
open Interactive Interaction OracleComp Choreo
open BinaryJoltQed.Piop.Hosted BinaryJoltQed.Piop.Chains BinaryJoltQed.Verifier.Transcript

variable {shape : Shape} (params : Params F128) (k : Fin shape.depth)

/-- The claim before layer `k` under a side condition is the language of the merged soundness
proof. -/
theorem restrict_streamLanguage (extra : KeccakTables → Prop) (i : ℕ) :
    restrict (streamLanguage shape i) extra = layerLanguage extra i :=
  rfl

variable (hcorrect : params.rmfe.Correct)

include hcorrect in
/-- **The honest prover of a true claim makes layer `k` accept** for every challenge. The next
claim holds at level `k + 1`. -/
theorem stepProver_spec (claim : Claim shape F128) (tables : KeccakTables)
    (h : claim.Holds (levelStates shape tables.start k)) (challenges : LayerChallenges shape F128) :
    ∃ next, verifyLayer params k claim
        ((stepProver params k claim tables).messages challenges) challenges = some next ∧
      next.Holds (levelStates shape tables.start (k.val + 1)) := by
  exact honestLayerProver_complete params hcorrect k claim
    (levelStates shape tables.start (k.val + 1))
    (by rw [levelStates_succ shape tables.start k.isLt]; exact h) challenges

section Goals

variable (extra : KeccakTables → Prop) (state : LayerState shape F128)

/-- The goal after the position rounds of the lone form, at the local point and its value. The
terminal check passes, and every `β` gives a claim at level `k + 1`. -/
def AlonePositionGood (s : F128) (pack : Fin shape.yVars → F128) (d : KeccakTables)
    (localPoint : Fin localVars → F128) (value : F128) : Prop :=
  layerTerm state.claim.weights (∑ i, instanceWeights params.rmfe s i)
      ((stepProver params k state.claim d).terminals s pack localPoint) localPoint = value ∧
  ∀ beta, ((⟨Function.update state.layers k (s, pack, localPoint, beta),
      nextClaim (instanceWeights params.rmfe s) pack localPoint beta
        ((stepProver params k state.claim d).terminals s pack localPoint)⟩ :
      LayerState shape F128), d) ∈ restrict (streamLanguage shape (k.val + 1)) extra

/-- The goal after the pack and segment rounds of the lone form. -/
def AlonePackGood (s : F128) (d : KeccakTables) (pack : Fin shape.yVars → F128) (value : F128) :
    Prop :=
  ∀ localPoint : Fin localVars → F128, AlonePositionGood params k extra state s pack d localPoint
    (foldRounds (fun j current => cubicRound
      ((stepProver params k state.claim d).positionRound s pack j (prefixOf localPoint j.val))
        (localPoint j) current) value)

/-- The goal after the opening of the lone form, at the product and the product point. -/
def AloneOpenGood (d : KeccakTables) (product : Fin params.rmfe.productBits → F128) (s : F128) :
    Prop :=
  ∀ pack : Fin shape.yVars → F128, AlonePackGood params k extra state s d pack
    (foldRounds (fun j current => eqRound (state.claim.point j)
      ((stepProver params k state.claim d).packRound s j (prefixOf pack j.val))
        (pack j) current) (polyEval product s))

include hcorrect in
/-- From a true claim, the honest product passes the check and leads to `AloneOpenGood`. -/
theorem aloneGoal_open (d : KeccakTables)
    (hin : (state, d) ∈ restrict (streamLanguage shape k) extra) :
    checkProduct params.rmfe k state.claim (stepProver params k state.claim d).product ∧
      ∀ s, AloneOpenGood params k extra state d (stepProver params k state.claim d).product s := by
  refine ⟨?_, fun s pack localPoint => ⟨?_, fun beta => ?_⟩⟩
  · obtain ⟨next, hnext, -⟩ := stepProver_spec params k hcorrect state.claim d hin.1 (0, 0, 0, 0)
    exact (verifyLayer_some params hnext).1
  · obtain ⟨next, hnext, -⟩ :=
      stepProver_spec params k hcorrect state.claim d hin.1 (s, pack, localPoint, 0)
    exact (verifyLayer_some params hnext).2.1
  · obtain ⟨next, hnext, hholds⟩ :=
      stepProver_spec params k hcorrect state.claim d hin.1 (s, pack, localPoint, beta)
    rw [(verifyLayer_some params hnext).2.2] at hholds
    exact ⟨hholds, hin.2⟩

end Goals

include hcorrect in
/-- **The lone form is complete.** From a claim that holds at level `k`, the honest prover makes
the layer accept, and the next claim holds at level `k + 1`. The side condition is kept. -/
theorem layerAlone_complete (extra : KeccakTables → Prop) :
    PerfectlyComplete (layerAlone params k) {x | x.1 ∈ restrict (streamLanguage shape k) extra}
      {y | y.1 ∈ restrict (streamLanguage shape (k.val + 1)) extra} := by
  refine complete_bind
    (relMid := fun state : LayerState shape F128 =>
      {x | AloneOpenGood params k extra state x.1.2 x.1.1.1 x.1.1.2})
    (fun state => ?_) (fun state => ?_)
  · refine complete_fix state (fun _ hx => hx.1) (openLayer_complete params k state.claim _
      (fun d product s => AloneOpenGood params k extra state d product s) ?_)
    rintro ⟨⟨a, d⟩, w⟩ ⟨ha, hin⟩
    obtain rfl : a = state := ha
    have h := aloneGoal_open params k hcorrect extra a d hin
    exact ⟨h.1, fun s => h.2 s⟩
  refine complete_bind
    (relMid := fun opened : (Fin params.rmfe.productBits → F128) × params.productPoints =>
      {x : (((Fin shape.yVars → F128) × F128) × (keccakTables shape F128).Data) × Unit |
        AlonePackGood params k extra state opened.2 x.1.2 x.1.1.1 x.1.1.2})
    (fun opened => ?_) (fun opened => ?_)
  · refine complete_const _ ?_ (sumcheckRounds_complete (B := keccakTables shape F128) _ _
      (AlonePackGood params k extra state opened.2))
    rintro a d ⟨ha, hgood⟩
    obtain rfl : a = opened := ha
    exact hgood
  refine complete_bind
    (relMid := fun pack : (Fin shape.yVars → F128) × F128 =>
      {x : (((Fin localVars → F128) × F128) × (keccakTables shape F128).Data) × Unit |
        AlonePositionGood params k extra state opened.2 pack.1 x.1.2 x.1.1.1 x.1.1.2})
    (fun pack => ?_) (fun pack => ?_)
  · refine complete_const _ ?_ (sumcheckRounds_complete (B := keccakTables shape F128) _ _
      (AlonePositionGood params k extra state opened.2 pack.1))
    rintro a d ⟨ha, hgood⟩
    obtain rfl : a = pack := ha
    exact hgood
  refine complete_diag fun positions => complete_fix positions (fun _ hx => hx.1)
    (closeLayer_complete params k state _ _ _ _ _
      (fun d next => (next, d) ∈ restrict (streamLanguage shape (k.val + 1)) extra) ?_)
  rintro ⟨⟨a, d⟩, w⟩ ⟨ha, hgood⟩
  obtain rfl : a = positions := ha
  exact hgood

/-- **The lone form has the verifier of `keccakLayer`.** Both are `keccakLayerWith` at layer `k`,
with different honest provers, and the verifier does not read the prover.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383` (`advance_layer`) -/
theorem oracleVerifier_layerAlone (output : OutputClaim shape F128)
    (head : HeadChallenges shape F128) :
    oracleVerifier (layerAlone params k) = oracleVerifier (keccakLayer params output head k) :=
  oracleVerifier_keccakLayerWith params k _ _

variable [SampleableType params.productPoints]

include hcorrect in
/-- **The lone form is round-by-round sound** with the errors `layerRoundError`, from a claim at
level `k` to a claim at level `k + 1`, under any side condition. It is `keccakLayerWith_sound`
for the honest prover `stepProver`. -/
theorem layerAlone_sound (extra : KeccakTables → Prop) :
    (oracleVerifier (layerAlone params k)).rbrSoundnessUsing
      (restrict (streamLanguage shape k) extra) (restrict (streamLanguage shape (k.val + 1)) extra)
      ⟨uniformDraw (layerProtocolSpec params shape)⟩ (layerRoundError params shape) := by
  rw [restrict_streamLanguage, restrict_streamLanguage]
  exact keccakLayerWith_sound params hcorrect extra k _

end BinaryJoltQed.Piop.Keccak
