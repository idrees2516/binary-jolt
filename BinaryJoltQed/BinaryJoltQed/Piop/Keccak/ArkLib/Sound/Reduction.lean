import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.Tail
import BinaryJoltQed.Piop.Keccak.Proofs.Chain

/-!
# Knowledge soundness of the Keccak GKR oracle reduction

The reduction draws the head challenges, receives the committed middle scalar, runs the layers
and the tail. This file composes the soundness of these parts into round-by-round soundness of
`keccakGkr` with the errors `keccakGkrRoundError`.

The state after the head challenges is the first layer claim together with the output opening.
If the output claim is false, either its segment part or its output part fails. A false segment
part makes the first layer claim false except for `(segLog + 5) / |F|` of head challenges. A false
output part makes the output opening fail except for `5 / |F|` of them.

The state after the committed scalar also asks that the scalar is the true middle value. The
layers carry this condition to the tail, whose middle rounds check it.

## Main results

* `keccakGkr_rbrSoundWith`: round-by-round soundness of `keccakGkr` under an output side.
* `keccakGkr_rbrSound`: round-by-round soundness of `keccakGkr`.
* `keccakGkr_segments_rbrSound`: the segment part alone, with no output table.
* `keccakGkr_knowledgeSound`: the statement `KeccakGkrKnowledgeSound`.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction OracleComp PFunctor FreeM Choreo
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (params : Params F)
  {shape : Shape} (output : OutputClaim shape F)

/-- The state after the head challenges: the first layer claim holds at the true middle value,
and the output opening meets the output side `outSide`. -/
def HeadHolds (outSide : OutputSide shape F) (head : HeadChallenges shape F) (d : KeccakTables) :
    Prop :=
  (firstClaim params output (middleValue params output d.start head) head).Holds
      (levelStates shape d.start 0) ∧
    outSide (outputOpening params output head) d

omit [CharP F 2] in
/-- **The head challenges.** If the output claim is false on the tables, the state after the
head challenges is true for at most a `(segLog + 10) / |F|` share of them. A false output claim
fails its segment check or its output check, and possibly both. The proof uses one failed check.
If the segment check fails, the segment part costs `(segLog + 5) / |F|`. Otherwise the output
check fails, and the output part costs `5 / |F|`. -/
theorem head_bound (htail : params.WordTailDefined) (d : KeccakTables)
    (hfalse : ¬ output.Holds params d.start d.outputs) :
    uniformProb Finset.univ (fun head => HeadHolds params output tableSide head d) ≤
      fieldShare F (shape.segLog + 10) := by
  rw [fieldShare_eq]
  by_cases hseg : output.SegmentsHold params d.start
  · have hout : ¬ output.OutputsMatch params d.outputs := fun h => hfalse ⟨hseg, h⟩
    have hprod := uniformProb_prod (s := (Finset.univ : Finset (Fin shape.segLog → F)))
      (t := (Finset.univ : Finset (Fin 5 → F)))
      (P := fun head : HeadChallenges shape F => OutputOpens params output head d)
      (fun _ => False) (a := 0) (b := 5 / (Fintype.card F : ℝ≥0∞)) (by simp [uniformProb])
      fun _ _ => output_opening_sound params htail output d.outputs hout
    rw [Finset.univ_product_univ, zero_add] at hprod
    refine (uniformProb_mono fun head h => h.2).trans (hprod.trans ?_)
    exact ENNReal.div_le_div_right (by exact_mod_cast (by omega : 5 ≤ shape.segLog + 10)) _
  · refine (uniformProb_mono fun head h => h.1).trans
      ((head_sound params output d.start hseg).trans ?_)
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _

variable [SampleableType F] [SampleableType params.productPoints]

/-- **Round-by-round soundness of the Keccak GKR under an output side.** Let `rel` be a relation
on output claims and tables, and `outSide` what the caller asks of the output opening. Suppose
that whenever `rel` fails, the first layer claim holds at the true middle value with the output
opening meeting `outSide` for at most a `(segLog + 10) / |F|` share of head challenges. Then from
a pair outside `rel`, the verifier accepts true boundary openings with an output opening that
meets `outSide` with the errors `keccakGkrRoundError` at its nodes.

The committed scalar costs nothing. Each layer is `keccakLayer_sound` and the tail is
`keccakTail_sound`. They compose along the loop over the layers as `rbrSoundness_repeatUp`
states. The layers and the tail carry the output side unchanged, so only the head bound depends
on it.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
theorem keccakGkr_rbrSoundWith (hcorrect : params.rmfe.Correct) (htail : params.WordTailDefined)
    (outSide : OutputSide shape F) (rel : Set (OutputClaim shape F × (keccakTables shape F).Data))
    (hhead : ∀ output d, (output, d) ∉ rel →
      uniformProb Finset.univ (fun head => HeadHolds params output outSide head d) ≤
        fieldShare F (shape.segLog + 10)) :
    (oracleVerifier (keccakGkr params shape)).rbrSoundnessUsing rel
      (outputLanguageWith outSide) ⟨uniformDraw (keccakGkrProtocolSpec params shape)⟩
      (keccakGkrRoundError params shape) := by
  refine sound_bind
    (relMid := fun output : OutputClaim shape F =>
      {x : HeadChallenges shape F × (keccakTables shape F).Data |
        HeadHolds params output outSide x.1 x.2})
    (fun output => ?_) (fun output => ?_)
  · exact sound_const (relMid := {x | (output, x.2) ∈ rel}) output (fun _ _ h => h)
      (drawChallenge_sound (S := OutputClaim shape F) (B := keccakTables shape F)
        (C := HeadChallenges shape F) (fun d => (output, d) ∈ rel)
        (fun head d => HeadHolds params output outSide head d) _
        fun d hd => hhead output d hd)
  refine sound_bind
    (relMid := fun head : HeadChallenges shape F =>
      {x : (Fin shape.middleCount → F) × (keccakTables shape F).Data |
        (firstClaim params output (committedScalar shape x.1) head).Holds
            (levelStates shape x.2.start 0) ∧
          tailSide params output head outSide (committedScalar shape x.1) x.2})
    (fun head => ?_) (fun head => ?_)
  · exact sound_const head (fun _ _ h => h)
      (sendValues_sound (S := HeadChallenges shape F) (B := keccakTables shape F) _ _
        (fun d => HeadHolds params output outSide head d)
        (fun c d => (firstClaim params output (committedScalar shape c) head).Holds
            (levelStates shape d.start 0) ∧
          tailSide params output head outSide (committedScalar shape c) d)
        (fun _ _ h => ⟨by rw [← h.2.1]; exact h.1, h.2.2⟩) _)
  refine Hosted.specializeSound
    (f := fun c => (⟨0, firstClaim params output (committedScalar shape c) head⟩ :
      LayerState shape F))
    (mid := fun c =>
      layerLanguage (tailSide params output head outSide (committedScalar shape c)) 0)
    (fun _ _ h => h) fun c => ?_
  exact rbrSoundness_repeatUp (T := fun _ => LayerState shape F)
    (B := fun _ => keccakTables shape F) (W := fun _ => Unit)
    (p := fun _ => layerProtocolSpec params shape) shape.depth _ _
    (fun i => layerLanguage (tailSide params output head outSide (committedScalar shape c)) i) _
    (fun k => keccakLayer_sound params hcorrect _ k output head)
    (keccakTail_sound params output head outSide htail (committedScalar shape c))

/-- **Round-by-round soundness of the Keccak GKR.** From an output claim that is false on the
tables, the verifier accepts true claims with the errors `keccakGkrRoundError` at its nodes.
The head bound is `head_bound`, and the rest is `keccakGkr_rbrSoundWith` at the output table.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
theorem keccakGkr_rbrSound (hcorrect : params.rmfe.Correct) (htail : params.WordTailDefined) :
    (oracleVerifier (keccakGkr params shape)).rbrSoundnessUsing (inputLanguage params shape)
      (outputLanguage shape F) ⟨uniformDraw (keccakGkrProtocolSpec params shape)⟩
      (keccakGkrRoundError params shape) :=
  keccakGkr_rbrSoundWith params hcorrect htail tableSide _
    fun output d hd => head_bound params output htail d hd

/-- **The segment part of the Keccak GKR is sound on its own.** If the segment part of the output
claim fails on the starts (`OutputClaim.SegmentsHold`), the verifier accepts true boundary
openings with the errors `keccakGkrRoundError` at its nodes, whatever the output table holds.

This is what binds the output lanes that no caller reads. The verifier binds all 25 claimed lanes
to the permutation of the committed starts through the segment part alone; the output opening
only connects the lanes to a caller's output table. The Keccak link reads that opening only at
the written lanes of a short record
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:137`).
`crates/binary-jolt-keccak-gkr/src/claims.rs:22-29` (`Claims`) -/
theorem keccakGkr_segments_rbrSound (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) :
    (oracleVerifier (keccakGkr params shape)).rbrSoundnessUsing
      {x | x.1.SegmentsHold params x.2.start} (outputLanguageWith fun _ _ => True)
      ⟨uniformDraw (keccakGkrProtocolSpec params shape)⟩ (keccakGkrRoundError params shape) := by
  refine keccakGkr_rbrSoundWith params hcorrect htail _ _ fun output d hd => ?_
  rw [fieldShare_eq]
  refine (uniformProb_mono fun head h => h.1).trans
    ((head_sound params output d.start hd).trans ?_)
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _

omit [Fintype F] [DecidableEq F] [CharP F 2] [SampleableType F]
  [SampleableType params.productPoints] in
/-- **Knowledge soundness of the Keccak GKR.** The statement `KeccakGkrKnowledgeSound` holds.
Knowledge soundness with the trivial witness follows from round-by-round soundness, as
`rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing` states. -/
theorem keccakGkr_knowledgeSound : KeccakGkrKnowledgeSound := by
  intro F _ _ _ _ _ params shape _ hcorrect htail
  exact Interactive.Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (keccakGkr_rbrSound params hcorrect htail)

end BinaryJoltQed.Piop.Keccak
