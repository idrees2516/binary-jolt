import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.Layer
import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.Quadratic

/-!
# Round-by-round soundness of the tail of the Keccak GKR

The tail turns the claim after the last layer into openings of the boundary table. It runs the
middle slot rounds, sends the middle word, runs the four low rounds and the slot rounds, and
closes with the 64 bit slices and the challenge `ρ`.

The state after each move is the claim of the old soundness proof at that point. Each state
also asks that the output opening meets the caller's output side (`OutputSide`): for the
reduction itself, that it holds on the output table. The head challenges fixed that opening
before the layers, and the tail outputs it unchanged.

## Main results

* `sendMiddleWord_sound`: a passing middle check makes the middle rounds' claim true.
* `closeTail_sound`: the slices and `ρ`, with error `6 / |F|`.
* `keccakTail_sound`: the whole tail, with the errors `tailRoundError`.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction OracleComp PFunctor FreeM Choreo
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (params : Params F)
  {shape : Shape} (output : OutputClaim shape F) (head : HeadChallenges shape F)

/-- The output opening that the reduction returns: the claimed lanes weighed at the head lane
point, as a word claim at the instance point
(`crates/binary-jolt-keccak-gkr/src/claims.rs::output_claim`). -/
def outputOpening : Opening F (shape.nLog + 5 + 6) :=
  wordClaim params.wordBasis (Fin.append output.point head.2)
    (∑ lane : Fin 25, eqAt head.2 lane.val * output.lanes lane)

/-- The output opening at the head lane point holds on the table of outputs. -/
def OutputOpens (d : KeccakTables) : Prop :=
  (outputOpening params output head).Holds (outputTable shape.nLog d.outputs)

/-- What a caller asks of the output opening on the tables. The reduction asks the opening to hold
on the output table (`OutputOpens`). A caller that reads only part of the output, as the Keccak
link reads only the written lanes of a short record
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:137`), asks less. -/
abbrev OutputSide (shape : Shape) (F : Type) [Field F] : Type :=
  Opening F (shape.nLog + 5 + 6) → KeccakTables → Prop

/-- The output language under the output side `outSide`: the boundary openings hold, and the
output opening meets `outSide`. With `outSide` the output table's opening it is `outputLanguage`
(`outputLanguage_eq_with`). -/
def outputLanguageWith (outSide : OutputSide shape F) :
    Set (Claims shape F × (keccakTables shape F).Data) :=
  {x | x.1.BoundaryHolds x.2.start ∧ outSide x.1.output x.2}

/-- The reduction's own output side: the output opening holds on the output table. -/
def tableSide : OutputSide shape F :=
  fun o d => o.Holds (outputTable shape.nLog d.outputs)

omit [Fintype F] [DecidableEq F] [CharP F 2] in
/-- The reduction's own output language asks the output opening to hold on the output table. -/
theorem outputLanguage_eq_with : outputLanguage shape F = outputLanguageWith tableSide :=
  rfl

variable (outSide : OutputSide shape F)

/-- The side condition of the layers: the committed scalar is the true middle value, and the
output opening meets `outSide`. -/
def tailSide (committed : F) (d : KeccakTables) : Prop :=
  committed = middleValue params output d.start head ∧ outSide (outputOpening params output head) d

/-- The middle opening, when there is one, holds on the boundary table. -/
def MiddleOpens (middleSlot : Fin shape.middleRoundCount → F)
    (words : Fin shape.middleCount → F) (d : KeccakTables) : Prop :=
  ∀ o ∈ middleOpening params output middleSlot words, o.Holds (boundaryTable shape d.start)

/-- The summand of the middle rounds. It is zero when there is a single segment. -/
noncomputable def middleSummand (d : KeccakTables) (middleSlot : Fin shape.middleRoundCount → F) :
    F :=
  if 1 < shape.segments then
    middleTarget params output head d.start (middleSlotPoint middleSlot)
  else 0

omit [Fintype F] [DecidableEq F] [CharP F 2] in
/-- The middle summand has degree at most two in each variable, and its Boolean sum is the
middle value. -/
theorem middle_facts (d : KeccakTables) :
    TailQuadratic (middleSummand params output head d) ∧
      ∑ i : Fin (2 ^ shape.middleRoundCount),
          middleSummand params output head d (bitPoint F shape.middleRoundCount i.val) =
        middleValue params output d.start head := by
  by_cases h : 1 < shape.segments
  · have e : middleSummand params output head d = fun m => middleTarget params output head
        d.start (fun i => m ⟨i.val, by simp [Shape.middleRoundCount, h]⟩) := by
      funext m
      simp only [middleSummand, ite_eq_left h]
      congr 1
      funext i
      exact dite_eq_left h
    rw [e]
    exact middle_quad params output head d.start h
  · have hz : middleValue params output d.start head = 0 := by
      have : IsEmpty (Fin (shape.segments - 1)) := ⟨fun i => absurd i.isLt (by omega)⟩
      simp [middleValue]
    refine ⟨fun _ _ => ⟨0, 0, 0, fun _ => by simp [middleSummand, h]⟩, ?_⟩
    simp [middleSummand, h, hz]

omit [Fintype F] [DecidableEq F] [CharP F 2] in
/-- A passing middle check with a true middle opening makes the claim after the middle rounds
true. -/
theorem middle_word (htail : params.WordTailDefined) (d : KeccakTables)
    (m : Fin shape.middleRoundCount → F) (value : F) (words : Fin shape.middleCount → F)
    (hcheck : middleExpected head m words = value) (hopen : MiddleOpens params output m words d) :
    QuadHolds (middleSummand params output head d) shape.middleRoundCount m value := by
  rw [quadHolds_end, ← hcheck]
  by_cases h : 1 < shape.segments
  · have hw := (boundary_word params htail d.start output.point (middleSlotPoint m)
      (committedScalar shape words)).mp (hopen _ (by simp [middleOpening, h]))
    simp only [middleExpected, middleSummand, ite_eq_left h, middleTarget, slotWeight, middleTable]
    rw [hw]
  · simp [middleExpected, middleSummand, h]

variable [SampleableType F]

omit [Fintype F] [CharP F 2] [SampleableType F] in
/-- **The middle word.** Let `P` be a side condition on the tables. If the claim after the
middle rounds is false, no word passes the middle check with a true middle opening. The step
has no challenge, so its error is zero. -/
theorem sendMiddleWord_sound {S : Type} (htail : params.WordTailDefined)
    (P : KeccakTables → Prop) (m : Fin shape.middleRoundCount → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin shape.middleCount → F) :
    (oracleVerifier (sendMiddleWord (S := S) head m value honest)).rbrSoundnessUsing
      {x | QuadHolds (middleSummand params output head x.2) shape.middleRoundCount m value ∧
        P x.2}
      {x | MiddleOpens params output m x.1 x.2 ∧ P x.2}
      ⟨uniformDraw (middleWordProtocolSpec shape F)⟩ (fun _ => 0) := by
  rw [← funext (combineDraw_eq_const 0 (valuesProtocolSpec F shape.middleCount)
    (fun _ => OracleProtocolSpec.done) (fun _ => 0) (fun _ _ => 0) (fun _ => rfl)
    fun _ _ => rfl)]
  refine sound_bind
    (relMid := fun _ => {x : (Fin shape.middleCount → F) × (keccakTables shape F).Data |
      middleExpected head m x.1 = value ∧ (MiddleOpens params output m x.1 x.2 ∧ P x.2)})
    (fun x => sound_const x (fun _ _ h => h) (sendValues_sound shape.middleCount honest
      (fun d => QuadHolds (middleSummand params output head d) shape.middleRoundCount m value ∧ P d)
      (fun words d => middleExpected head m words = value ∧
        (MiddleOpens params output m words d ∧ P d))
      (fun words d h => ⟨middle_word params output head htail d m value words h.1 h.2.1, h.2.2⟩)
      _)) fun _ => ?_
  exact RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨_, _⟩ hx =>
    .done fun _ acc =>
      hx ⟨of_decide_eq_true (accepted_checks acc _ (List.mem_singleton_self _)), accepted_mem acc⟩

/-- The event after `ρ` in the close of the tail: the input check passes, the input opening
holds, and the middle and output openings hold. -/
abbrev CloseEvent (claim : Claim shape F)
    (middle : Option (Opening F (shape.nLog + shape.slotLog + 6)))
    (low : Fin 4 → F) (slot : Fin shape.slotLog → F) (value : F) (d : KeccakTables)
    (slices : Fin 64 → F) (rho : Fin 6 → F) : Prop :=
  muAt claim.mu low * slotSegment (segmentPoint claim.point) slot 0 shape.segments *
      atSlices claim.weights (slotLane slot) slices = value ∧
    (⟨Fin.append (Fin.append (joinInstance low (packPoint claim.point)) slot) rho,
        ∑ z : Fin 64, eqAt rho z.val * slices z⟩ : Opening F (shape.nLog + shape.slotLog + 6)).Holds
      (boundaryTable shape d.start) ∧
    ((∀ o ∈ middle, o.Holds (boundaryTable shape d.start)) ∧
      outSide (outputOpening params output head) d)

omit [CharP F 2] [SampleableType F] in
/-- From a false slot claim, a passing input check makes the input opening hold for at most a
`6 / |F|` share of `ρ`. The slices must differ from the true ones, and two distinct slice
vectors agree at `ρ` for at most six coordinates' worth of roots. -/
theorem closeTail_bound (claim : Claim shape F)
    (middle : Option (Opening F (shape.nLog + shape.slotLog + 6))) (low : Fin 4 → F)
    (slot : Fin shape.slotLog → F) (value : F) (d : KeccakTables)
    (hx : ¬ (QuadHolds (inputTarget claim d.start low) shape.slotLog slot value ∧
      ((∀ o ∈ middle, o.Holds (boundaryTable shape d.start)) ∧
        outSide (outputOpening params output head) d)))
    (slices : Fin 64 → F) :
    uniformProb Finset.univ
        (CloseEvent params output head outSide claim middle low slot value d slices) ≤
      fieldShare F 6 := by
  by_cases hs : (∀ o ∈ middle, o.Holds (boundaryTable shape d.start)) ∧
      outSide (outputOpening params output head) d
  swap
  · exact uniformProb_le_of_forall_not (fun _ h => hs h.2.2) _
  by_cases hc : muAt claim.mu low * slotSegment (segmentPoint claim.point) slot 0 shape.segments *
      atSlices claim.weights (slotLane slot) slices = value
  swap
  · exact uniformProb_le_of_forall_not (fun _ h => hc h.1) _
  have hne :
      slices ≠ boundarySlice shape d.start (joinInstance low (packPoint claim.point)) slot := by
    intro he
    refine hx ⟨(quadHolds_end _ _ _).mpr ?_, hs⟩
    rw [inputTarget_eq, ← he]
    exact hc.symm
  refine (uniformProb_mono fun rho h => ?_).trans
    ((eqAt_collision (n := 6) (by norm_num) _ _ hne).trans_eq (fieldShare_eq 6).symm)
  have hin := h.2.1
  simp only [Opening.Holds] at hin
  rw [boundary_eval] at hin
  exact hin

omit [CharP F 2] in
/-- **The close of the tail.** If the claim after the slot rounds is false, the output claims
all hold for at most a `6 / |F|` share of `ρ`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:486`, `verify_tail_inner` -/
theorem closeTail_sound {S : Type} (claim : Claim shape F)
    (middle : Option (Opening F (shape.nLog + shape.slotLog + 6))) (low : Fin 4 → F)
    (slot : Fin shape.slotLog → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin 64 → F) :
    (oracleVerifier (closeTail (S := S) params output head claim middle low slot value honest))
      |>.rbrSoundnessUsing
      {x | QuadHolds (inputTarget claim x.2.start low) shape.slotLog slot value ∧
        ((∀ o ∈ middle, o.Holds (boundaryTable shape x.2.start)) ∧
          outSide (outputOpening params output head) x.2)}
      (outputLanguageWith outSide) ⟨uniformDraw (closeTailProtocolSpec F)⟩
      (fun _ => fieldShare F 6) :=
  RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨_, d⟩ hx =>
    .messageKeep fun slices => .oracleChallenge
      (CloseEvent params output head outSide claim middle low slot value d slices)
      (fun _ => (prob_uniform _).trans_le
        (closeTail_bound params output head outSide claim middle low slot value d hx slices))
      fun _ => .done fun bad acc => by
        obtain ⟨⟨hmid, hin⟩, hout⟩ := accepted_mem acc
        exact bad ⟨of_decide_eq_true (accepted_checks acc _ (List.mem_singleton_self _)), hin,
          hmid, hout⟩

/-- **Round-by-round soundness of the tail.** Let the claim after the last layer be false, or
the committed scalar differ from the middle value, or the output opening fail. Then the tail
outputs true claims with the errors `tailRoundError` at its nodes.

Each sum-check round costs `2 / |F|` by `quad_round`, the middle word costs nothing, and the
close costs `6 / |F|`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
theorem keccakTail_sound (htail : params.WordTailDefined) (committed : F) :
    (oracleVerifier (keccakTail params output head committed)).rbrSoundnessUsing
      (layerLanguage (tailSide params output head outSide committed) shape.depth)
      (outputLanguageWith outSide)
      ⟨uniformDraw (tailProtocolSpec shape F)⟩ (tailRoundError shape) := by
  refine sound_bind
    (relMid := fun a : LayerState shape F =>
      {x : ((Fin shape.middleRoundCount → F) × F) × (keccakTables shape F).Data |
        QuadHolds (middleSummand params output head x.2) shape.middleRoundCount x.1.1 x.1.2 ∧
          (a.claim.Holds (levelStates shape x.2.start shape.depth) ∧
            outSide (outputOpening params output head) x.2)})
    (fun a => ?_) (fun a => ?_)
  · refine sound_const _ (fun _ d h => ?_) (sumcheckRounds_sound (B := keccakTables shape F) _ _
      (fun i r v d => QuadHolds (middleSummand params output head d) i r v ∧
        (a.claim.Holds (levelStates shape d.start shape.depth) ∧
          outSide (outputOpening params output head) d))
      (fieldShare F 2) fun i r v d hx c =>
        quad_round_side (middle_facts params output head d).1 _ i r v hx c)
    exact ⟨h.2.1, ((quadHolds_zero _ _ _).mp h.1).trans (middle_facts params output head d).2,
      h.2.2⟩
  refine sound_bind
    (relMid := fun middle : (Fin shape.middleRoundCount → F) × F =>
      {x : (Fin shape.middleCount → F) × (keccakTables shape F).Data |
        MiddleOpens params output middle.1 x.1 x.2 ∧
          (a.claim.Holds (levelStates shape x.2.start shape.depth) ∧
            outSide (outputOpening params output head) x.2)})
    (fun middle => ?_) (fun middle => ?_)
  · exact sound_const middle (fun _ _ h => h)
      (sendMiddleWord_sound (S := (Fin shape.middleRoundCount → F) × F) params output head htail
        (fun d => a.claim.Holds (levelStates shape d.start shape.depth) ∧
          outSide (outputOpening params output head) d) middle.1 middle.2 _)
  refine sound_bind
    (relMid := fun words : Fin shape.middleCount → F =>
      {x : ((Fin 4 → F) × F) × (keccakTables shape F).Data |
        QuadHolds (lowTarget a.claim x.2.start) 4 x.1.1 x.1.2 ∧
          (MiddleOpens params output middle.1 words x.2 ∧
            outSide (outputOpening params output head) x.2)})
    (fun words => ?_) (fun words => ?_)
  · refine sound_const _ (fun _ d h => ?_) (sumcheckRounds_sound (B := keccakTables shape F) _ _
      (fun i r v d => QuadHolds (lowTarget a.claim d.start) i r v ∧
        (MiddleOpens params output middle.1 words d ∧ outSide (outputOpening params output head) d))
      (fieldShare F 2) fun i r v d hx c =>
        quad_round_side (low_quad a.claim d.start) _ i r v hx c)
    exact ⟨h.2.1, (low_sum a.claim d.start).mpr ((quadHolds_zero _ _ _).mp h.1), h.2.2⟩
  refine sound_bind
    (relMid := fun low : (Fin 4 → F) × F =>
      {x : ((Fin shape.slotLog → F) × F) × (keccakTables shape F).Data |
        QuadHolds (inputTarget a.claim x.2.start low.1) shape.slotLog x.1.1 x.1.2 ∧
          (MiddleOpens params output middle.1 words x.2 ∧
            outSide (outputOpening params output head) x.2)})
    (fun low => ?_) (fun low => ?_)
  · refine sound_const _ (fun _ d h => ?_) (sumcheckRounds_sound (B := keccakTables shape F) _ _
      (fun i r v d => QuadHolds (inputTarget a.claim d.start low.1) i r v ∧
        (MiddleOpens params output middle.1 words d ∧ outSide (outputOpening params output head) d))
      (fieldShare F 2) fun i r v d hx c =>
        quad_round_side (input_quad a.claim d.start low.1) _ i r v hx c)
    exact ⟨(quadHolds_end _ _ _).mpr (((quadHolds_zero _ _ _).mp h.1).trans (input_sum _ _ _)),
      h.2⟩
  exact sound_diag fun slot =>
    closeTail_sound (S := (Fin shape.slotLog → F) × F) params output head outSide a.claim
      (middleOpening params output middle.1 words) low.1 slot.1 slot.2 _

end BinaryJoltQed.Piop.Keccak
