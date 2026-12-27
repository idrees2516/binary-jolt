import BinaryJoltQed.Piop.Keccak.Link.Endpoints

/-!
# The checked openings of a successful native tail

A successful GKR tail fixes its output and middle openings. The output opening reads the joint
instance point, the head's lane point and the word tail. The middle opening starts with the same
instance point. So the checked output point and the middle opening's low and partition
coordinates are the native draws, as in Rust.

## Main statements

* `verifyTail_output`, `verifyTail_middle`: the output and middle openings of a successful tail.
* `NativeTail.output_eq`: the output opening of a native tail.
* `checkedOutput_record`, `checkedOutput_lane`, `checkedOutput_bit`: the checked output point.
* `checkedMiddle_low`, `checkedMiddle_top`: the middle opening's instance coordinates.
-/

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Piop.Keccak (Params verifyTail verifyMiddle wordClaim wordTail eqAt OutputClaim
  HeadChallenges Claim TailMessages TailChallenges Claims)

section Tail

variable {F : Type} [Field F] [DecidableEq F]

/-- **The output opening of a successful tail.** It is the word claim at the instance point and
the head's lane point. Its word weights the claimed lanes by the lane point.
`crates/binary-jolt-keccak-gkr/src/verify.rs:497`, `verify_tail_inner` -/
theorem verifyTail_output (params : Params F) {shape : Piop.Keccak.Shape}
    (output : OutputClaim shape F) (head : HeadChallenges shape F) (committed : F)
    (claim : Claim shape F) (messages : TailMessages shape F)
    (challenges : TailChallenges shape F) {claims : Claims shape F}
    (h : verifyTail params output head committed claim messages challenges = some claims) :
    claims.output = wordClaim params.wordBasis (Fin.append output.point head.2)
      (∑ lane : Fin 25, eqAt head.2 lane.val * output.lanes lane) := by
  obtain ⟨middle, low, slot, rho⟩ := challenges
  dsimp only [verifyTail] at h
  split at h
  · contradiction
  · split at h
    · cases h
      rfl
    · contradiction

/-- **The middle opening of a successful tail.** It is a word claim at the instance point and
some slot point.
`crates/binary-jolt-keccak-gkr/src/verify.rs:473`, `verify_tail_inner` -/
theorem verifyTail_middle (params : Params F) {shape : Piop.Keccak.Shape}
    (output : OutputClaim shape F) (head : HeadChallenges shape F) (committed : F)
    (claim : Claim shape F) (messages : TailMessages shape F)
    (challenges : TailChallenges shape F) {claims : Claims shape F}
    (h : verifyTail params output head committed claim messages challenges = some claims)
    {m : Piop.Keccak.Opening F (shape.nLog + shape.slotLog + 6)} (hm : claims.middle = some m) :
    ∃ slot word, m = wordClaim params.wordBasis (Fin.append output.point slot) word := by
  obtain ⟨middle, low, slot, rho⟩ := challenges
  dsimp only [verifyTail] at h
  cases hv : verifyMiddle params output head committed messages middle with
  | none => simp [hv] at h
  | some mo =>
    simp only [hv] at h
    split at h
    · cases h
      dsimp only at hm
      subst hm
      simp only [verifyMiddle] at hv
      split_ifs at hv
      · exact ⟨_, _, (Option.some.inj (Option.some.inj hv)).symm⟩
      · simp at hv
    · contradiction

end Tail

private theorem append_append_left {α : Type} {a b c : ℕ} (u : Fin a → α) (v : Fin b → α)
    (w : Fin c → α) (i : ℕ) (hi : i < a) (h : i < a + b + c) :
    Fin.append (Fin.append u v) w ⟨i, h⟩ = u ⟨i, hi⟩ :=
  (Fin.append_left (Fin.append u v) w (Fin.castAdd b ⟨i, hi⟩)).trans (Fin.append_left u v _)

private theorem append_append_mid {α : Type} {a b c : ℕ} (u : Fin a → α) (v : Fin b → α)
    (w : Fin c → α) (l : Fin b) (h : a + l.val < a + b + c) :
    Fin.append (Fin.append u v) w ⟨a + l.val, h⟩ = v l :=
  (Fin.append_left (Fin.append u v) w (Fin.natAdd a l)).trans (Fin.append_right u v l)

private theorem instancePoint_low (keccak : KeccakShape) (low : Fin keccak.low → F128)
    (top : Fin keccak.top.toNat → F128) (i : Fin keccak.low) (h : i.val < keccak.instanceLog) :
    instancePoint keccak low top ⟨i.val, h⟩ = low i :=
  Fin.append_left low top i

private theorem instancePoint_top (keccak : KeccakShape) (low : Fin keccak.low → F128)
    (top : Fin keccak.top.toNat → F128) (i : Fin keccak.top.toNat)
    (h : keccak.low + i.val < keccak.instanceLog) :
    instancePoint keccak low top ⟨keccak.low + i.val, h⟩ = top i :=
  Fin.append_right low top i

variable {keccak : KeccakShape} {params : Params F128}

/-- **The output opening of a native tail.** It reads the joint instance point and the head's
lane point. Its word weights the joint output lanes by the lane point.
`crates/binary-jolt-keccak-gkr/src/claims.rs:80`, `output_claim` -/
theorem NativeTail.output_eq (run : NativeTail keccak params) :
    run.claims.output = wordClaim params.wordBasis
      (Fin.append (instancePoint keccak run.low run.top) run.head.2)
      (∑ lane : Fin 25, eqAt run.head.2 lane.val * jointLanes run.top run.outputs lane) :=
  verifyTail_output params _ _ _ _ _ _ run.accepts

/-- **The checked output record point is the joint instance point.** Every corner reads the
native `KeccakLow` and `KeccakTop` draws from the output opening.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:222`, `Routing::native_statement` -/
theorem checkedOutput_record (run : NativeTail keccak params)
    (split : CheckedSplit keccak run.claims) (c : Fin keccak.partitions.length) (i : ℕ)
    (hi : i < keccak.instanceLog) :
    (checkedOpenings keccak run.claims split).output.record c i =
      instancePoint keccak run.low run.top ⟨i, hi⟩ := by
  have h11 : i < keccak.instanceLog + 11 := by omega
  simp only [checkedOpenings, outputPointOf, h11, ↓reduceDIte, run.output_eq]
  exact append_append_left (instancePoint keccak run.low run.top) run.head.2
    (wordTail params.wordBasis) i hi _

/-- **The checked output lane point is the head's lane point.** -/
theorem checkedOutput_lane (run : NativeTail keccak params)
    (split : CheckedSplit keccak run.claims) :
    (checkedOpenings keccak run.claims split).output.lane = run.head.2 := by
  funext l
  simp only [checkedOpenings, outputPointOf, run.output_eq]
  exact append_append_mid (instancePoint keccak run.low run.top) run.head.2
    (wordTail params.wordBasis) l _

/-- **The checked output bit point is the word tail.** -/
theorem checkedOutput_bit (run : NativeTail keccak params)
    (split : CheckedSplit keccak run.claims) (c : Fin keccak.partitions.length) :
    (checkedOpenings keccak run.claims split).output.bit c = wordTail params.wordBasis := by
  funext b
  simp only [checkedOpenings, outputPointOf, run.output_eq]
  exact Fin.append_right (Fin.append (instancePoint keccak run.low run.top) run.head.2)
    (wordTail params.wordBasis) b

/-- **The middle opening's low coordinates are the native `KeccakLow` draw.** -/
theorem checkedMiddle_low (run : NativeTail keccak params)
    (split : CheckedSplit keccak run.claims) :
    (checkedOpenings keccak run.claims split).middle.low = run.low := by
  obtain ⟨slot, word, hm⟩ := verifyTail_middle params _ _ _ _ _ _ run.accepts split.middle_eq
  funext i
  have hi : i.val < keccak.instanceLog := by
    have := low_le_instanceLog keccak
    omega
  simp only [checkedOpenings, openingPointOf, boundaryPoint, hm]
  exact (append_append_left (instancePoint keccak run.low run.top) slot
    (wordTail params.wordBasis) i.val hi _).trans (instancePoint_low keccak _ _ i hi)

/-- **The middle opening's partition coordinate is the native `KeccakTop` draw.** -/
theorem checkedMiddle_top (run : NativeTail keccak params)
    (split : CheckedSplit keccak run.claims) :
    (checkedOpenings keccak run.claims split).middle.top = run.top := by
  obtain ⟨slot, word, hm⟩ := verifyTail_middle params _ _ _ _ _ _ run.accepts split.middle_eq
  funext i
  have hi : keccak.low + i.val < keccak.instanceLog := by
    have := low_add_top keccak
    omega
  simp only [checkedOpenings, openingPointOf, boundaryPoint, hm]
  exact (append_append_left (instancePoint keccak run.low run.top) slot
    (wordTail params.wordBasis) _ hi _).trans (instancePoint_top keccak _ _ i hi)

end BinaryJoltQed.Piop.Keccak.Link
