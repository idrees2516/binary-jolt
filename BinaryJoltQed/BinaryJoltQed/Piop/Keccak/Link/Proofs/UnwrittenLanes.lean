import BinaryJoltQed.Piop.Keccak.Link.Proofs.NativeTail
import BinaryJoltQed.Piop.Keccak.Link.Routed

/-!
# The unwritten output lanes of the short partition

The prover sends 25 output lanes per occupied partition, and the native statement claims all
of them (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:219-226`). The post-state
endpoint of a partition reads only the lanes of its written port: 4 for the short partition
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:130-137`, `lanes.take(self.words)`).
The tail verifier reads the output lanes only in the value of the output opening it returns
(`verifyTail`). So raising one unwritten lane of the short partition gives another accepting
native tail with the same RAM endpoints and the same routed claims, whose output opening differs
by that lane's weight. In Rust the GKR binds those lanes to the permutation; no RAM equation
does.

## Main definitions

* `bumpLane`: the output messages with one lane of one corner raised by one.
* `NativeTail.bump`: the native tail on those messages.

## Main statements

* `verifyTail_outputLanes`: the tail verifier reads the claimed lanes only in the output value.
* `ramEndpoints_bumpLane`: raising an unwritten lane keeps every RAM endpoint.
* `NativeTail.bump_output_value`: the bumped tail's output value is the old one plus the lane's
  weight.
* `NativeTail.bump_not_both`: a tail and its bump cannot both have a true output opening.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Piop.Keccak (Params OutputClaim verifyTail verifyMiddle wordClaim wordScale eqAt)
open VirtualOperands (RecordTable)

variable {keccak : KeccakShape} {params : Params F128}

/-- **The tail verifier reads the claimed lanes only in the output value.** On two output claims
at the same point, it accepts the same runs and returns the same middle and input openings.
`crates/binary-jolt-keccak-gkr/src/verify.rs:497`, `verify_tail_inner` -/
theorem verifyTail_outputLanes {shape : Piop.Keccak.Shape} (params : Params F128)
    (point : Fin shape.nLog → F128) (lanes lanes' : Fin 25 → F128)
    (head : Piop.Keccak.HeadChallenges shape F128) (committed : F128)
    (claim : Piop.Keccak.Claim shape F128) (messages : Piop.Keccak.TailMessages shape F128)
    (challenges : Piop.Keccak.TailChallenges shape F128) :
    verifyTail params (⟨point, lanes'⟩ : OutputClaim shape F128) head committed claim messages
        challenges =
      (verifyTail params (⟨point, lanes⟩ : OutputClaim shape F128) head committed claim
        messages challenges).map fun claims =>
        Piop.Keccak.Claims.mk claims.middle claims.inputs (wordClaim params.wordBasis
          (Fin.append point head.2) (∑ lane : Fin 25, eqAt head.2 lane.val * lanes' lane)) := by
  obtain ⟨mid, low, slot, rho⟩ := challenges
  have hm : verifyMiddle params (⟨point, lanes'⟩ : OutputClaim shape F128) head committed
      messages mid = verifyMiddle params ⟨point, lanes⟩ head committed messages mid := rfl
  simp only [verifyTail, hm]
  cases verifyMiddle params (⟨point, lanes⟩ : OutputClaim shape F128) head committed messages
    mid with
  | none => rfl
  | some middle => split_ifs <;> rfl

/-- **The output messages with lane `ℓ` of corner `c` raised by one.** The flags are unchanged. -/
def bumpLane (outputs : NativeOutputs keccak) (c : Fin keccak.partitions.length) (ℓ : Fin 25) :
    NativeOutputs keccak where
  lanes c' l := outputs.lanes c' l + if c' = c ∧ l = ℓ then 1 else 0
  flags := outputs.flags

/-- The bumped messages keep the flags. -/
theorem bumpLane_flags (outputs : NativeOutputs keccak) (c : Fin keccak.partitions.length)
    (ℓ : Fin 25) : (bumpLane outputs c ℓ).flags = outputs.flags :=
  rfl

/-- A written lane of the bumped messages is the old lane. -/
theorem laneAt_bumpLane (outputs : NativeOutputs keccak) (c : Fin keccak.partitions.length)
    (ℓ : Fin 25) (unwritten : writerWords (cornerPartition keccak c) ≤ ℓ.val)
    (c' : Fin keccak.partitions.length) (l : ℕ)
    (hl : l < writerWords (cornerPartition keccak c')) :
    laneAt ((bumpLane outputs c ℓ).lanes c') l = laneAt (outputs.lanes c') l := by
  have h25 : l < 25 := lt_of_lt_of_le hl (by cases cornerPartition keccak c' <;> decide)
  have hne : ¬ (c' = c ∧ (⟨l, h25⟩ : Fin 25) = ℓ) := by
    rintro ⟨rfl, rfl⟩
    exact absurd hl (Nat.not_lt.2 unwritten)
  simp only [laneAt, h25, ↓reduceDIte, bumpLane, hne, ↓reduceIte, add_zero]

/-- **Raising an unwritten lane keeps every RAM endpoint.** Lane `ℓ` of corner `c` lies at or
past the corner's written width, which no endpoint reads.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:130-137`, `RamGatherPoint::output` -/
theorem ramEndpoints_bumpLane (tables : Fin keccak.partitions.length → RecordTable)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (r : RamOpenings keccak)
    (c : Fin keccak.partitions.length) (ℓ : Fin 25)
    (unwritten : writerWords (cornerPartition keccak c) ≤ ℓ.val) :
    ramEndpoints keccak tables low (bumpLane outputs c ℓ) r =
      ramEndpoints keccak tables low outputs r := by
  have h : outputEndpoint keccak tables low (bumpLane outputs c ℓ) r.output =
      outputEndpoint keccak tables low outputs r.output := funext fun c' => by
    simp only [outputEndpoint, bumpLane_flags, Endpoint.mk.injEq, and_true, true_and]
    exact Finset.sum_congr rfl fun l hl => by
      rw [laneAt_bumpLane outputs c ℓ unwritten c' l (Finset.mem_range.1 hl)]
  simp only [ramEndpoints, bumpLane_flags, h]

/-- **Raising lane `ℓ` of corner `c` raises each joint lane by its corner factor at `ℓ`.** -/
theorem lanes_bumpLane (top : Fin keccak.top.toNat → F128) (outputs : NativeOutputs keccak)
    (c : Fin keccak.partitions.length) (ℓ : Fin 25) (head : Fin 5 → F128) :
    ∑ lane : Fin 25, eqAt head lane.val * jointLanes top (bumpLane outputs c ℓ) lane =
      ∑ lane : Fin 25, eqAt head lane.val * jointLanes top outputs lane +
        eqAt head ℓ.val * topFactor top c.val := by
  have hj : ∀ lane, jointLanes top (bumpLane outputs c ℓ) lane =
      jointLanes top outputs lane + if lane = ℓ then topFactor top c.val else 0 := by
    intro lane
    simp only [jointLanes, bumpLane, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, ite_and]
    rw [Finset.sum_ite_eq' Finset.univ c, ite_eq_left (Finset.mem_univ c)]
  simp only [hj, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **The native tail on the bumped output messages.** Every draw, message and opening is the
tail's own, except the output opening, whose value weighs the bumped lanes. It is accepted by
`verifyTail_outputLanes`. -/
def NativeTail.bump (run : NativeTail keccak params) (c : Fin keccak.partitions.length)
    (ℓ : Fin 25) : NativeTail keccak params where
  low := run.low
  top := run.top
  outputs := bumpLane run.outputs c ℓ
  head := run.head
  committed := run.committed
  claim := run.claim
  messages := run.messages
  challenges := run.challenges
  claims := ⟨run.claims.middle, run.claims.inputs, wordClaim params.wordBasis
    (Fin.append (instancePoint keccak run.low run.top) run.head.2)
    (∑ lane : Fin 25, eqAt run.head.2 lane.val * jointLanes run.top (bumpLane run.outputs c ℓ)
      lane)⟩
  accepts := by
    have h := verifyTail_outputLanes params (instancePoint keccak run.low run.top)
      (jointLanes run.top run.outputs) (jointLanes run.top (bumpLane run.outputs c ℓ)) run.head
      run.committed run.claim run.messages run.challenges
    have ha := run.accepts
    simp only [nativeStatement] at h ha ⊢
    simp only [h, ha, Option.map_some]

/-- The bumped tail's output opening weighs the bumped joint lanes. -/
theorem NativeTail.bump_output (run : NativeTail keccak params)
    (c : Fin keccak.partitions.length) (ℓ : Fin 25) :
    (run.bump c ℓ).claims.output = wordClaim params.wordBasis
      (Fin.append (instancePoint keccak run.low run.top) run.head.2)
      (∑ lane : Fin 25, eqAt run.head.2 lane.val * jointLanes run.top (bumpLane run.outputs c ℓ)
        lane) :=
  rfl

/-- A word claim's point does not depend on the word. -/
theorem wordClaim_point {n : ℕ} (ξ : F128) (point : Fin n → F128) (word : F128) :
    (wordClaim ξ point word).point = Fin.append point (Piop.Keccak.wordTail ξ) :=
  rfl

/-- The bumped tail's output opening has the tail's output point. -/
theorem NativeTail.bump_output_point (run : NativeTail keccak params)
    (c : Fin keccak.partitions.length) (ℓ : Fin 25) :
    (run.bump c ℓ).claims.output.point = run.claims.output.point := by
  rw [run.bump_output, run.output_eq, wordClaim_point, wordClaim_point]

/-- **The bumped tail's output value is the tail's plus the lane's weight**: the inverse word
scale times the lane factor at `ℓ` times the corner factor of `c`. -/
theorem NativeTail.bump_output_value (run : NativeTail keccak params)
    (c : Fin keccak.partitions.length) (ℓ : Fin 25) :
    (run.bump c ℓ).claims.output.value = run.claims.output.value +
      (wordScale params.wordBasis)⁻¹ * (eqAt run.head.2 ℓ.val * topFactor run.top c.val) := by
  rw [run.bump_output, run.output_eq]
  dsimp only [wordClaim]
  rw [lanes_bumpLane, mul_add]

/-- A checked split of a tail's claims is a checked split of the bumped tail's claims: the split
reads only the middle and input openings. -/
def CheckedSplit.bump {run : NativeTail keccak params} (split : CheckedSplit keccak run.claims)
    (c : Fin keccak.partitions.length) (ℓ : Fin 25) :
    CheckedSplit keccak (run.bump c ℓ).claims :=
  ⟨split.targets, split.middle, split.middle_eq, split.middle_split, split.inputs_split⟩

/-- The bumped tail's checked openings are the tail's. -/
theorem checkedOpenings_bump (run : NativeTail keccak params)
    (split : CheckedSplit keccak run.claims) (c : Fin keccak.partitions.length) (ℓ : Fin 25) :
    checkedOpenings keccak (run.bump c ℓ).claims (split.bump c ℓ) =
      checkedOpenings keccak run.claims split := by
  unfold checkedOpenings
  rw [run.bump_output_point c ℓ]
  rfl

/-- **A tail and its bump cannot both have a true output opening** on one output table, when
the bumped lane has nonzero weight at the tail's draws. Both openings read the same point, and
their values differ by that weight (`NativeTail.bump_output_value`). -/
theorem NativeTail.bump_not_both (run : NativeTail keccak params)
    (c : Fin keccak.partitions.length) (ℓ : Fin 25) (table : ℕ → ZMod 2)
    (weight : (wordScale params.wordBasis)⁻¹ * (eqAt run.head.2 ℓ.val * topFactor run.top c.val)
      ≠ 0)
    (holds : run.claims.output.Holds table) (bumped : (run.bump c ℓ).claims.output.Holds table) :
    False := by
  unfold Piop.Keccak.Opening.Holds at holds bumped
  rw [run.bump_output_point, ← holds, run.bump_output_value] at bumped
  exact weight (by linear_combination bumped)

end BinaryJoltQed.Piop.Keccak.Link
