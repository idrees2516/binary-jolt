import BinaryJoltQed.Piop.Keccak.Defs.Opening
import BinaryJoltQed.Piop.Keccak.Proofs.Opening.QuadraticRounds

/-!
# The round summands of the Keccak GKR tail

The tail runs three phases of sum-check rounds: the middle slot rounds, the four low rounds and
the input slot rounds. This module defines the summand of each phase and proves two facts
about it. Its Boolean sum is the value the phase starts from. It has degree at most two in each
variable, so `TailQuadratic.complete` and `TailQuadratic.sound` apply.

The summands read the segment starts through the boundary table. `slotEval` interpolates a table
over the slots, one slot per lane of each segment. `boundarySlice` is bit `z` of the boundary
table at an instance point and a slot point. `boundary_eval` and `boundary_word` read the full
boundary table back from these slices.

## Main statements

* `low_sum`: the last layer claim holds exactly when its value is the Boolean sum of
  `lowTarget`.
* `input_sum`: the Boolean sum of `inputTarget` over the slot point is `lowTarget`.
* `middle_sum`: the Boolean sum of `middleTarget` over the slot point is `middleValue`.
* `low_quad`, `input_quad`: the low and input summands are quadratic in each variable.
-/

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal

variable {F : Type} [Field F] {shape : Shape}

/-- A lane in a segment occupies one of the 32 slots reserved for that segment. -/
private def slotIndex (m : ℕ) (l : Fin 25) : ℕ := l.val + 32 * m

/-- A real slot always fits the padded table. -/
private theorem slotIndex_lt {m : ℕ} (hm : m < shape.segments) (l : Fin 25) :
    slotIndex m l < 2 ^ shape.slotLog := by
  have := shape.segments_le
  rw [Shape.slotLog, pow_add]
  unfold slotIndex
  omega

/-- **Slot evaluation of a table.** It sums `t m l` over segments `m` and lanes `l`, each
weighted by the equality polynomial at `s` and the slot index of `(m, l)`. Slots past the real
segments and lanes count as zero. -/
def slotEval (shape : Shape) (t : ℕ → Fin 25 → F) (s : Fin shape.slotLog → F) : F :=
  ∑ m : Fin shape.segments, ∑ l : Fin 25, eqAt s (slotIndex m l) * t m l

/-- **Bit slice `z` of the boundary table.** It evaluates bit `z` of every lane of the
segment starts at the instance point `p` and the slot point `s`. The close of the tail sends
these 64 values as its slices.
`crates/binary-jolt-keccak-gkr/src/claims.rs:91`, `slice_claim` -/
def boundarySlice (shape : Shape) (start : States) (p : Fin shape.nLog → F)
    (s : Fin shape.slotLog → F) (z : Fin 64) : F :=
  slotEval shape (fun m l =>
    ∑ i : Fin (2 ^ shape.nLog), eqAt p i.val * bitValue (start i m (position l z))) s

/-- The low index, slot and bit coordinates read back the corresponding boundary entry. -/
private theorem boundary_index (shape : Shape) (start : States) (z : Fin 64)
    (m : Fin (2 ^ shape.segLog)) (l : Fin 32) (i : Fin (2 ^ shape.nLog)) :
    boundaryTable shape start (i.val + 2 ^ shape.nLog * (l.val + 32 * m.val) +
        2 ^ (shape.nLog + shape.slotLog) * z.val) =
      if h : l.val < 25 ∧ m.val < shape.segments then
        start i m (position ⟨l.val, h.1⟩ z)
      else 0 := by
  have hi := i.isLt
  have hs : l.val + 32 * m.val < 2 ^ shape.slotLog := by
    rw [Shape.slotLog, pow_add]
    omega
  have hb := packed_index_lt i.isLt hs
  have hp : 0 < 2 ^ shape.nLog := by positivity
  have hz : 0 < (2 : ℕ) ^ (shape.nLog + shape.slotLog) := by positivity
  unfold boundaryTable
  simp only [Nat.add_mul_div_left _ _ hz, Nat.div_eq_of_lt hb, zero_add]
  have hidx : i.val + 2 ^ shape.nLog * (l.val + 32 * m.val) +
      2 ^ (shape.nLog + shape.slotLog) * z.val =
      i.val + 2 ^ shape.nLog * (l.val + 32 * m.val + 2 ^ shape.slotLog * z.val) := by
    rw [pow_add]; ring
  simp only [hidx]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hi, zero_add, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt l.isLt,
    Nat.add_mul_div_left _ _ (show 0 < 32 by decide), Nat.div_eq_of_lt l.isLt,
    z.isLt, and_true]

/-- **The boundary table at a split point.** Evaluating the boundary table at
`(p, s, r)` combines the 64 bit slices at `(p, s)` with the weights `eqAt r z`. The close of the
tail reads its input opening this way. -/
theorem boundary_eval (shape : Shape) (start : States) (p : Fin shape.nLog → F)
    (s : Fin shape.slotLog → F) (r : Fin 6 → F) :
    (∑ b : Fin (2 ^ (shape.nLog + shape.slotLog + 6)),
      eqAt (Fin.append (Fin.append p s) r) b.val * bitValue (boundaryTable shape start b)) =
      ∑ z : Fin 64, eqAt r z.val * boundarySlice shape start p s z := by
  let f (b : ℕ) := eqAt (Fin.append (Fin.append p s) r) b * bitValue (boundaryTable shape start b)
  rw [sum_split (shape.nLog + shape.slotLog) 6 f]
  refine Finset.sum_congr rfl fun z _ => ?_
  let g (b : ℕ) := f (b + 2 ^ (shape.nLog + shape.slotLog) * z.val)
  rw [sum_split shape.nLog shape.slotLog g, sum_split 5 shape.segLog
    (fun j => ∑ i : Fin (2 ^ shape.nLog), g (i.val + 2 ^ shape.nLog * j))]
  unfold g f
  unfold boundarySlice slotEval
  rw [Finset.mul_sum, ← sum_pad shape.segments_le]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m.val < shape.segments
  · rw [dite_eq_left hm, Finset.mul_sum, ← sum_pad (show 25 ≤ 32 by decide)]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l.val < 25
    · rw [dite_eq_left hl, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : l.val + 32 * m.val < 2 ^ shape.slotLog := slotIndex_lt hm ⟨l.val, hl⟩
      have hb := packed_index_lt i.isLt hs
      erw [boundary_index, dite_eq_left ⟨hl, hm⟩, eqAt_append _ _ hb, eqAt_append _ _ i.isLt]
      unfold slotIndex
      ring
    · simp [boundary_index, hl, bitValue, show (0 : ZMod 2) ≠ 1 by decide]
  · simp [boundary_index, hm, bitValue, show (0 : ZMod 2) ≠ 1 by decide]

/-- **The boundary table read as words.** A word claim at `(p, s)` holds on the
boundary table exactly when `w` is the slot evaluation of the lane words at `p`. The word tail
must be defined, so that the packing scale is not zero. -/
theorem boundary_word (params : Params F) (ht : params.WordTailDefined)
    (start : States) (p : Fin shape.nLog → F) (s : Fin shape.slotLog → F) (w : F) :
    (wordClaim params.wordBasis (Fin.append p s) w).Holds (boundaryTable shape start) ↔
      w = slotEval shape
        (fun m => laneValue params.wordBasis p (fun i => start i m)) s := by
  have hn : wordScale params.wordBasis ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => ht k
  simp only [Opening.Holds, wordClaim, boundary_eval, wordClaim_value _ ht,
    mul_assoc, ← Finset.mul_sum, mul_right_inj' (inv_ne_zero hn)]
  unfold boundarySlice slotEval laneValue word
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine iff_of_eq <| congrArg (w = ·) (Finset.sum_congr rfl fun m _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring

/-- **The weight of a slot point.** It is the segment factor `slotSegment` over
`count` segments from `first`, times the lane factor `∑ l, eqAt (slotLane s) l * weights l`.
The input and middle checks of the tail use it.
`crates/binary-jolt-keccak-gkr/src/verify.rs:486`, `verify_tail_inner` -/
def slotWeight (shape : Shape) (segment : Fin shape.segLog → F)
    (weights : Fin 25 → F) (first count : ℕ) (s : Fin shape.slotLog → F) : F :=
  slotSegment segment s first count * ∑ l : Fin 25, eqAt (slotLane s) l.val * weights l

/-- Concatenating a lane and a segment puts the lane in the low five coordinates. -/
private theorem slotWeight_expand (shape : Shape) (segment : Fin shape.segLog → F)
    (weights : Fin 25 → F) (first count : ℕ) (s : Fin shape.slotLog → F) :
    slotWeight shape segment weights first count s =
      ∑ m : Fin count, ∑ l : Fin 25,
        eqAt s (slotIndex (first + m.val) l) * (eqAt segment m.val * weights l) := by
  have hs : Fin.append (slotLane (shape := shape) s) (slotSegmentPart (shape := shape) s) = s := by
    funext i
    refine Fin.addCases (m := 5) (n := shape.segLog) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      rfl
    · intro j
      rw [Fin.append_right]
      rfl
  unfold slotWeight slotSegment
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hw := eqAt_append (slotLane (shape := shape) s) (slotSegmentPart (shape := shape) s)
    (show l.val < 2 ^ 5 by omega) (first + m.val)
  rw [hs] at hw
  rw [slotIndex, show (32 : ℕ) = 2 ^ 5 by decide, hw]
  ring

/-- Slot interpolation recovers every real table entry. -/
private theorem slotEval_bits (t : ℕ → Fin 25 → F) {m : ℕ} (hm : m < shape.segments)
    (l : Fin 25) :
    slotEval shape t (bitPoint F shape.slotLog (slotIndex m l)) = t m l := by
  unfold slotEval
  rw [Finset.sum_eq_single_of_mem (⟨m, hm⟩ : Fin shape.segments) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · simp [eqAt_bitPoint (slotIndex_lt hm l) (slotIndex_lt hm l)]
    · intro k _ h
      have hn : slotIndex m l ≠ slotIndex m k := by unfold slotIndex; omega
      rw [eqAt_bitPoint (slotIndex_lt hm l) (slotIndex_lt hm k), ite_eq_right hn, zero_mul]
  · intro j _ h
    refine Finset.sum_eq_zero fun k _ => ?_
    have hj : j.val ≠ m := fun e => h (Fin.ext e)
    have hn : slotIndex m l ≠ slotIndex j k := by unfold slotIndex; omega
    rw [eqAt_bitPoint (slotIndex_lt hm l) (slotIndex_lt j.isLt k), ite_eq_right hn, zero_mul]

/-- Pairing the two multilinear extensions on the cube gives the weighted real slots. -/
private theorem slot_pair (shape : Shape) (segment : Fin shape.segLog → F)
    (weights : Fin 25 → F) (first count : ℕ)
    (h : ∀ m : Fin count, first + m.val < shape.segments) (t : ℕ → Fin 25 → F) :
    (∑ i : Fin (2 ^ shape.slotLog),
      slotWeight shape segment weights first count (bitPoint F shape.slotLog i.val) *
        slotEval shape t (bitPoint F shape.slotLog i.val)) =
      ∑ m : Fin count, eqAt segment m.val * ∑ l : Fin 25,
        weights l * t (first + m.val) l := by
  simp only [slotWeight_expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hb := slotIndex_lt (h m) l
  rw [Finset.sum_eq_single_of_mem (⟨_, hb⟩ : Fin (2 ^ shape.slotLog)) (Finset.mem_univ _)]
  · simp only [eqAt_bitPoint hb hb, ite_true, slotEval_bits t (h m), one_mul, mul_assoc]
  · intro j _ hj
    rw [eqAt_bitPoint j.isLt hb, ite_eq_right (fun e => hj (Fin.ext e)), zero_mul, zero_mul]

/-- **The summand of the input slot rounds.** At the slot point `s` it is the
instance weight `muAt` times the slot weights paired with the boundary slices, slice by slice.
Its Boolean sum over `s` is the low target, as `input_sum` states.
`crates/binary-jolt-keccak-gkr/src/verify.rs:486`, `verify_tail_inner` -/
def inputTarget (claim : Claim shape F) (start : States) (low : Fin 4 → F)
    (s : Fin shape.slotLog → F) : F :=
  muAt claim.mu low * ∑ z : Fin 64, slotWeight shape (segmentPoint claim.point)
    (fun l => claim.weights (position l z)) 0 shape.segments s *
      boundarySlice shape start (joinInstance low (packPoint claim.point)) s z

/-- **The input summand in the verifier's form.** The verifier contracts the weights
and the slices in lane order with `atSlices`. The result is the input summand. -/
theorem inputTarget_eq (claim : Claim shape F) (start : States) (low : Fin 4 → F)
    (s : Fin shape.slotLog → F) :
    inputTarget claim start low s =
      muAt claim.mu low * slotSegment (segmentPoint claim.point) s 0 shape.segments *
      atSlices claim.weights (slotLane s)
        (boundarySlice shape start (joinInstance low (packPoint claim.point)) s) := by
  simp only [inputTarget, slotWeight, atSlices, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => by ring

/-- **The summand of the four low rounds.** At the low point it weights each instance
by the equality polynomial, each segment by the segment point and each bit by the claim's
weights. Its Boolean sum is the value of the last layer claim, as `low_sum` states.
`crates/binary-jolt-keccak-gkr/src/verify.rs:486`, `verify_tail_inner` -/
def lowTarget (claim : Claim shape F) (start : States) (low : Fin 4 → F) : F :=
  muAt claim.mu low * ∑ i : Fin (2 ^ shape.nLog),
    eqAt (joinInstance (shape := shape) low (packPoint claim.point)) i.val *
      ∑ m : Fin shape.segments, eqAt (segmentPoint claim.point) m.val *
        ∑ j : Fin 1600, claim.weights j * bitValue (start i m j)

/-- **The input rounds end where the low rounds start.** The Boolean sum of the input
summand over the slot point is the low target. -/
theorem input_sum (claim : Claim shape F) (start : States) (low : Fin 4 → F) :
    (∑ i : Fin (2 ^ shape.slotLog), inputTarget claim start low (bitPoint F shape.slotLog i)) =
      lowTarget claim start low := by
  unfold inputTarget boundarySlice lowTarget
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have hb : ∀ m : Fin shape.segments, 0 + m.val < shape.segments := by intro m; omega
  simp only [slot_pair shape _ _ 0 shape.segments hb, zero_add, sum_position, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring

/-- **The low rounds start from the last layer claim.** A claim holds on the states at
the last level exactly when its value is the Boolean sum of the low target. The sum includes the
zero padding. -/
theorem low_sum (claim : Claim shape F) (start : States) :
    claim.Holds (levelStates shape start shape.depth) ↔
      claim.value = ∑ i : Fin (2 ^ 4), lowTarget claim start (bitPoint F 4 i.val) := by
  unfold Claim.Holds lowTarget
  refine iff_of_eq <| congrArg (claim.value = ·) ?_
  simp only [Finset.mul_sum, eqAt_joinInstance]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : i.val % 16 < 2 ^ 4 := Nat.mod_lt _ (by decide)
  have hp := shape.packIndex_lt i
  symm
  rw [Finset.sum_eq_single_of_mem (⟨_, hm⟩ : Fin (2 ^ 4)) (Finset.mem_univ _)]
  · have hmu : muAt claim.mu (bitPoint F 4 (i.val % 16)) = claim.mu ⟨_, hm⟩ := by
      unfold muAt
      rw [Finset.sum_eq_single_of_mem (⟨_, hm⟩ : Fin 16) (Finset.mem_univ _)]
      · simp [eqAt_bitPoint hm hm]
      · intro j _ hj
        rw [eqAt_bitPoint hm j.isLt, ite_eq_right (fun e => hj (Fin.ext e.symm)), zero_mul]
    simp only [hmu, eqAt_bitPoint hm hm, ite_true]
    rw [← sum_pad shape.segments_le]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : m.val < shape.segments
    · rw [dite_eq_left h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eqAt_pack_segment _ hp, levelStates_depth shape start h]
      ring
    · simp [h, levelStates, bitValue, show (0 : ZMod 2) ≠ 1 by decide]
  · intro j _ hj
    simp [eqAt_bitPoint j.isLt hm, show j.val ≠ i.val % 16 from fun e => hj (Fin.ext e)]

/-- **The table of the middle opening.** It is the slot evaluation of the lane words at
the output point. It covers all segments, segment zero included. -/
def middleTable (params : Params F) (output : OutputClaim shape F) (start : States) :
    (Fin shape.slotLog → F) → F :=
  slotEval shape (fun m => laneValue params.wordBasis output.point (fun i => start i m))

/-- **The summand of the middle slot rounds.** It is the slot weight over the segments
`1` to `segments - 1`, times the middle table. Only the weight leaves out segment zero.
`crates/binary-jolt-keccak-gkr/src/verify.rs:465-473`, `verify_tail_inner` -/
def middleTarget (params : Params F) (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (start : States) (s : Fin shape.slotLog → F) : F :=
  slotWeight shape head.1 (fun l => eqAt head.2 l.val) 1 (shape.segments - 1) s *
    middleTable params output start s

/-- **The middle slot rounds start from the committed scalar.** The Boolean sum of the middle
summand over the slot point is `middleValue`, the value the committed scalar must equal. It
weights the segments `1` to `segments - 1` only, so segment zero drops out. -/
theorem middle_sum (params : Params F) (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (start : States) :
    (∑ i : Fin (2 ^ shape.slotLog), middleTarget params output head start
      (bitPoint F shape.slotLog i.val)) = middleValue params output start head := by
  unfold middleTarget middleTable
  rw [slot_pair shape _ _ 1 (shape.segments - 1) (by intro m; omega)]
  simp only [middleValue, Nat.add_comm 1]

/-- **Slot evaluation is affine in each slot coordinate.** It is a sum of equality weights at
the slot point, each times a constant table entry. -/
theorem slotEval_linear (shape : Shape) (t : ℕ → Fin 25 → F) :
    TailLinear (slotEval shape t) := by
  unfold slotEval
  refine TailLinear.sum fun m => TailLinear.sum fun l => ?_
  exact (TailLinear.eqAt _ _).mul_const _

/-- **The slot weight is affine in each slot coordinate.** Expanding its segment and lane
factors gives a sum of equality weights at the slot point, each times a constant. -/
theorem slotWeight_linear (shape : Shape) (seg : Fin shape.segLog → F)
    (w : Fin 25 → F) (first count : ℕ) : TailLinear (slotWeight shape seg w first count) := by
  rw [show slotWeight shape seg w first count = _ from
    funext (slotWeight_expand shape seg w first count)]
  refine TailLinear.sum fun m => TailLinear.sum fun l => ?_
  exact (TailLinear.eqAt _ _).mul_const _

/-- The input summand has degree at most two in each variable. Each term multiplies two
multilinear slot tables. -/
theorem input_quad (claim : Claim shape F) (start : States) (low : Fin 4 → F) :
    TailQuadratic (inputTarget claim start low) := by
  unfold inputTarget
  refine TailQuadratic.const_mul _ <| TailQuadratic.sum fun z => ?_
  exact (slotWeight_linear _ _ _ _ _).mul (slotEval_linear _ _)

/-- The low summand has degree at most two in each variable. It multiplies the instance
weights by the weighted bit table. -/
theorem low_quad (claim : Claim shape F) (start : States) :
    TailQuadratic (lowTarget claim start) := by
  unfold lowTarget muAt
  simp only [eqAt_joinInstance]
  refine TailLinear.mul (TailLinear.sum fun i => (TailLinear.eqAt _ _).mul_const _) ?_
  exact TailLinear.sum fun i => ((TailLinear.eqAt _ _).mul_const _).mul_const _

end BinaryJoltQed.Piop.Keccak
