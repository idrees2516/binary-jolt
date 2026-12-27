import BinaryJoltQed.Piop.Keccak.Proofs.Opening.Summands

/-!
# Completeness and soundness of the Keccak GKR tail

The tail turns the committed scalar and the last layer claim into boundary openings. An honest
prover makes it accept with true openings. A false last claim gives true openings with
probability at most `tailError`.

The committed scalar enters only when `1 < shape.segments`. Only then do the middle rounds run.
A false scalar then gives a true middle opening only through a sum-check collision, which the
middle rounds bound by `2 / |F|` each. With one segment the verifier uses zero and checks nothing
about the scalar.

The middle opening is an opening of the whole boundary table at a fresh slot point, segment zero
included. It authenticates the weighted sum over the segment starts after the first, because
only the committed scalar leaves out segment zero
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::finish`).

Both statements need a field of characteristic two, because each round recovers a coefficient
from the claim. They need `Params.WordTailDefined` only for more than one segment, because only
the middle opening divides by the factors $1 + \xi^{2^k}$. The input opening uses the fresh
slice point instead.

The round summands and their Boolean sums come from `Proofs/Opening/Summands.lean`. The
completeness and soundness of each phase come from `Proofs/Opening/QuadraticRounds.lean`. This
module puts the three phases and the boundary openings together.

## Main statements

* `middle_quad`: over the middle challenges, the middle summand is quadratic in each variable
  and sums to `middleValue`.
* `tail_complete`, `tail_sound`: the tail. Read `claims.BoundaryHolds start` as "every boundary
  opening the verifier outputs is true on the segment starts".
-/

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal

variable {F : Type} [Field F] {shape : Shape}

/-- Value obtained by following one adaptive phase of the tail. -/
private def runPhase {n : ℕ} (p : Fin n → (Fin n → F) → Fin 2 → F)
    (v : F) (r : Fin n → F) : F :=
  foldRounds (fun k x => quadRound (p k (prefixOf r k.val)) (r k) x) v

/-- **The middle slot point.** With more than one segment there are `slotLog` middle rounds.
This reads the middle challenges as a slot point. -/
def slotOfMiddle (h : 1 < shape.segments) (m : Fin shape.middleRoundCount → F) :
    Fin shape.slotLog → F :=
  fun i => m ⟨i.val, by simp [Shape.middleRoundCount, h]⟩

/-- A true middle opening authenticates the word in the terminal slot identity. -/
private def middleOK (params : Params F) (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (start : States) (v : F) (p : TailProver shape F)
    (m : Fin shape.middleRoundCount → F) : Prop :=
  ∀ h : 1 < shape.segments,
    p.middleWord m ⟨0, by simp [Shape.middleCount, h]⟩ =
        middleTable params output start (slotOfMiddle h m) ∧
      runPhase p.middleRound v m = middleTarget params output head start (slotOfMiddle h m)

/-- The input check as a pair of identities, independent of the middle check. -/
private def inputOK (claim : Claim shape F) (start : States) (p : TailProver shape F)
    (m : Fin shape.middleRoundCount → F) (low : Fin 4 → F) (s : Fin shape.slotLog → F)
    (r : Fin 6 → F) : Prop :=
  muAt claim.mu low * slotSegment (segmentPoint claim.point) s 0 shape.segments *
      atSlices claim.weights (slotLane s) (p.slices m low s) =
    runPhase (p.slotRound m low) (runPhase (p.lowRound m) claim.value low) s ∧
  (∑ z : Fin 64, eqAt r z.val * p.slices m low s z) =
    ∑ z : Fin 64, eqAt r z.val *
      boundarySlice shape start (joinInstance low (packPoint claim.point)) s z

/-- A guarded verifier result satisfies its postcondition exactly when both checks hold. -/
private theorem guarded_result {A : Type} (P : Prop) [Decidable P] (v : A) (Q : A → Prop) :
    (∃ x, (if P then some v else none) = some x ∧ Q x) ↔ P ∧ Q v := by
  by_cases h : P <;> simp [h]

/-- Accepting the middle phase with a true opening is equivalent to the two middle identities. -/
private theorem middle_iff [DecidableEq F] (params : Params F)
    (htail : 1 < shape.segments → params.WordTailDefined) (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (start : States) (v : F) (p : TailProver shape F)
    (m : Fin shape.middleRoundCount → F) (low : Fin 4 → F) (s : Fin shape.slotLog → F)
    (r : Fin 6 → F) :
    (∃ result, verifyMiddle params output head v (p.messages (m, low, s, r)) m = some result ∧
      ∀ opening ∈ result, opening.Holds (boundaryTable shape start)) ↔
      middleOK params output head start v p m := by
  by_cases h : 1 < shape.segments
  · simp only [verifyMiddle, dite_eq_left h, middleOK, forall_prop_of_true h,
      middleTarget, middleTable, slotWeight, runPhase]
    rw [guarded_result]
    simp only [TailProver.messages, Option.mem_def, Option.some.injEq, forall_eq',
      boundary_word params (htail h)]
    unfold slotOfMiddle
    constructor
    · rintro ⟨he, hw⟩
      exact ⟨hw, by rw [← hw, he]⟩
    · rintro ⟨hw, he⟩
      exact ⟨by rw [hw, he], hw⟩
  · simp [verifyMiddle, middleOK, h]

/-- Unpack the middle and input checks before analyzing the adaptive challenges. -/
private theorem tail_iff [DecidableEq F] (params : Params F)
    (htail : 1 < shape.segments → params.WordTailDefined) (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (start : States) (v : F) (claim : Claim shape F)
    (p : TailProver shape F) (m : Fin shape.middleRoundCount → F) (low : Fin 4 → F)
    (s : Fin shape.slotLog → F) (r : Fin 6 → F) :
    (∃ claims, verifyTail params output head v claim (p.messages (m, low, s, r)) (m, low, s, r) =
      some claims ∧ claims.BoundaryHolds start) ↔
      middleOK params output head start v p m ∧ inputOK claim start p m low s r := by
  rw [← middle_iff params htail output head start v p m low s r]
  simp only [verifyTail]
  cases hv : verifyMiddle params output head v (p.messages (m, low, s, r)) m with
  | none => simp
  | some a =>
    simp only [Option.some.injEq, exists_eq_left', inputOK, runPhase]
    rw [guarded_result]
    simp only [TailProver.messages, Claims.BoundaryHolds, Opening.Holds, boundary_eval]
    exact and_left_comm

/-- Transporting a quadratic to an equal number of variables preserves its Boolean sum. -/
private theorem retag_quad {n k : ℕ} (h : n = k) {f : (Fin k → F) → F}
    (hq : TailQuadratic f) (v : F) (hs : (∑ i : Fin (2 ^ k), f (bitPoint F k i.val)) = v) :
    let g := fun r : Fin n → F => f (fun i => r ⟨i.val, by omega⟩)
    TailQuadratic g ∧ (∑ i : Fin (2 ^ n), g (bitPoint F n i.val)) = v := by
  subst n
  exact ⟨hq, hs⟩

/-- **The middle rounds, for more than one segment.** The middle summand has degree at
most two in each variable, and its Boolean sum is the middle value. The premise
`1 < shape.segments` makes the middle phase present. -/
theorem middle_quad (params : Params F) (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (start : States) (h : 1 < shape.segments) :
    let g := fun m : Fin shape.middleRoundCount → F =>
      middleTarget params output head start (slotOfMiddle h m)
    TailQuadratic g ∧ (∑ i : Fin (2 ^ shape.middleRoundCount),
      g (bitPoint F shape.middleRoundCount i.val)) = middleValue params output start head := by
  apply retag_quad (show shape.middleRoundCount = shape.slotLog by simp [Shape.middleRoundCount, h])
    _ _ (middle_sum params output head start)
  exact (slotWeight_linear _ _ _ _ _).mul (slotEval_linear _ _)

/-- Transporting an affine function to an equal number of variables keeps it affine. -/
private theorem retag_linear {n k : ℕ} (h : n = k) {f : (Fin k → F) → F} (hf : TailLinear f) :
    TailLinear (fun r : Fin n → F => f (fun i => r ⟨i.val, by omega⟩)) := by
  subst n
  exact hf

/-- **The second factor of the low summand.** It weights each instance by the equality
polynomial at the low point joined with the pack point. It weights each segment by the segment
point and each bit by the claim's weights. The low summand `lowTarget` is `muAt` times this. -/
def lowFactor (claim : Claim shape F) (start : States) (low : Fin 4 → F) : F :=
  ∑ i : Fin (2 ^ shape.nLog),
    eqAt (joinInstance (shape := shape) low (packPoint claim.point)) i.val *
      ∑ m : Fin shape.segments, eqAt (segmentPoint claim.point) m.val *
        ∑ j : Fin 1600, claim.weights j * bitValue (start i m j)

/-- **The first factor of the input summand, for bit `z`.** It is the slot weight of bit `z`
over all segments, times the instance weights at the low point. -/
def inputFactor (claim : Claim shape F) (low : Fin 4 → F) (z : Fin 64)
    (s : Fin shape.slotLog → F) : F :=
  slotWeight shape (segmentPoint claim.point) (fun l => claim.weights (position l z)) 0
    shape.segments s * muAt claim.mu low

/-- **The honest prover of the tail.** Each phase runs `productProver` on its summand, written
as a sum of products of two affine factors.
* The middle slot rounds, for more than one segment: the slot weight of the segments `1` to
  `segments - 1` times the middle table (`middleTarget`).
* The low rounds: the instance weights `muAt` times `lowFactor` (`lowTarget`).
* The input slot rounds: over the bits `z`, `inputFactor` times bit slice `z` (`inputTarget`).

The middle word is the middle table at the middle slot point. The slices are the bit slices of
the boundary table at the input point. With one segment the middle messages are absent, and the
prover sends zero there.
`crates/binary-jolt-keccak-gkr/src/backend.rs:559` (`ProvingClaim::prove_tail`) -/
def honestTailProver (params : Params F) (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (claim : Claim shape F) (start : States) :
    TailProver shape F where
  middleRound := if h : 1 < shape.segments then
      productProver shape.middleRoundCount (ι := Unit)
        (fun _ m => slotWeight shape head.1 (fun l => eqAt head.2 l.val) 1 (shape.segments - 1)
          (slotOfMiddle h m))
        (fun _ m => middleTable params output start (slotOfMiddle h m))
    else 0
  middleWord m _ := if h : 1 < shape.segments then
      middleTable params output start (slotOfMiddle h m) else 0
  lowRound _ := productProver 4 (ι := Unit) (fun _ => muAt claim.mu)
    (fun _ => lowFactor claim start)
  slotRound _ low := productProver shape.slotLog (inputFactor claim low)
    (fun z s => boundarySlice shape start (joinInstance low (packPoint claim.point)) s z)
  slices _ low := boundarySlice shape start (joinInstance low (packPoint claim.point))

/-- `productProver_complete` for one product. -/
private theorem productProver_single [CharP F 2] {n : ℕ} {A B : (Fin n → F) → F}
    (hA : TailLinear A) (hB : TailLinear B) {v : F}
    (hv : v = ∑ b : Fin (2 ^ n), A (bitPoint F n b.val) * B (bitPoint F n b.val))
    (r : Fin n → F) :
    runPhase (productProver n (fun (_ : Unit) => A) (fun _ => B)) v r = A r * B r := by
  have h := productProver_complete (ι := Unit) (A := fun _ => A) (B := fun _ => B)
    (fun _ => hA) (fun _ => hB) (v := v) (by simpa only [Fintype.sum_unique] using hv) r
  unfold runPhase
  simpa only [Fintype.sum_unique] using h

/-- The honest low rounds end at the low summand. -/
private theorem honest_low [CharP F 2] (claim : Claim shape F) (start : States)
    (hclaim : claim.Holds (levelStates shape start shape.depth)) (low : Fin 4 → F) :
    runPhase (productProver 4 (fun (_ : Unit) => muAt claim.mu) (fun _ => lowFactor claim start))
      claim.value low = lowTarget claim start low := by
  have hmu : TailLinear (muAt claim.mu) := by
    unfold muAt
    exact TailLinear.sum fun i => (TailLinear.eqAt _ _).mul_const _
  have hfactor : TailLinear (lowFactor claim start) := by
    unfold lowFactor
    simp only [eqAt_joinInstance]
    exact TailLinear.sum fun i => ((TailLinear.eqAt _ _).mul_const _).mul_const _
  exact productProver_single hmu hfactor ((low_sum claim start).mp hclaim) low

/-- The input summand is the sum over bits of `inputFactor` times the bit slice. -/
private theorem inputTarget_products (claim : Claim shape F) (start : States) (low : Fin 4 → F)
    (s : Fin shape.slotLog → F) :
    inputTarget claim start low s = ∑ z : Fin 64, inputFactor claim low z s *
      boundarySlice shape start (joinInstance low (packPoint claim.point)) s z := by
  unfold inputTarget inputFactor
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The honest input slot rounds end at the input summand. -/
private theorem honest_input [CharP F 2] (claim : Claim shape F) (start : States)
    (low : Fin 4 → F) (s : Fin shape.slotLog → F) :
    runPhase (productProver shape.slotLog (inputFactor claim low)
        (fun z s => boundarySlice shape start (joinInstance low (packPoint claim.point)) s z))
      (lowTarget claim start low) s = inputTarget claim start low s := by
  rw [inputTarget_products]
  refine productProver_complete (fun z => (slotWeight_linear _ _ _ _ _).mul_const _)
    (fun z => slotEval_linear _ _) ?_ s
  rw [← input_sum claim start low]
  exact Finset.sum_congr rfl fun i _ => inputTarget_products _ _ _ _

/-- The honest middle rounds end at the middle summand. -/
private theorem honest_middle [CharP F 2] (params : Params F) (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (claim : Claim shape F) (start : States) {committed : F}
    (h : 1 < shape.segments) (hmiddle : committed = middleValue params output start head)
    (m : Fin shape.middleRoundCount → F) :
    runPhase (honestTailProver params output head claim start).middleRound committed m =
      middleTarget params output head start (slotOfMiddle h m) := by
  have hn : shape.middleRoundCount = shape.slotLog := by simp [Shape.middleRoundCount, h]
  simp only [honestTailProver, dite_eq_left h]
  exact productProver_single (retag_linear hn (slotWeight_linear _ _ _ _ _))
    (retag_linear hn (slotEval_linear _ _))
    (hmiddle.trans (middle_quad params output head start h).2.symm) m

/-- **The honest tail prover passes.** Against every challenge, `honestTailProver` makes the
tail accept with true boundary openings. The last claim must hold on the segment starts. For
more than one segment, the committed scalar must equal `middleValue` and the word tail must be
defined. The field has characteristic two, as in `TailQuadratic.complete`.
`crates/binary-jolt-keccak-gkr/src/backend.rs:559` (`ProvingClaim::prove_tail`) -/
theorem honestTailProver_complete [DecidableEq F] [CharP F 2] (params : Params F)
    (htail : 1 < shape.segments → params.WordTailDefined) (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (committed : F) (claim : Claim shape F) (start : States)
    (hclaim : claim.Holds (levelStates shape start shape.depth))
    (hmiddle : 1 < shape.segments → committed = middleValue params output start head)
    (challenges : TailChallenges shape F) :
    ∃ claims, verifyTail params output head committed claim
        ((honestTailProver params output head claim start).messages challenges) challenges =
          some claims ∧
      claims.BoundaryHolds start := by
  obtain ⟨m, low, s, r⟩ := challenges
  rw [tail_iff params htail]
  refine ⟨fun h => ⟨by simp [honestTailProver, h],
    honest_middle params output head claim start h (hmiddle h) m⟩, ?_, rfl⟩
  change _ = runPhase (productProver shape.slotLog (inputFactor claim low)
      (fun z s => boundarySlice shape start (joinInstance low (packPoint claim.point)) s z))
    (runPhase (productProver 4 (fun (_ : Unit) => muAt claim.mu)
      (fun _ => lowFactor claim start)) claim.value low) s
  rw [honest_low claim start hclaim, honest_input, inputTarget_eq]
  rfl

/-- An honest prover makes the tail accept against every challenge with true boundary openings.
The last claim must hold on the segment starts. For more than one segment, the committed scalar
must equal `middleValue` and the word tail must be defined
(`crates/binary-jolt-keccak-gkr/src/backend.rs::ProvingClaim::prove_tail`). -/
theorem tail_complete [DecidableEq F] [CharP F 2] (params : Params F)
    {shape : Shape} (htail : 1 < shape.segments → params.WordTailDefined)
    (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (committed : F) (claim : Claim shape F) (start : States)
    (hclaim : claim.Holds (levelStates shape start shape.depth))
    (hmiddle : 1 < shape.segments → committed = middleValue params output start head) :
    ∃ prover : TailProver shape F,
      ∀ challenges : TailChallenges shape F,
        ∃ claims, verifyTail params output head committed claim (prover.messages challenges)
            challenges = some claims ∧
          claims.BoundaryHolds start :=
  ⟨honestTailProver params output head claim start,
    honestTailProver_complete params htail output head committed claim start hclaim hmiddle⟩

/-- Suppose the last claim fails on the segment starts, or there is more than one segment and the
committed scalar is not `middleValue`. Then against uniform challenges any adaptive prover gets
accepted true boundary openings with probability at most `tailError`. The word tail must be
defined for more than one segment
(`crates/binary-jolt-keccak-gkr/src/verify.rs::VerificationClaim::verify_tail_inner`). -/
theorem tail_sound [Fintype F] [DecidableEq F] [CharP F 2] (params : Params F)
    {shape : Shape} (htail : 1 < shape.segments → params.WordTailDefined)
    (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (committed : F) (claim : Claim shape F) (start : States)
    (prover : TailProver shape F)
    (hfalse : ¬ claim.Holds (levelStates shape start shape.depth) ∨
      (1 < shape.segments ∧ committed ≠ middleValue params output start head)) :
    uniformProb (tailSpace shape)
        (fun challenges => ∃ claims,
          verifyTail params output head committed claim (prover.messages challenges)
              challenges = some claims ∧
            claims.BoundaryHolds start) ≤
      tailError F shape := by
  let q : ℝ≥0∞ := Fintype.card F
  have he : tailError F shape = ((2 * shape.middleRoundCount : ℕ) : ℝ≥0∞) / q +
      (((2 * 4 : ℕ) : ℝ≥0∞) / q + (((2 * shape.slotLog : ℕ) : ℝ≥0∞) / q + 6 / q)) := by
    unfold tailError
    rw [Nat.mul_add]
    simp only [Nat.cast_add, ENNReal.add_div, add_assoc, q, Nat.cast_ofNat]
  rw [he, tailSpace, ← Finset.univ_product_univ]
  rcases hfalse with hf | ⟨h, hf⟩
  · refine uniformProb_prod (fun _ => False) (by simp [uniformProb]) ?_
    intro m _
    rw [← Finset.univ_product_univ]
    have hl := (low_quad claim start).sound (mt (low_sum claim start).mpr hf) (prover.lowRound m)
    refine uniformProb_prod _ hl ?_
    intro low hlow
    rw [← Finset.univ_product_univ]
    have hs := (input_quad claim start low).sound
      (fun e => hlow (e.trans (input_sum claim start low))) (prover.slotRound m low)
    refine uniformProb_prod _ hs ?_
    intro s hslot
    let bits := boundarySlice shape start (joinInstance low (packPoint claim.point)) s
    by_cases hb : prover.slices m low s = bits
    · have bad (r : Fin 6 → F) : ¬ inputOK claim start prover m low s r := by
        intro hh
        apply hslot
        rw [inputTarget_eq]
        simpa only [hb, runPhase, bits] using hh.1.symm
      simp [uniformProb, tail_iff params htail, bad]
    · have hc := eqAt_collision (show 64 ≤ 2 ^ 6 by decide) _ _ hb
      refine (uniformProb_mono ?_).trans (by simpa using hc)
      intro r hw
      exact ((tail_iff params htail output head start committed claim prover m low s r).mp hw).2.2
  · obtain ⟨hq, hv⟩ := middle_quad params output head start h
    have hm := hq.sound (fun e => hf (e.trans hv)) prover.middleRound
    refine uniformProb_prod _ hm ?_
    intro m hbad
    have hnot : ¬ middleOK params output head start committed prover m :=
      fun hh => hbad (hh h).2
    simp [uniformProb, tail_iff params htail, hnot]

end BinaryJoltQed.Piop.Keccak
