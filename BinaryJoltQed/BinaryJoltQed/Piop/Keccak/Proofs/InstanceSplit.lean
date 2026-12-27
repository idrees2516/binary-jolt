import BinaryJoltQed.Piop.Keccak.Proofs.Claim

/-!
# A false Keccak chain at an instance point drawn in two parts

The native Keccak statement claims output lanes at the instance point `(low, top)`. The verifier
draws the low coordinates, the prover then sends the partitions' outputs, and the verifier draws
the partition coordinate (`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:252-263`,
`Routing::verify_stream`; `crates/binary-jolt-verifier/src/stages/link/keccak.rs:196`,
`Routing::native_statement`). `instance_lift` bounds a false chain at one uniform point. A
round-by-round certificate needs one bound per draw, and this file gives them.

Every check of the output claim compares two lane tables (`ChainPair`): a segment's end with the
next segment's start, or the last segment's end with the output table. The claimed lanes cancel
from the last comparison, so the prover's outputs do not enter. If the chain is false, some pair
differs at some instance. Its partial evaluations at the low coordinates (`partialAt`) then still
differ except for a share $L/q$ of the low draws, and if they differ, the full evaluations differ
except for a share $T/q$ of the top draws.

## Main definitions

* `partialAt`: a table's evaluation at the low coordinates, one value per high index.
* `ChainPair`: the two lane tables that one comparison of the output claim relates.
* `LowAgrees`: every pair's partial evaluations at the low coordinates agree.

## Main statements

* `lowAgrees_prob`: a false chain gives `LowAgrees` for at most a share $L/q$ of the low draws.
* `holds_prob_of_not_lowAgrees`: without `LowAgrees`, the output claim at `(low, top)` holds for
  at most a share $T/q$ of the top draws, whatever lanes it claims.
-/

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal

variable {F : Type} [Field F]

/-- **The evaluation of a table at the low coordinates**, at the high index `c`: the sum over the
$2^L$ low indices `i` of `eq(low, i) * f (i + 2^L c)`. -/
def partialAt {L : ℕ} (low : Fin L → F) (f : ℕ → F) (c : ℕ) : F :=
  ∑ i : Fin (2 ^ L), eqAt low i.val * f (i.val + 2 ^ L * c)

/-- **A table's evaluation at `(low, top)` is the evaluation at `top` of its partial
evaluations at `low`.** -/
theorem sum_eqAt_append {L T n : ℕ} (h : L + T = n) (low : Fin L → F) (top : Fin T → F)
    (f : ℕ → F) :
    ∑ j : Fin (2 ^ n), eqAt (fun k => Fin.append low top (Fin.cast h.symm k)) j.val * f j.val =
      ∑ c : Fin (2 ^ T), eqAt top c.val * partialAt low f c.val := by
  subst h
  simp only [Fin.cast_eq_self]
  rw [sum_split L T fun j => eqAt (Fin.append low top) j * f j]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [partialAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eqAt_append low top i.isLt, mul_comm (eqAt low _), mul_assoc]

variable [Fintype F] [DecidableEq F]

/-- **Two tables that differ at an index keep different partial evaluations** at the high part of
that index, except for a share $L/q$ of the low coordinates. -/
theorem partialAt_collision {L : ℕ} {f g : ℕ → F} {j : ℕ} (hne : f j ≠ g j) :
    uniformProb Finset.univ (fun low : Fin L → F =>
      partialAt low f (j / 2 ^ L) = partialAt low g (j / 2 ^ L)) ≤
      (L : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have hi : j % 2 ^ L < 2 ^ L := Nat.mod_lt _ (by positivity)
  have ne : (fun i : Fin (2 ^ L) => f (i.val + 2 ^ L * (j / 2 ^ L))) ≠
      fun i => g (i.val + 2 ^ L * (j / 2 ^ L)) := fun same => hne <| by
    have at_j := congrFun same ⟨j % 2 ^ L, hi⟩
    simp only [Nat.mod_add_div] at at_j
    exact at_j
  exact eqAt_collision le_rfl _ _ ne

/-- **Different partial evaluations at `low` keep different full evaluations** at `(low, top)`,
except for a share $T/q$ of the top coordinates. -/
theorem append_collision {L T n : ℕ} (h : L + T = n) (low : Fin L → F) {f g : ℕ → F} {c : ℕ}
    (hc : c < 2 ^ T) (hne : partialAt low f c ≠ partialAt low g c) :
    uniformProb Finset.univ (fun top : Fin T → F =>
      ∑ j : Fin (2 ^ n), eqAt (fun k => Fin.append low top (Fin.cast h.symm k)) j.val * f j.val =
        ∑ j : Fin (2 ^ n), eqAt (fun k => Fin.append low top (Fin.cast h.symm k)) j.val *
          g j.val) ≤
      (T : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have ne : (fun c : Fin (2 ^ T) => partialAt low f c.val) ≠ fun c => partialAt low g c.val :=
    fun same => hne (congrFun same ⟨c, hc⟩)
  refine le_trans (uniformProb_mono fun top same => ?_) (eqAt_collision le_rfl _ _ ne)
  rwa [sum_eqAt_append h, sum_eqAt_append h] at same

/-- **The two lane tables that one comparison of the output claim relates**: a segment's end and
the next segment's start, or the last segment's end and the output table.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255` (`verify`) -/
def ChainPair (shape : Shape) (start : States) (outputs : ℕ → BitState)
    (a b : ℕ → BitState) : Prop :=
  (∃ m, m + 1 < shape.segments ∧ a = (fun inst => levelStates shape start 0 inst m) ∧
      b = fun inst => start inst (m + 1)) ∨
    (a = (fun inst => levelStates shape start 0 inst (shape.segments - 1)) ∧ b = outputs)

omit [Fintype F] [DecidableEq F] in
/-- **A true output claim makes every pair agree at its point**, lane by lane. The claimed lanes
cancel from the last comparison. -/
theorem OutputClaim.Holds.pair (params : Params F) {shape : Shape} {claim : OutputClaim shape F}
    {start : States} {outputs : ℕ → BitState} (holds : claim.Holds params start outputs)
    {a b : ℕ → BitState} (pair : ChainPair shape start outputs a b) (lane : Fin 25) :
    laneValue params.wordBasis claim.point a lane =
      laneValue params.wordBasis claim.point b lane := by
  rcases pair with ⟨m, hm, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact holds.1.1 m hm lane
  · exact (holds.1.2 lane).trans (holds.2 lane).symm

/-- **A false chain has a pair that differs at a real instance.** -/
theorem exists_chainPair {shape : Shape} {start : States} {outputs : ℕ → BitState}
    (hchain : ¬ ChainHolds shape start outputs) :
    ∃ a b, ChainPair shape start outputs a b ∧ ∃ j < 2 ^ shape.nLog, a j ≠ b j := by
  unfold ChainHolds at hchain
  push Not at hchain
  obtain ⟨j, hj, broken⟩ := hchain
  by_cases links : ∀ m, m + 1 < shape.segments →
      levelStates shape start 0 j m = start j (m + 1)
  · exact ⟨_, _, .inr ⟨rfl, rfl⟩, j, hj, broken links⟩
  · push Not at links
    obtain ⟨m, hm, ne⟩ := links
    exact ⟨_, _, .inl ⟨m, hm, rfl, rfl⟩, j, hj, ne⟩

omit [Fintype F] in
/-- Distinct states have a lane whose packed words differ. -/
theorem exists_word_ne (params : Params F) (hwords : params.WordsInjective) {x y : BitState}
    (hne : x ≠ y) : ∃ lane, word params.wordBasis x lane ≠ word params.wordBasis y lane := by
  by_contra! same
  apply hne
  funext j
  let l : Fin 25 := ⟨j.val / 64, by omega⟩
  let z : Fin 64 := ⟨j.val % 64, by omega⟩
  have hj : position l z = j := Fin.ext (by simp [l, z, position, Nat.div_add_mod])
  have bits := hwords (fun t => x (position l t)) (fun t => y (position l t)) (same l)
  simpa only [hj] using congrFun bits z

/-- **Every pair's partial evaluations at the low coordinates agree**, lane by lane and at every
high index below $2^T$. -/
def LowAgrees (ξ : F) (shape : Shape) (start : States) (outputs : ℕ → BitState) {L : ℕ}
    (T : ℕ) (low : Fin L → F) : Prop :=
  ∀ a b, ChainPair shape start outputs a b → ∀ (lane : Fin 25), ∀ c < 2 ^ T,
    partialAt low (fun j => word ξ (a j) lane) c = partialAt low (fun j => word ξ (b j) lane) c

/-- **The low draw against a false chain.** If the chain is false, every pair's partial
evaluations agree for at most a share $L/q$ of the low coordinates. Distinct words must have
distinct packed values. -/
theorem lowAgrees_prob (params : Params F) (hwords : params.WordsInjective) (shape : Shape)
    {start : States} {outputs : ℕ → BitState} (hchain : ¬ ChainHolds shape start outputs)
    {L T : ℕ} (h : L + T = shape.nLog) :
    uniformProb Finset.univ (fun low : Fin L → F =>
      LowAgrees params.wordBasis shape start outputs T low) ≤
      (L : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  obtain ⟨a, b, pair, j, hj, hne⟩ := exists_chainPair hchain
  obtain ⟨lane, hlane⟩ := exists_word_ne params hwords hne
  have high : j / 2 ^ L < 2 ^ T := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm, h]
    exact hj
  exact le_trans (uniformProb_mono fun _ agree => agree a b pair lane _ high)
    (partialAt_collision (f := fun j => word params.wordBasis (a j) lane) hlane)

/-- **The top draw after a good low draw.** If some pair's partial evaluations at `low` differ,
the output claim at `(low, top)` holds for at most a share $T/q$ of the top coordinates, whatever
lanes it claims. The claimed lanes may depend on `top`. -/
theorem holds_prob_of_not_lowAgrees (params : Params F) (shape : Shape) {start : States}
    {outputs : ℕ → BitState} {L T : ℕ} (h : L + T = shape.nLog) {low : Fin L → F}
    (differ : ¬ LowAgrees params.wordBasis shape start outputs T low)
    (lanes : (Fin T → F) → Fin 25 → F) :
    uniformProb Finset.univ (fun top : Fin T → F =>
      OutputClaim.Holds params
        ⟨fun k => Fin.append low top (Fin.cast h.symm k), lanes top⟩ start outputs) ≤
      (T : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  unfold LowAgrees at differ
  push Not at differ
  obtain ⟨a, b, pair, lane, c, hc, hne⟩ := differ
  have key := append_collision h low (f := fun j => word params.wordBasis (a j) lane)
    (g := fun j => word params.wordBasis (b j) lane) hc hne
  refine le_trans (uniformProb_mono fun top holds => ?_) key
  exact holds.pair params pair lane

end BinaryJoltQed.Piop.Keccak
