import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.Reduction

/-!
# The Keccak GKR with an output side on each partition's written lanes

A caller of the Keccak GKR that reads only part of the output asks less of the output opening than
the reduction does. The Keccak link reads, per partition, the lanes that the partition writes, and
it reads them weighted by the head's lane point: the post-state RAM endpoint of a partition sums
its written lanes, each times the lane factor at the opening's lane point
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:117-146`, `RamGatherPoint::output`).
So a prover that claims a wrong written lane passes that endpoint only where the lane point is a
zero of the weighted difference, a share $5/q$ of lane points.

This file states that side (`lanesSide`) and the relation it certifies (`LanesHold`: below its
written width, each partition's claimed lane is the true one), and proves round-by-round soundness
of the GKR from the segment part of the output claim and `LanesHold`. The head bound splits as
`head_bound` does: a false segment part costs `(segLog + 5) / q` and, with a true segment part, a
false written lane costs `5 / q`.

## Main definitions

* `maskLanes`: a lane vector with the lanes at or past a width set to zero.
* `lanePointOf`: the lane coordinates of an output opening's point.
* `lanesSide`: the output side on the written lanes, at the opening's lane point.
* `LanesHold`: every claimed lane below its width is the true one.

## Main statements

* `lanePointOf_outputOpening`: the output opening's lane coordinates are the head's lane point.
* `lanes_head_bound`: the head bound under `lanesSide`.
* `keccakGkr_lanes_rbrSound`: round-by-round soundness of the GKR from the segment part and
  `LanesHold`, with `lanesSide` at the end.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction OracleComp Choreo
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (params : Params F)
  {shape : Shape}

/-- **A lane vector cut to a width**: the lanes below `width` are kept, the others are zero. -/
def maskLanes (width : ℕ) (v : Fin 25 → F) : Fin 25 → F :=
  fun l => if l.val < width then v l else 0

/-- **The lane coordinates of an output opening's point**: the five coordinates after the
instance point. -/
def lanePointOf (o : Opening F (shape.nLog + 5 + 6)) : Fin 5 → F :=
  fun i => o.point ⟨shape.nLog + i.val, by omega⟩

omit [Fintype F] [DecidableEq F] [CharP F 2] in
/-- A word claim at the instance point followed by a lane point has that lane point. -/
theorem lanePointOf_wordClaim (point : Fin shape.nLog → F) (lanes : Fin 5 → F) (w : F) :
    lanePointOf (shape := shape) (wordClaim params.wordBasis (Fin.append point lanes) w) =
      lanes := by
  funext i
  exact (Fin.append_left _ _ (Fin.natAdd shape.nLog i)).trans (Fin.append_right _ _ i)

omit [Fintype F] [DecidableEq F] [CharP F 2] in
/-- **The output opening's lane coordinates are the head's lane point.**
`crates/binary-jolt-keccak-gkr/src/claims.rs:80` (`output_claim`) -/
theorem lanePointOf_outputOpening (output : OutputClaim shape F)
    (head : HeadChallenges shape F) :
    lanePointOf (outputOpening params output head) = head.2 :=
  lanePointOf_wordClaim params _ _ _

/-- **The output side on the written lanes.** For every index `c` (a partition), the claimed lanes
below `width c` and the true lanes below it, each weighted by the lane factor at the opening's lane
point, have equal sums. This is what a partition's post-state RAM endpoint checks of its claimed
lanes once the RAM words are the true lanes.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:136-145` (`RamGatherPoint::output`) -/
def lanesSide {ι : Type} (width : ι → ℕ) (claimed : ι → Fin 25 → F)
    (actual : ι → KeccakTables → Fin 25 → F) : OutputSide shape F :=
  fun o d => ∀ c, ∑ l : Fin 25, eqAt (lanePointOf o) l.val * maskLanes (width c) (claimed c) l =
    ∑ l : Fin 25, eqAt (lanePointOf o) l.val * maskLanes (width c) (actual c d) l

/-- **Every claimed lane below its width is the true one**: for each index `c`, lane by lane below
`width c`. -/
def LanesHold {ι : Type} (width : ι → ℕ) (claimed : ι → Fin 25 → F)
    (actual : ι → KeccakTables → Fin 25 → F) (d : KeccakTables) : Prop :=
  ∀ c, ∀ l : Fin 25, l.val < width c → claimed c l = actual c d l

omit [CharP F 2] in
/-- **A false written lane passes the side for at most a `5 / q` share of lane points.** -/
theorem lanesSide_prob {ι : Type} (width : ι → ℕ) (claimed : ι → Fin 25 → F)
    (actual : ι → KeccakTables → Fin 25 → F) (d : KeccakTables)
    (hfalse : ¬ LanesHold width claimed actual d) :
    uniformProb Finset.univ (fun lanes : Fin 5 → F =>
      ∀ c, ∑ l : Fin 25, eqAt lanes l.val * maskLanes (width c) (claimed c) l =
        ∑ l : Fin 25, eqAt lanes l.val * maskLanes (width c) (actual c d) l) ≤
      5 / (Fintype.card F : ℝ≥0∞) := by
  unfold LanesHold at hfalse
  push Not at hfalse
  obtain ⟨c, l, hl, hne⟩ := hfalse
  have ne : maskLanes (width c) (claimed c) ≠ maskLanes (width c) (actual c d) := fun same => by
    have at_l := congrFun same l
    simp only [maskLanes, hl, ↓reduceIte] at at_l
    exact hne at_l
  have bound := eqAt_collision (n := 5) (by decide : 25 ≤ 2 ^ 5) _ _ ne
  exact le_trans (uniformProb_mono fun _ h => h c) (by exact_mod_cast bound)

omit [CharP F 2] in
/-- **The head bound under the written-lane side.** If the segment part of the output claim fails
or some written lane is false, the first layer claim holds at the true middle value with the
output opening meeting `lanesSide` for at most a `(segLog + 10) / q` share of head challenges. A
false segment part costs `(segLog + 5) / q` (`head_sound`). Otherwise a written lane is false, and
the lane point makes the side true for at most `5 / q` of its values (`lanesSide_prob`). -/
theorem lanes_head_bound {ι : Type} (width : ι → ℕ) (claimed : ι → Fin 25 → F)
    (actual : ι → KeccakTables → Fin 25 → F) (output : OutputClaim shape F) (d : KeccakTables)
    (hfalse : ¬ (output.SegmentsHold params d.start ∧ LanesHold width claimed actual d)) :
    uniformProb Finset.univ
        (fun head => HeadHolds params output (lanesSide width claimed actual) head d) ≤
      fieldShare F (shape.segLog + 10) := by
  rw [fieldShare_eq]
  by_cases hseg : output.SegmentsHold params d.start
  · have hprod := uniformProb_prod (s := (Finset.univ : Finset (Fin shape.segLog → F)))
      (t := (Finset.univ : Finset (Fin 5 → F)))
      (P := fun head : HeadChallenges shape F =>
        lanesSide width claimed actual (outputOpening params output head) d)
      (fun _ => False) (a := 0) (b := 5 / (Fintype.card F : ℝ≥0∞)) (by simp [uniformProb])
      fun x _ => le_trans (uniformProb_mono fun y h => by
          simpa only [lanesSide, lanePointOf_outputOpening] using h)
        (lanesSide_prob width claimed actual d fun h => hfalse ⟨hseg, h⟩)
    rw [Finset.univ_product_univ, zero_add] at hprod
    refine (uniformProb_mono fun head h => h.2).trans (hprod.trans ?_)
    exact ENNReal.div_le_div_right (by exact_mod_cast (by omega : 5 ≤ shape.segLog + 10)) _
  · refine (uniformProb_mono fun head h => h.1).trans
      ((head_sound params output d.start hseg).trans ?_)
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _

variable [SampleableType F] [SampleableType params.productPoints]

/-- **The Keccak GKR binds each partition's written lanes.** Fix claimed lanes `claimed c` per
index `c`, true lanes `actual c` read from the tables, and written widths `width c`. If the segment
part of the output claim fails or some claimed lane below its width is not the true one, the
verifier accepts true boundary openings with an output opening that meets `lanesSide` with the
errors `keccakGkrRoundError` at its nodes.

The output table enters only through `actual`, at the written lanes. The lanes past the widths
are bound to the permutation of the starts through the segment part alone
(`keccakGkr_segments_rbrSound`).
`crates/binary-jolt-keccak-gkr/src/verify.rs:255` (`verify`) -/
theorem keccakGkr_lanes_rbrSound (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) {ι : Type} (width : ι → ℕ) (claimed : ι → Fin 25 → F)
    (actual : ι → KeccakTables → Fin 25 → F) :
    (oracleVerifier (keccakGkr params shape)).rbrSoundnessUsing
      {x | x.1.SegmentsHold params x.2.start ∧ LanesHold width claimed actual x.2}
      (outputLanguageWith (lanesSide width claimed actual))
      ⟨uniformDraw (keccakGkrProtocolSpec params shape)⟩ (keccakGkrRoundError params shape) :=
  keccakGkr_rbrSoundWith params hcorrect htail _ _ fun output d hd =>
    lanes_head_bound params width claimed actual output d hd

end BinaryJoltQed.Piop.Keccak
