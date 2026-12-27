import BinaryJoltQed.Piop.Keccak.Link.Proofs.CheckpointOpenings
import BinaryJoltQed.Piop.Keccak.Proofs.InstanceSplit
import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.WrittenLanes

/-!
# The native statement per partition: the low draw and the top draw on the written lanes

With two partitions the native statement claims, lane by lane, the sum over partitions of the
corner factor at the partition coordinate `top` times that partition's claimed lane
(`jointLanes`). For a fixed `top` a prover could offset a wrong lane of one partition by a wrong
lane of the other. Rust absorbs every partition's 25 lanes and 2 flags before it draws `top`
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:208-217`, `Routing::native_statement`,
`PhaseSite::KeccakTop`), so the offset must be fixed before the draw. The joint lane is then a
polynomial of degree one in `top` whose coefficients are the partitions' errors, and it vanishes
at a share at most $T/q$ of draws, $T$ the number of partition coordinates (`jointLane_prob`).
With one partition there is no coordinate: the joint lane is the partition's lane and the bound
is zero.

The RAM checks only the lanes that a partition writes
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:136`). So this file states the Keccak
trace on those lanes (`WrittenChainHolds`: the segments link and the last segment's end agrees
with the output table on the written lanes of the instance's partition) and certifies the two
draws against it. After the low draw every corner agrees at `low` (`CornersAgree`); after the
top draw the native statement's segment part holds and every claimed written lane is the output
table's at `low` (`LanesHold`), whose failure the GKR's lane point catches
(`Piop.Keccak.keccakGkr_lanes_rbrSound`).

## Main definitions

* `finalStates`, `cornerLane`: the last segment's end, and its lane at `low` within a corner.
* `cornerWidth`, `writtenActual`: a corner's written width, and the output table's lane at `low`
  within a corner.
* `WrittenChainHolds`: the Keccak trace on the written lanes.
* `CornersAgree`: every corner's segment links and written lanes agree at `low`.

## Main statements

* `jointLane_prob`: a wrong claimed lane of one partition makes the joint lane true for at most a
  share $T/q$ of top draws.
* `segmentsHold_prob`: without `CornersAgree`, and with true written lanes, the native
  statement's segment part holds for at most a share $T/q$ of top draws.
* `cornersAgree_prob`: a false `WrittenChainHolds` gives `CornersAgree` for at most a share $L/q$
  of low draws.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Verifier.Transcript (F128)
open Ledger.Full (KeccakShape)
open Piop.Keccak (Params States KeccakTables LanesHold eqAt laneValue levelStates partialAt word
  position uniformProb uniformProb_mono eqAt_collision append_collision partialAt_collision
  sum_eqAt_append)
open scoped ENNReal

variable (params : Params F128) (keccak : KeccakShape)

/-- **The last segment's end** of every instance: the permutation of its input. -/
def finalStates (start : States) : ℕ → Piop.Keccak.BitState :=
  fun j => levelStates (gkrShape keccak) start 0 j ((gkrShape keccak).segments - 1)

/-- **The true output lane of corner `c` at `low`**: lane `lane` of the last segment's end,
evaluated at the low coordinates within the corner. -/
def cornerLane (start : States) (low : Fin keccak.low → F128) (c : ℕ) (lane : Fin 25) : F128 :=
  partialAt low (fun j => word params.wordBasis (finalStates keccak start j) lane) c

/-- **The written width of corner `c`**: 4 lanes for the short partition, 25 for the sponge.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:136` (`RamGatherPoint::output`) -/
def cornerWidth (c : Fin keccak.partitions.length) : ℕ :=
  writerWords (cornerPartition keccak c)

/-- **The output table's lane at `low` within corner `c`.** -/
def writtenActual (low : Fin keccak.low → F128) (c : Fin keccak.partitions.length)
    (tables : KeccakTables) (lane : Fin 25) : F128 :=
  partialAt low (fun j => word params.wordBasis (tables.outputs j) lane) c.val

/-- **The Keccak trace on the written lanes.** At every instance the segments link, and the last
segment's end agrees with the output table on the written lanes of the instance's corner (the
corner is the instance's high part). The output table is not asked to hold the lanes past a
corner's written width, which no RAM endpoint reads.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:136` (`RamGatherPoint::output`) -/
def WrittenChainHolds (tables : KeccakTables) : Prop :=
  ∀ j < 2 ^ keccak.instanceLog,
    (∀ m, m + 1 < (gkrShape keccak).segments →
      levelStates (gkrShape keccak) tables.start 0 j m = tables.start j (m + 1)) ∧
    ∀ c : Fin keccak.partitions.length, j / 2 ^ keccak.low = c.val →
      ∀ lane : Fin 25, lane.val < cornerWidth keccak c → ∀ z : Fin 64,
        finalStates keccak tables.start j (position lane z) = tables.outputs j (position lane z)

/-- **Every corner agrees at `low`**: each segment's end and the next segment's start have equal
partial evaluations at `low` at every corner, and so do the last segment's end and the output
table on each corner's written lanes. -/
def CornersAgree (tables : KeccakTables) (low : Fin keccak.low → F128) : Prop :=
  (∀ m, m + 1 < (gkrShape keccak).segments → ∀ lane : Fin 25, ∀ c < 2 ^ keccak.top.toNat,
    partialAt low (fun j =>
        word params.wordBasis (levelStates (gkrShape keccak) tables.start 0 j m) lane) c =
      partialAt low (fun j => word params.wordBasis (tables.start j (m + 1)) lane) c) ∧
  ∀ c : Fin keccak.partitions.length, ∀ lane : Fin 25, lane.val < cornerWidth keccak c →
    cornerLane params keccak tables.start low c.val lane =
      writtenActual params keccak low c tables lane

variable {keccak}

/-- **A wrong claimed lane survives the top draw for at most a share $T/q$ of draws.** If
partition `c` claims lane `lane` different from the true one at `low` (`cornerLane`), the joint
lane at `(low, top)` equals the joint claimed lane for at most a share $T/q$ of the partition
coordinates `top`, $T$ the number of coordinates. The joint lane and the joint claim are both
sums over corners of the corner factor at `top` times a per-corner value, and the two per-corner
vectors differ at `c` (`eqAt_collision`).

The statement row prices the top draw $2T/q$ (`GroupKind::DoublePoint { len: 1 }`); with one
partition $T = 0$, the bound is zero and the step needs no draw.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:213-218` (`Routing::native_statement`) -/
theorem jointLane_prob (start : States) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (c : Fin keccak.partitions.length) (lane : Fin 25)
    (hne : outputs.lanes c lane ≠ cornerLane params keccak start low c.val lane) :
    uniformProb Finset.univ (fun top : Fin keccak.top.toNat → F128 =>
      laneValue params.wordBasis (instancePoint keccak low top) (finalStates keccak start) lane =
        jointLanes top outputs lane) ≤
      (keccak.top.toNat : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) := by
  have hlen : keccak.partitions.length = 2 ^ keccak.top.toNat :=
    partitions_length_eq keccak fun h => by
      have := c.isLt
      simp only [h, List.length_nil] at this
      omega
  let a (i : Fin (2 ^ keccak.top.toNat)) : F128 := cornerLane params keccak start low i.val lane
  let b (i : Fin (2 ^ keccak.top.toNat)) : F128 := outputs.lanes (Fin.cast hlen.symm i) lane
  have ne : a ≠ b := fun same => hne (congrFun same (Fin.cast hlen c)).symm
  refine le_trans (uniformProb_mono fun top same => ?_) (eqAt_collision le_rfl a b ne)
  have joint : jointLanes top outputs lane = ∑ i, eqAt top i.val * b i := by
    rw [jointLanes, ← (finCongr hlen).sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast, topFactor,
      eqAt_eq_eqIndex]
  rw [← joint, ← same]
  exact (sum_eqAt_append (low_add_top keccak) low top _).symm

/-- **Without `CornersAgree`, the segment part survives the top draw for at most $T/q$.** Let
the claimed lanes below each corner's written width be the output table's at `low`. If some
corner disagrees at `low`, the native statement's segment part at `(low, top)` holds for at most
a share $T/q$ of the top draws. A disagreeing segment link fails at `(low, top)` except on that
share (`append_collision`). A disagreeing written lane makes that corner's claimed lane wrong, and
`jointLane_prob` applies.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:196-227` (`Routing::native_statement`) -/
theorem segmentsHold_prob (tables : KeccakTables) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (broken : ¬ CornersAgree params keccak tables low)
    (written : LanesHold (cornerWidth keccak) outputs.lanes
      (writtenActual params keccak low) tables) :
    uniformProb Finset.univ (fun top : Fin keccak.top.toNat → F128 =>
      (nativeStatement keccak low top outputs).SegmentsHold params tables.start) ≤
      (keccak.top.toNat : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) := by
  by_cases links : ∀ m, m + 1 < (gkrShape keccak).segments → ∀ lane : Fin 25,
      ∀ c < 2 ^ keccak.top.toNat,
        partialAt low (fun j =>
            word params.wordBasis (levelStates (gkrShape keccak) tables.start 0 j m) lane) c =
          partialAt low (fun j => word params.wordBasis (tables.start j (m + 1)) lane) c
  · have lanes : ¬ ∀ c : Fin keccak.partitions.length, ∀ lane : Fin 25,
        lane.val < cornerWidth keccak c →
          cornerLane params keccak tables.start low c.val lane =
            writtenActual params keccak low c tables lane := fun h => broken ⟨links, h⟩
    push Not at lanes
    obtain ⟨c, lane, hl, hne⟩ := lanes
    rw [← written c lane hl] at hne
    refine le_trans ?_ (jointLane_prob params tables.start low outputs c lane (Ne.symm hne))
    exact uniformProb_mono fun top holds => holds.2 lane
  · push Not at links
    obtain ⟨m, hm, lane, c, hc, hne⟩ := links
    refine le_trans ?_ (append_collision (low_add_top keccak) low hc hne)
    exact uniformProb_mono fun top holds => holds.1 m hm lane

/-- **A false Keccak trace on the written lanes survives the low draw for at most $L/q$.** If
`WrittenChainHolds` fails, every corner agrees at `low` for at most a share $L/q$ of the low
draws. A broken link or a wrong written lane at one instance gives two lane tables that differ
there, since distinct words have distinct packed values (`Params.WordsInjective`), and their
partial evaluations at the instance's corner differ except on that share
(`partialAt_collision`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:534` (`Routing::joint`) -/
theorem cornersAgree_prob (hwords : params.WordsInjective) (tables : KeccakTables)
    (hchain : ¬ WrittenChainHolds keccak tables) :
    uniformProb Finset.univ (fun low : Fin keccak.low → F128 =>
      CornersAgree params keccak tables low) ≤
      (keccak.low : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) := by
  unfold WrittenChainHolds at hchain
  push Not at hchain
  obtain ⟨j, hj, broken⟩ := hchain
  have high : j / 2 ^ keccak.low < 2 ^ keccak.top.toNat := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm, low_add_top keccak]
    exact hj
  by_cases links : ∀ m, m + 1 < (gkrShape keccak).segments →
      levelStates (gkrShape keccak) tables.start 0 j m = tables.start j (m + 1)
  · obtain ⟨c, hc, lane, hl, z, hz⟩ := broken links
    have hne : word params.wordBasis (finalStates keccak tables.start j) lane ≠
        word params.wordBasis (tables.outputs j) lane := fun same =>
      hz (congrFun (hwords _ _ same) z)
    refine le_trans (uniformProb_mono fun low agree => ?_) (partialAt_collision
      (f := fun j => word params.wordBasis (finalStates keccak tables.start j) lane)
      (g := fun j => word params.wordBasis (tables.outputs j) lane) hne)
    have at_c :
        partialAt low (fun j => word params.wordBasis (finalStates keccak tables.start j) lane)
            c.val =
          partialAt low (fun j => word params.wordBasis (tables.outputs j) lane) c.val :=
      agree.2 c lane hl
    rw [← hc] at at_c
    exact at_c
  · push Not at links
    obtain ⟨m, hm, ne⟩ := links
    obtain ⟨lane, hlane⟩ := Piop.Keccak.exists_word_ne params hwords ne
    exact le_trans (uniformProb_mono fun low agree => agree.1 m hm lane _ high)
      (partialAt_collision hlane)

end BinaryJoltQed.Piop.Keccak.Link
