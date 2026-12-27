import BinaryJoltQed.Piop.Composition.Full.KeccakLink.CycleColumns
import BinaryJoltQed.Piop.Binary.Proofs.MirrorDigit
import BinaryJoltQed.Piop.Integer.Records.Proofs.PointerDigits

/-!
# The mirror check of a Keccak record's cycle chunk forces one-hot indicators

`cornerLinkInputs_cycleColumn_oneHot` takes as a premise that a record's committed indicators of
a cycle chunk are one-hot. This file derives that premise from the mirror check of the chunk at
the cycle point $r_3$, except on a small set of points $r_3$.

## The argument

An affine chunk of $w$ bits stores $2^w - 1$ indicators and no indicator for digit zero. Put the
missing one back as one plus the sum of the others (`affineStoredTable`). In characteristic two,
Rust's affine read of the chunk is then the stored read of this full table
(`affineDigitRead_chunkValue`). So the binary pointer's argument applies unchanged: if the table
is not one-hot, the mirror residual $D(r_u)\,\bar D(r_u) - \prod_h r_{u,h}(1 + r_{u,h})$ is a
nonzero polynomial of degree at most two in each of the chunk's $w$ coordinates, and it vanishes
on at most $2w q^{\log T - 1}$ of the $q^{\log T}$ cycle points (`Binary.card_mirrorHolds_le`).
A one-hot full table is the affine table of one digit (`exists_affineOneHot_of_table`).

The indicators are fixed by the committed data before $r_3$ is drawn, and the cycle and mirrored
columns do not read the link draw or the link values. So the count holds for draws and values
chosen after $r_3$ (`card_cornerMirrorHolds_le`). The error belongs to the draw of $r_3$ by the
cycle join: $2w/q \le 2 \log T / q$ for one fixed record and chunk, the binary pointer's
`Binary.certificateError`.

## What this file does not prove

The mirror check of each record and certified chunk is what the `OneHot` member's accepted sum
gives after three more steps, none of which the library states for the Keccak link: the soundness
of the port batch's sumcheck at `memory.bytecode` for the member's claim, the zero check over the
record point $r_{\mathrm{link}}$, and the separation of the chunks by the mirror coefficients
$\beta_u$. A chunk of one bit has no mirror; it is one-hot when its committed cell is a bit
(`exists_affineOneHot_of_width_one`).

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:240-264` (in `members`),
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618` (`MirrorCertificate::residual`)

## Main definitions

* `affineStoredTable`: the full indicator table of an affine chunk.
* `keccakCycleCoordinate`: the coordinates of a cycle chunk in the cycle point.

## Main statements

* `affineDigitRead_chunkValue`: an affine read is the stored read of the full table.
* `card_affineMirrorHolds_le`: an affine chunk that is not one-hot rarely passes its mirror check.
* `card_cornerMirrorHolds_le`: the same for a certified cycle chunk of a Keccak corner record,
  on the early link's columns at the record vertex.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedBundle)
open BinaryJoltQed.Piop.Keccak.Link (cornerCapacity)
open Ledger.Full (KeccakShape)
open Integer (cubeWeight)
open Binary (storedRead)

/-! ### An affine chunk as a full indicator table -/

/-- **The full indicator table of an affine chunk** of $w$ bits: digit zero takes one plus the
sum of the stored indicators, and digit $v \ge 1$ takes stored indicator $v - 1$.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs:54` (`AuxRead::digit`) -/
def affineStoredTable (chunk : PointerChunkPlace) {width : ℕ}
    (hWidth : chunk.width + 1 = 2 ^ width) (stored : Fin chunk.width → F128) :
    Fin (2 ^ width) → F128 :=
  fun value => if h : value.val = 0 then 1 + ∑ i, stored i
    else stored ⟨value.val - 1, by have := value.isLt; omega⟩

/-- **An affine read is the stored read of the full table**, in characteristic two. -/
theorem affineDigitRead_chunkValue (chunk : PointerChunkPlace) {width : ℕ}
    (hWidth : chunk.width + 1 = 2 ^ width) (coefficient : ℕ → F128)
    (stored : Fin chunk.width → F128) :
    (affineDigitRead chunk coefficient).chunkValue chunk stored =
      storedRead coefficient (affineStoredTable chunk hWidth stored) := by
  rw [storedRead, ← (finCongr hWidth).sum_comp, Fin.sum_univ_succ]
  simp only [EarlyAuxRead.chunkValue, affineDigitRead, affineStoredTable, finCongr_apply,
    Fin.val_cast, Fin.val_zero, Fin.val_succ, dite_true, Nat.add_one_ne_zero, dite_false,
    Nat.add_sub_cancel, Fin.eta, ite_true, Nat.le_add_right, add_lt_add_iff_left, Fin.is_lt,
    and_self, Nat.add_sub_cancel_left]
  rw [mul_add, mul_one, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

/-- **A one-hot full table is the affine table of one digit.** -/
theorem exists_affineOneHot_of_table (chunk : PointerChunkPlace) {width : ℕ}
    (hWidth : chunk.width + 1 = 2 ^ width) (stored : Fin chunk.width → F128)
    (hot : ∃ value < 2 ^ width, ∀ entry,
      affineStoredTable chunk hWidth stored entry = if entry.val = value then 1 else 0) :
    ∃ v ≤ chunk.width, stored = affineOneHot chunk v := by
  obtain ⟨value, lt, h⟩ := hot
  refine ⟨value, by omega, funext fun i => ?_⟩
  have entry := h ⟨i.val + 1, by omega⟩
  simp only [affineStoredTable, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel,
    Fin.eta] at entry
  exact entry

/-- **A one-bit affine chunk whose stored cell is a bit is one-hot.** Such a chunk has no mirror
(`keccakCycleCertified`); its committed cell must be read as 0 or 1. -/
theorem exists_affineOneHot_of_width_one (chunk : PointerChunkPlace) (hWidth : chunk.width = 1)
    (stored : Fin chunk.width → F128)
    (bit : stored ⟨0, by omega⟩ = 0 ∨ stored ⟨0, by omega⟩ = 1) :
    ∃ v ≤ chunk.width, stored = affineOneHot chunk v := by
  have only : ∀ i : Fin chunk.width, i = ⟨0, by omega⟩ := fun i => Fin.ext (by omega)
  rcases bit with zero | one
  · refine ⟨0, Nat.zero_le _, funext fun i => ?_⟩
    rw [only i, zero, affineOneHot, ite_eq_right (Nat.add_one_ne_zero _)]
  · refine ⟨1, by omega, funext fun i => ?_⟩
    rw [only i, one, affineOneHot, ite_eq_left rfl]

/-- **An affine chunk that is not one-hot rarely passes its mirror check.** Place the chunk's
$w$ coordinates at positions `coordinate` among $n$. If the stored indicators are not those of
one digit, the check $D \bar D = \prod_h q_h (1 + q_h)$ on Rust's direct and mirrored reads holds
on at most $2w q^{n-1}$ of the $q^n$ points. The count is multiplied by $q$. -/
theorem card_affineMirrorHolds_le {n width : ℕ} (chunk : PointerChunkPlace)
    (hWidth : chunk.width + 1 = 2 ^ width) (coordinate : Fin width → Fin n)
    (hInjective : Function.Injective coordinate) (stored : Fin chunk.width → F128)
    (hNot : ¬ ∃ v ≤ chunk.width, stored = affineOneHot chunk v) :
    (Finset.univ.filter fun point : Fin n → F128 =>
      (affineDigitRead chunk (cubeWeight (point ∘ coordinate))).chunkValue chunk stored *
          (affineDigitRead chunk fun value =>
            cubeWeight (point ∘ coordinate) (value ^^^ (2 ^ width - 1))).chunkValue chunk
            stored =
        Protocol.mirrorTarget (point ∘ coordinate)).card * Fintype.card F128 ≤
      2 * width * Fintype.card F128 ^ n := by
  simp only [affineDigitRead_chunkValue chunk hWidth]
  exact Binary.card_mirrorHolds_le coordinate hInjective _
    fun hot => hNot (exists_affineOneHot_of_table chunk hWidth stored hot)

/-! ### The cycle chunks of a Keccak partition -/

/-- The `i`-th chunk of an affine pointer stores $2^{w_i} - 1$ indicators. -/
theorem affineChunkPlacesFrom_getElem_width (committed : ℕ) (widths : List ℕ) (i : ℕ)
    (h : i < (affineChunkPlacesFrom committed widths).length) :
    ((affineChunkPlacesFrom committed widths)[i]).width =
      Protocol.Layout.indicators (widths[i]'(by rwa [affineChunkPlacesFrom_length] at h)) := by
  induction widths generalizing committed i with
  | nil => simp [affineChunkPlacesFrom] at h
  | cons width rest ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ i _

/-- **Cycle chunk `u` stores $2^{w_u} - 1$ indicators.** -/
theorem keccakCycleChunk_width_succ (logT : ℕ) (u : Fin (keccakCycleWidths logT).length) :
    (keccakCycleChunk logT u).width + 1 = 2 ^ (keccakCycleWidths logT)[u] := by
  have width : (keccakCycleChunk logT u).width =
      Protocol.Layout.indicators (keccakCycleWidths logT)[u] :=
    affineChunkPlacesFrom_getElem_width 0 _ u.val _
  rw [width, Protocol.Layout.indicators]
  exact Nat.sub_add_cancel Nat.one_le_two_pow

/-- **Cycle chunk `u` ends inside the cycle point**: the balanced widths cover the $\log T$ bits.
-/
theorem keccakCycleChunk_end_le (logT : ℕ) (u : Fin (keccakCycleWidths logT).length) :
    ((keccakCycleWidths logT).take u.val).sum + (keccakCycleWidths logT)[u] ≤ logT := by
  have positive : 0 < (logT + 4) / 5 := by
    have := u.isLt
    simp only [keccakCycleWidths, Protocol.Layout.balancedWidths, List.length_map,
      List.length_range] at this
    omega
  have total : (keccakCycleWidths logT).sum = logT :=
    Protocol.Layout.balancedWidths_sum logT _ positive
  have split := List.sum_take_add_sum_drop (keccakCycleWidths logT) (u.val + 1)
  rw [List.sum_take_succ _ _ u.isLt] at split
  simp only [Fin.getElem_fin]
  omega

/-- **The coordinates of cycle chunk `u` in the cycle point**: from the sum of the earlier widths
on. -/
def keccakCycleCoordinate (logT : ℕ) (u : Fin (keccakCycleWidths logT).length) :
    Fin (keccakCycleWidths logT)[u] → Fin logT :=
  fun j => ⟨((keccakCycleWidths logT).take u.val).sum + j.val,
    by have := keccakCycleChunk_end_le logT u; omega⟩

theorem keccakCycleCoordinate_injective (logT : ℕ) (u : Fin (keccakCycleWidths logT).length) :
    Function.Injective (keccakCycleCoordinate logT u) := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- **A chunk's point is the cycle point at its coordinates.** -/
theorem keccakCycleChunkPoint_eq_comp {logT : ℕ} (point : Fin logT → F128)
    (u : Fin (keccakCycleWidths logT).length) :
    keccakCycleChunkPoint point u = point ∘ keccakCycleCoordinate logT u :=
  funext fun j => dite_eq_left (keccakCycleCoordinate logT u j).isLt

/-- **A cycle chunk that is not one-hot rarely passes its mirror check** at the cycle point
$r_3$: on at most $2 w_u q^{\log T - 1}$ of the $q^{\log T}$ points, counted times $q$. -/
theorem card_cycleMirrorHolds_le (logT : ℕ) (u : Fin (keccakCycleWidths logT).length)
    (stored : Fin (keccakCycleChunk logT u).width → F128)
    (hNot : ¬ ∃ v ≤ (keccakCycleChunk logT u).width, stored = affineOneHot _ v) :
    (Finset.univ.filter fun point : Fin logT → F128 =>
      (cycleDirectRead point u).chunkValue _ stored *
          (cycleMirrorRead point u).chunkValue _ stored =
        Protocol.mirrorTarget (keccakCycleChunkPoint point u)).card * Fintype.card F128 ≤
      2 * (keccakCycleWidths logT)[u] * Fintype.card F128 ^ logT := by
  simp only [cycleDirectRead, cycleMirrorRead, keccakCycleChunkPoint_eq_comp]
  exact card_affineMirrorHolds_le _ (keccakCycleChunk_width_succ logT u) _
    (keccakCycleCoordinate_injective logT u) stored hNot

variable {logT : ℕ} (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
  (view : Cycles.SizedTable logT (committedBundle s))

/-- **The mirror check of a Keccak corner record forces one-hot indicators**, except on few
cycle points.

How to read it. Fix the committed data and a record vertex `x` whose indicators of the `k`-th
certified chunk are not those of one digit. Then the record's cycle column times its mirrored
column equals the chunk's mirror target on at most $2 w q^{\log T - 1}$ of the $q^{\log T}$ cycle
points $r_3$, counted times $q$. The link draw and the link values may depend on $r_3$
(`drawsAt`, `valuesAt`): the two columns read neither.

Over a uniform $r_3$ this is the error $2w/q \le 2 \log T / q$, charged to the cycle join's
draw of $r_3$.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618` (`MirrorCertificate::residual`) -/
theorem card_cornerMirrorHolds_le (data : (committedBundle s).Data)
    (drawsAt : (Fin logT → F128) → KeccakEarlyDraws (keccakCycleShape logT))
    (valuesAt : (Fin logT → F128) →
      KeccakLinkValues (keccakRecordBits (cornerCapacity keccak s.records c)))
    (k : Fin (keccakCycleCertified logT).length)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c)))
    (hNot : ¬ ∃ v ≤ (keccakCycleChunk logT ((keccakCycleCertified logT)[k])).width,
      cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data)
        (vertexIndex x) (keccakCycleChunk logT ((keccakCycleCertified logT)[k])) =
        affineOneHot _ v) :
    (Finset.univ.filter fun point : Fin logT → F128 =>
      (keccakEarlyPartition (keccakCycleShape logT) (drawsAt point)
          (cornerLinkInputs s keccak c view point (drawsAt point) (valuesAt point)).link).column
          data ((keccakCycleShape logT).cyclePosition ((keccakCycleCertified logT)[k])) x *
        (keccakEarlyPartition (keccakCycleShape logT) (drawsAt point)
          (cornerLinkInputs s keccak c view point (drawsAt point) (valuesAt point)).link).column
          data ((keccakCycleShape logT).mirrorPosition k) x =
        Protocol.mirrorTarget
          (keccakCycleChunkPoint point ((keccakCycleCertified logT)[k]))).card *
        Fintype.card F128 ≤
      2 * (keccakCycleWidths logT)[(keccakCycleCertified logT)[k]] * Fintype.card F128 ^ logT := by
  simp only [cornerLinkInputs_cycleColumn, cornerLinkInputs_mirrorColumn]
  exact card_cycleMirrorHolds_le logT _ _ hNot

end BinaryJoltQed.Piop.Reduce.Ports.Ported
