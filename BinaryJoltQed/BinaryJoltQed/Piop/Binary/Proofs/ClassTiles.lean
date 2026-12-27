import BinaryJoltQed.Piop.Binary.Defs.ClassTiles
import BinaryJoltQed.Piop.Binary.Proofs.PlacedPointer
import BinaryJoltQed.Piop.Binary.Proofs.PointerCapacity
import BinaryJoltQed.Spec.Full.Proofs.Header

/-!
# The live records of a binary family fit its record cube

The verifier takes a binary family's live count from its class tiles, and its record dimension
from its capacity $B$: $m = \lceil \log_2 B \rceil$. This file proves that the live count fits:
it is at most $B$, so at most $2^m$.

The live count is the sum of the class counts, and the capacity is the sum of the class
capacities. A valid record entry has its count at most its capacity, so the sums compare.

## Main statements

* `Full.Epoch1.binaryCensus_live`: the census's live count is the family's live population.
* `Full.Epoch1.capacity_of_binaryRectsOf`: a placed family's capacity is the family's
  reservation in the entries.
* `Full.Epoch1.binaryCensus_live_le_capacity`, `Full.Epoch1.binaryCensus_live_le_two_pow`: the
  live count fits the capacity and the record cube of a placed family.
* `CommittedPointer.live_le_ofPlacement`: the same for the committed pointer of the placement.
-/

namespace BinaryJoltQed

namespace Full.Epoch1

/-- **The classes of a binary family in catalogue order** are its three record types. -/
theorem familyTypes_binaryKind (gf : Bool) :
    familyTypes (binaryKind gf) = (List.finRange 3).map (binaryClass gf) := by
  cases gf
  · exact familyTypes_eq .carrylessMultiply
  · exact familyTypes_eq .gfMultiply

/-- **The census's live count is the family's live population**: both sum the live counts of
the family's classes.

Why the premise: `valid` says each record type has at most one entry. Rust's
`RecordEntries::new` checks it.
`crates/binary-jolt-arith/src/family/dyadic_tiles.rs::DyadicTiledTable::live` -/
theorem binaryCensus_live {entries : RecordEntries} (valid : entries.valid = true) (gf : Bool) :
    (binaryCensus entries gf).live = familyLive entries (binaryKind gf) := by
  rw [familyLive_eq_sum valid, familyTypes_binaryKind, List.map_map]
  rfl

/-- **The census's live count is at most the family's reservation**, the sum of its class
capacities.

Why the premise: `valid` says each count is at most its capacity. Rust's `RecordEntry::new`
checks it through `check_capacity`.
`crates/binary-jolt-arith/src/family/capacity.rs::check_capacity` -/
theorem binaryCensus_live_le {entries : RecordEntries} (valid : entries.valid = true)
    (gf : Bool) : (binaryCensus entries gf).live ≤ familyCapacity entries (binaryKind gf) :=
  (binaryCensus_live valid gf).trans_le (familyLive_le_familyCapacity valid _)

/-- **A placed binary family's capacity is its reservation in the entries**: the sum of the
class capacities of its kind.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
theorem capacity_of_binaryRectsOf {placement : Placement} {logT logKRam logKBytecode : ℕ}
    {entries : RecordEntries} {gf : Bool} {family : BinaryFamily} {rects : List Rect}
    (h : binaryRectsOf placement logT logKRam logKBytecode entries gf = some (family, rects)) :
    family.capacity = familyCapacity entries (binaryKind gf) := by
  have flag := gf_of_binaryRectsOf h
  obtain ⟨g, -, hg⟩ := List.mem_filterMap.mp (mem_binaryFamilies_of_binaryRectsOf h)
  cases g <;>
  · simp only [Bool.false_eq_true, ↓reduceIte] at hg
    split_ifs at hg
    obtain rfl := Option.some.inj hg
    subst flag
    rfl

/-- **The live records of a placed binary family fit its capacity** $B$.

Why the premises: `valid` is the header reader's check on the entries. `h` says that `family`
is the family the placement holds for `gf`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`
-/
theorem binaryCensus_live_le_capacity {placement : Placement} {logT logKRam logKBytecode : ℕ}
    {entries : RecordEntries} {gf : Bool} {family : BinaryFamily} {rects : List Rect}
    (valid : entries.valid = true)
    (h : binaryRectsOf placement logT logKRam logKBytecode entries gf = some (family, rects)) :
    (binaryCensus entries gf).live ≤ family.capacity := by
  rw [capacity_of_binaryRectsOf h]
  exact binaryCensus_live_le valid gf

/-- **The live records of a placed binary family fit its record cube**: the live count is at
most $2^m$ for $m = \lceil \log_2 B \rceil$.

How to read it: Rust's record dimension is `bit_width(B - 1)`, which is `clog2 B`.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
theorem binaryCensus_live_le_two_pow {placement : Placement} {logT logKRam logKBytecode : ℕ}
    {entries : RecordEntries} {gf : Bool} {family : BinaryFamily} {rects : List Rect}
    (valid : entries.valid = true)
    (h : binaryRectsOf placement logT logKRam logKBytecode entries gf = some (family, rects)) :
    (binaryCensus entries gf).live ≤ 2 ^ clog2 family.capacity :=
  (binaryCensus_live_le_capacity valid h).trans (le_two_pow_clog2 _)

end Full.Epoch1

namespace Piop.Binary.CommittedPointer

open Interactive Verifier.Transcript

variable {O : OracleBundle} {logT : ℕ} (layout : DigitLayout logT) (placement : Full.Placement)
  (logKRam logKBytecode : ℕ) (entries : Full.Epoch1.RecordEntries) (gf : Bool)
  (hPresent : (Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf).isSome)
  (cell : O.Data → ℕ × ℕ → Bool)

/-- **The live records of the family fit the record cube of its committed pointer.** This is
the bound that `BinaryView.onPlacement` takes as `hLive`, for the class tiles of the
statement.

Why the premise: `valid` is the header reader's check on the entries.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`
-/
theorem live_le_ofPlacement (valid : entries.valid = true) :
    (Full.Epoch1.binaryCensus entries gf).live ≤
      2 ^ Full.clog2 (ofPlacement layout placement logKRam logKBytecode entries gf hPresent
        cell).family.capacity :=
  Full.Epoch1.binaryCensus_live_le_two_pow valid
    (binaryRectsOf_ofPlacement layout placement logKRam logKBytecode entries gf hPresent cell)

end Piop.Binary.CommittedPointer

end BinaryJoltQed
