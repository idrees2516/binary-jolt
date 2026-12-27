import BinaryJoltQed.Spec.Full.Epoch1.Planner.SharedProducts
import BinaryJoltQed.Spec.Full.Epoch1.Planner.PresentClasses
import BinaryJoltQed.Spec.Full.Epoch1.Planner.BadPrimeSearch
import BinaryJoltQed.Spec.Full.Epoch1.ListFacts

/-!
# The shared count agrees with the integer model's count

The header planner counts the `F_q` multiplications of a shared-record plan in
`sharedFqMultiplications`. The integer model counts them on an M layout, in
`Planner.layoutProducts`. This module builds the shared M layout of a header and proves that the
two counts agree on it.

The agreement needs four premises. No Xbigint class is present, since an M layout has no
Xbigint block. Some M class is present. Every capacity is below `2^32`. Every present class's
weight plan fits the common width. Without the last three, the header count is `none` where Rust
fails. The integer model then gives a number, since it truncates the padding at zero.

## Main definitions

* `headerMCapacities`: the M capacities of a header, by opcode.
* `presentMClasses`: the M classes of positive capacity, in catalogue order.
* `sharedLayoutOf`: the shared M layout of a header at a width and a record count.

## Main results

* `sharedFqMultiplications_eq_layoutProducts`: the two counts agree.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open BinaryJoltQed.Piop.Integer (Planner.layoutProducts Planner.rectangleCost Planner.tileCharge
  Planner.presentOpcodes)
open BinaryJoltQed.Piop.Integer.Records (MOpcode MLayout Block liveBlocks canonicalTiles)
open BinaryJoltQed.ListFacts (mapM_eq_some_map mapM_map_congr foldl_max_eq one_le_foldr_max)

/-! ### The shared layout of a header -/

/-- **The M capacities of a header, by opcode.** The capacity of an opcode is the header's
capacity of its catalogue class.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def headerMCapacities (entries : Full.Epoch1.RecordEntries) (opcode : MOpcode) : ℕ :=
  entries.capacityOf (.m opcode.index)

/-- **The present M classes.** They are the M classes of positive capacity, in catalogue order. -/
def presentMClasses (entries : Full.Epoch1.RecordEntries) : List (Fin 13) :=
  (List.finRange 13).filter fun i => 0 < entries.capacityOf (.m i)

/-- **The shared M layout of a header.** It has one block per present M class, `m` record
variables and `m + b` bit variables, with `b` the common width. The live counts are the
capacities, as when the planner prices a reservation.

Read `sharedLayoutOf entries width logRecords`. `width` is `b` and `logRecords` is `m`.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def sharedLayoutOf (entries : Full.Epoch1.RecordEntries) (width logRecords : ℕ) : MLayout :=
  let caps := headerMCapacities entries
  ⟨caps, liveBlocks caps, logRecords, logRecords + width, .shared width (canonicalTiles caps), []⟩

/-! ### Catalogue facts -/

/-- **The thirteen opcodes are `mOpcodeAt` over the catalogue positions.** -/
theorem mOpcode_all_eq : MOpcode.all = (List.finRange 13).map mOpcodeAt := by
  decide

/-! ### Agreement of the parts -/

/-- **An M class's `F_q` rows are its equations, and there is at least one.** -/
theorem fqRows_eq (i : Fin 13) :
    (_root_.BinaryJoltQed.Full.classDescriptor (Fin.castAdd 10 i)).fqRows =
      (mOpcodeAt i).integerClass.equations.length ∧
    1 ≤ (mOpcodeAt i).integerClass.equations.length := by
  revert i; decide

/-- **The header's present classes are its present M classes when no Xbigint class is
present.** -/
theorem requestClasses_of_noBigint {entries : Full.Epoch1.RecordEntries}
    (hbig : ∀ f : Fin 10, entries.capacityOf (.bigint f) = 0) :
    requestClasses entries = (presentMClasses entries).map (Fin.castAdd 10) := by
  rw [requestClasses_eq]
  simp [hbig, presentMClasses]

/-- **The layout's present opcodes are the present M classes.** -/
theorem filter_headerMCapacities (entries : Full.Epoch1.RecordEntries) :
    MOpcode.all.filter (fun op => decide (headerMCapacities entries op ≠ 0)) =
      (presentMClasses entries).map mOpcodeAt := by
  rw [mOpcode_all_eq, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp [headerMCapacities, mOpcodeAt_index, Nat.pos_iff_ne_zero]

/-- **The block of a present M class in the shared layout.** -/
def sharedBlockOf (entries : Full.Epoch1.RecordEntries) (i : Fin 13) : Block :=
  ⟨mOpcodeAt i, headerMCapacities entries (mOpcodeAt i),
    Nat.clog 2 (headerMCapacities entries (mOpcodeAt i)), 0⟩

/-- **The shared layout's blocks are the blocks of the present M classes.** -/
theorem liveBlocks_headerMCapacities (entries : Full.Epoch1.RecordEntries) :
    liveBlocks (headerMCapacities entries) =
      (presentMClasses entries).map (sharedBlockOf entries) := by
  unfold liveBlocks
  rw [filter_headerMCapacities, List.map_map]
  rfl

/-- **The shared layout's present opcodes are the present M classes.** -/
theorem presentOpcodes_sharedLayoutOf (entries : Full.Epoch1.RecordEntries) (width m : ℕ) :
    Planner.presentOpcodes (sharedLayoutOf entries width m) =
      (presentMClasses entries).map mOpcodeAt :=
  filter_headerMCapacities entries

/-- **A class cost agrees with the layout's block price.** The common width must cover the
class's whole plan. -/
theorem sharedClassProducts_eq (entries : Full.Epoch1.RecordEntries) {width : ℕ} (i : Fin 13)
    (hwidth : Nat.clog 2 (mOpcodeAt i).integerClass.logicalBits ≤ width) :
    sharedClassProducts width i =
      (do
        let block := sharedBlockOf entries i
        let w := Nat.clog 2 block.opcode.integerClass.logicalBits
        let (products, _) ← Planner.rectangleCost block.opcode 0 w
        pure (products + (width - w) +
          BinaryJoltQed.Piop.Integer.Planner.constantForms block + 2) : Option ℕ) := by
  unfold sharedClassProducts sharedBlockOf
  simp only [not_lt.mpr hwidth, ↓reduceIte]
  rcases Planner.rectangleCost (mOpcodeAt i) 0 _ with _ | ⟨products, height⟩ <;> rfl

/-! ### The agreement -/

/-- **The header's shared count is the integer model's count on the shared layout.** It needs
no Xbigint class, some M class, capacities below `2^32`, and every present plan within the
common width.

Read `sharedFqMultiplications_eq_layoutProducts hbig hsome hcap hwidth`. Each premise rules out
a case where Rust fails and the integer model does not. -/
theorem sharedFqMultiplications_eq_layoutProducts {entries : Full.Epoch1.RecordEntries}
    {width logRecords : ℕ} (hbig : ∀ f : Fin 10, entries.capacityOf (.bigint f) = 0)
    (hsome : presentMClasses entries ≠ [])
    (hcap : ∀ i : Fin 13, entries.capacityOf (.m i) < 2 ^ 32)
    (hwidth : ∀ i ∈ presentMClasses entries,
      Nat.clog 2 (mOpcodeAt i).integerClass.logicalBits ≤ width) :
    sharedFqMultiplications entries width logRecords =
      Planner.layoutProducts (sharedLayoutOf entries width logRecords) := by
  set S := presentMClasses entries with hS
  have hopcodes : (S.map (Fin.castAdd 10)).mapM
      (fun c : Fin 23 => if h : c.val < 13 then some (⟨c.val, h⟩ : Fin 13) else none) = some S := by
    have := mapM_eq_some_map
      (fun c : Fin 23 => if h : c.val < 13 then some (⟨c.val, h⟩ : Fin 13) else none)
      (fun c => ⟨c.val % 13, Nat.mod_lt _ (by norm_num)⟩) (S.map (Fin.castAdd 10))
      (fun c hc => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        simp [Nat.mod_eq_of_lt i.isLt])
    rw [this, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id S]
    apply List.map_congr_left
    intro i _
    ext
    simp [Nat.mod_eq_of_lt i.isLt]
  have hprices := mapM_map_congr (sharedClassProducts width)
    (fun block => do
      let w := Nat.clog 2 block.opcode.integerClass.logicalBits
      let (products, _) ← Planner.rectangleCost block.opcode 0 w
      pure (products + (width - w) +
        BinaryJoltQed.Piop.Integer.Planner.constantForms block + 2))
    (sharedBlockOf entries) S (fun i hi => sharedClassProducts_eq entries i (hwidth i hi))
  have hnot : ((S.map (Fin.castAdd 10)).isEmpty) = false := by
    simpa [List.isEmpty_iff] using hsome
  have hcaps : ((S.map fun i => entries.capacityOf (.m i)).any (2 ^ 32 ≤ ·)) = false := by
    rw [List.any_eq_false]
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    simpa using hcap i
  have hE : List.foldl max 0 ((S.map (Fin.castAdd 10)).map fun c =>
      (_root_.BinaryJoltQed.Full.classDescriptor c).fqRows) =
      (sharedLayoutOf entries width logRecords).equationCount := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil S hsome
    simp only [sharedLayoutOf, MLayout.equationCount, liveBlocks_headerMCapacities, ← hS,
      List.map_map, foldl_max_eq, Nat.zero_max]
    have hrows : ((fun c => (_root_.BinaryJoltQed.Full.classDescriptor c).fqRows) ∘
        Fin.castAdd 10) = (fun block : Block => block.opcode.integerClass.equations.length) ∘
          sharedBlockOf entries := by
      funext j; exact (fqRows_eq j).1
    rw [hrows, max_eq_right]
    exact one_le_foldr_max (List.mem_map_of_mem hi) (fqRows_eq i).2
  unfold sharedFqMultiplications Planner.layoutProducts
  rw [requestClasses_of_noBigint hbig, presentOpcodes_sharedLayoutOf]
  simp only [← hS, hnot, hopcodes, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    Option.bind, hcaps]
  rw [hE]
  simp only [sharedLayoutOf, liveBlocks_headerMCapacities, ← hS]
  rw [hprices]
  congr 1
  funext prices
  show some _ = some _
  congr 1
  simp only [MLayout.capacities, List.getD_nil, List.map_map, Function.comp_def,
    headerMCapacities, mOpcodeAt_index, Planner.tileCharge, List.length_map]

end BinaryJoltQed.Spec.Full.Epoch1
