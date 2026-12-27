import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.RouterTerminal

/-!
# Native terminal of the reserved cycle host

The five router members use the epoch-1 RAM history and the reserved count
cells. The additional Advice opening is used by M. It does not change any of
the five native products.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalTerminal

open CrossingRegistration CrossingRegistration.IntegerHost
open private CrossingRegistration.IntegerHost.factors CrossingRegistration.IntegerHost.opening
  CrossingRegistration.IntegerHost.routers from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
open private Native.variant_ordinary Native.count_cell Native.enabled_word
  Native.ordinary_term Native.product_two Native.product_three from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RouterTerminal
open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge Reduce.Ports
open EvalContext (mleAt slice eqAt)
open Constraints.Run.Epoch1 (CrossingRow familyCount)
open private extend_eq extend_constant extend_add extend_scale extend_indicator from
  BinaryJoltQed.Piop.Router.Cycles.Proofs.OpeningValues
open private bridge_mle variant_distribute shift_source compare_source
  branch_source memory_digit from BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open private Configured.memory_pair from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Base.Products
open private initial_table from BinaryJoltQed.Piop.Integer.Bridge.Proofs.Bridge.Adapter

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {B : OracleBundle} (bridge : BridgeView B) (p : Placement (committedTable bridge))

/-- The optional count and increment cells follow the two reservation flags. -/
private theorem flags (frame : Spec.Epoch1.PlacedHeader) :
    (families frame).load.isSome = (portGeometry frame).occupied .load ∧
    (families frame).store.isSome = (portGeometry frame).occupied .store := by
  simp only [families, cycleFamilies, crossingLinks]
  cases (portGeometry frame).occupied .load <;>
    cases (portGeometry frame).occupied .store <;> exact ⟨rfl, rfl⟩

/-- The public class of a live rank identifies its reservation even on arbitrary sheets. -/
private theorem row_reserved (data : B.Data) (family : Straddle.Family)
    (row : CrossingRow) (mem : row ∈ (Placed.table p data family).live) :
    (portGeometry p.frame).occupied (if row.1.kind.isStore then .store else .load) =
      true := by
  unfold Straddle.Table.live at mem
  obtain ⟨i, hi, entry⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨flag, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp entry
  have kinds : ∀ p ∈ family.pairs,
      (if p.kind.isStore then StraddleFamily.store else .load) = family := by
    cases family <;> decide
  have reserved : i < p.frame.ranks family :=
    lt_of_lt_of_le (List.mem_range.mp hi) (p.frame.census_live_le_ranks family)
  change (portGeometry p.frame).occupied
    (if (family.pair flag).kind.isStore then .store else .load) = true
  rw [kinds (family.pair flag) (List.get_mem _ _)]
  exact bne_iff_ne.mpr (Nat.ne_zero_of_lt reserved)

/-- An absent family has no row at any cycle. -/
private theorem absent_count (data : B.Data) (store : Bool)
    (missing : (portGeometry p.frame).occupied (if store then .store else .load) ≠ true)
    {T : ℕ} (j : Fin T) : (familyCount (Placed.rows p data) store j : F128) = 0 := by
  have empty : ((Placed.rows p data).filter fun row =>
      row.2.cycle == j.val && row.1.kind.isStore == store) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro row h
    obtain ⟨mem, hit⟩ := List.mem_filter.mp h
    have kind := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2
    apply missing
    rw [← kind]
    rcases List.mem_append.mp mem with lo | st
    · exact row_reserved bridge p data .load row lo
    · exact row_reserved bridge p data .store row st
  simp only [familyCount, empty, List.length_nil, Nat.cast_zero]

/-- Only absent reservations suppress a count cell. A reserved but empty table
still has a cell whose actual interpolation is zero. -/
private theorem count_at (data : B.Data) (store : Bool)
    (x : Fin 10 → F128) (r : Fin bridge.admitted.logT → F128) (k : ℕ) (hk : k < 2 ^ 10) :
    mleAt r (fun j => mleAt x (fun s =>
      if s.val = k then familyCount (Placed.rows p data) store j else 0)) =
    (if (portGeometry p.frame).occupied (if store then .store else .load)
     then eqAt x k * mleAt r (familyCount (Placed.rows p data) store) else 0) := by
  have single (c : F128) : mleAt x (fun s => if s.val = k then c else 0) = eqAt x k * c := by
    rw [← extend_indicator x k hk]
    simp only [mleAt, Finset.sum_mul, mul_assoc, ite_mul, zero_mul, one_mul]
  simp only [single, extend_scale]
  by_cases active : (portGeometry p.frame).occupied (if store then .store else .load) = true
  · rw [ite_eq_left active]
  · rw [ite_eq_right active]
    simp only [show (familyCount (Placed.rows p data) store : Fin (2 ^ bridge.admitted.logT) → F128) =
      fun _ => 0 from funext (absent_count bridge p data store active), extend_constant, mul_zero]

/-- The two family counts add to the ordinary Variant source. -/
private theorem variant_split (input : Input bridge.admitted) (r : Fin bridge.admitted.logT → F128)
    (data : B.Data) (z : Bool) :
    let x := input.slotPoint
    let count := fun (store : Bool) (k : ℕ) =>
      if (portGeometry p.frame).occupied (if store then .store else .load)
      then eqAt (slice x 0 10) k * mleAt r (familyCount (Placed.rows p data) store) else 0
    mleAt r (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .variant))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z .variant i))) =
      mleAt r (cycleFactor bridge.admitted
        (Tables.source bridge.admitted.widths (fieldTable (bridge.trace data)) bridge.bytecode.pub .variant)
        (fun i => x (Router.Slots.sourceSlot true .variant i))) +
        (count false (64 * 13) + count true (64 * 14)) := by
  intro x count
  have pt : (fun i => x (Router.Slots.sourceSlot true .variant i)) = slice x 0 10 := by
    funext i; fin_cases i <;> rfl
  change mleAt r (cycleFactor bridge.admitted (Constraints.Run.Epoch1.source bridge.admitted.widths
    (fieldTable (bridge.trace data)) (Placed.rows p data) bridge.bytecode.pub true
    ((portGeometry p.frame).occupied .load) .variant)
    (fun i => x (Router.Slots.sourceSlot true .variant i))) = _
  unfold cycleFactor
  erw [pt]
  simp only [Constraints.Run.Epoch1.source, Constraints.Run.sourceBits, Tables.LaneRouter.sourceBits,
    count, extend_add, count_at bridge p data false _ r (64 * 13) (by decide),
    count_at bridge p data true _ r (64 * 14) (by decide), add_assoc]

/-- Variant uses the two count indices of the same ten-bit address as the ordinary source.
`crates/binary-jolt-verifier/src/public/routes/source_list.rs::VARIANT_COUNT_SOURCES` -/
private theorem variant_at (input : Input bridge.admitted) (r : Fin bridge.admitted.logT → F128)
    (data : B.Data) (z : Bool) :
    let x := input.slotPoint
    let v := (CrossingRegistration.IntegerHost.opening bridge p input r data).cells
    let count := eqAt (slice x 0 10)
    mleAt r (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .variant))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z .variant i))) =
      (∑ n, variantWordWeight x n * variantWordValues v.base n) +
        v.base.variantBits + variantOneWeight x +
        ((if h : (families p.frame).load.isSome then count (64 * 13) * v.loadCount h
          else 0) +
         (if h : (families p.frame).store.isSome then count (64 * 14) * v.storeCount h
          else 0)) := by
  intro x v count
  have hl : (families p.frame).load.isSome =
      (portGeometry p.frame).occupied .load := (flags p.frame).1
  have hs : (families p.frame).store.isSome =
      (portGeometry p.frame).occupied .store := (flags p.frame).2
  let ram := tableAt bridge.admitted (Constraints.Run.Epoch1.ramRead bridge.admitted.widths
    (fieldTable (bridge.trace data)) (Placed.rows p data) bridge.bytecode.pub) (slice x 0 6) r
  refine (variant_split bridge p input r data z).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact Native.variant_ordinary bridge.bytecode x r (bridge.trace data) ram
  · exact congrArg₂ (· + ·)
      (Native.count_cell hl (count (64 * 13)) (mleAt r (familyCount (Placed.rows p data) false))
        v.loadCount (fun _ => rfl))
      (Native.count_cell hs (count (64 * 14)) (mleAt r (familyCount (Placed.rows p data) true))
        v.storeCount (fun _ => rfl))

/-- At width seven, slot 9 chooses between the updated RAM history and RdPre.
No address in this cube selects word two. -/
private theorem memory_narrow_at (input : Input bridge.admitted) (r : Fin bridge.admitted.logT → F128)
    (data : B.Data) :
    let x := input.slotPoint
    let v := (CrossingRegistration.IntegerHost.opening bridge p input r data).cells.base
    mleAt r (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub false ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .memory))
      (fun i => input.slotPoint (Router.Slots.sourceSlot false .memory i))) =
      memoryWordWeight x 0 * v.ramRead + memoryWordWeight x 1 * v.rdPre := by
  intro x v
  let y := slice x 9 1
  have pt : (fun i => x (Router.Slots.sourceSlot false .memory i)) =
      Fin.append (slice x 0 6) y := by funext i; fin_cases i <;> rfl
  let bits := fieldTable (bridge.trace data)
  let load := (portGeometry p.frame).occupied .load
  let ram := Constraints.Run.Epoch1.ramRead bridge.admitted.widths bits (Placed.rows p data) bridge.bytecode.pub
  let rd := Tables.rdPre bridge.admitted.widths bits bridge.bytecode.pub
  let word := fun (t : Fin 64 → Fin (2 ^ bridge.admitted.logT) → F128) (j : Fin (2 ^ bridge.admitted.logT)) =>
    mleAt (slice x 0 6) fun a => t a j
  have digit (j : Fin (2 ^ bridge.admitted.logT)) :
      mleAt (Fin.append (slice x 0 6) y) (fun s =>
        Constraints.Run.Epoch1.source bridge.admitted.widths bits (Placed.rows p data) bridge.bytecode.pub
          false load .memory s j) =
      eqAt y 0 * word ram j + eqAt y 1 * word rd j := by
    refine Eq.trans ?_ (Configured.memory_pair (slice x 0 6) y (fun a => ram a j) (fun a => rd a j))
    apply congrArg (mleAt _)
    funext s
    have small : s.val < 128 := s.isLt
    simp only [Constraints.Run.Epoch1.source, ram, rd, show s.val / 64 ≠ 2 by omega,
      false_and, ↓reduceIte]
  change mleAt r (cycleFactor bridge.admitted
    (Constraints.Run.Epoch1.source bridge.admitted.widths bits (Placed.rows p data) bridge.bytecode.pub
      false load .memory) (fun i => x (Router.Slots.sourceSlot false .memory i))) = _
  unfold cycleFactor
  erw [pt]
  refine (congrArg (mleAt r) (funext digit)).trans ?_
  simp only [extend_add, extend_scale]
  rfl

/-- The wide Memory selector has the load increment at address two. -/
private theorem memory_wide_at (input : Input bridge.admitted) (r : Fin bridge.admitted.logT → F128)
    (data : B.Data) :
    let x := input.slotPoint
    let v := (CrossingRegistration.IntegerHost.opening bridge p input r data).cells
    let y := slice x 9 2
    mleAt r (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub true ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .memory))
      (fun i => input.slotPoint (Router.Slots.sourceSlot true .memory i))) =
      eqAt y 0 * v.base.ramRead + eqAt y 1 * v.base.rdPre + eqAt y 2 * v.incrementValue := by
  intro x v y
  have pt : (fun i => x (Router.Slots.sourceSlot true .memory i)) =
      Fin.append (slice x 0 6) y := by funext i; fin_cases i <;> rfl
  let bits := fieldTable (bridge.trace data)
  let load := (portGeometry p.frame).occupied .load
  let ram := Constraints.Run.Epoch1.ramRead bridge.admitted.widths bits (Placed.rows p data) bridge.bytecode.pub
  let rd := Tables.rdPre bridge.admitted.widths bits bridge.bytecode.pub
  let inc := Tables.incTable bits
  let word := fun (t : Fin 64 → Fin (2 ^ bridge.admitted.logT) → F128) (j : Fin (2 ^ bridge.admitted.logT)) =>
    mleAt (slice x 0 6) fun a => t a j
  have digit (j : Fin (2 ^ bridge.admitted.logT)) :
      mleAt (Fin.append (slice x 0 6) y) (fun s =>
        Constraints.Run.Epoch1.source bridge.admitted.widths bits (Placed.rows p data) bridge.bytecode.pub
          true load .memory s j) =
      eqAt y 0 * word ram j + eqAt y 1 * word rd j + eqAt y 2 *
        mleAt (slice x 0 6) (fun a => if load then inc a j else 0) := by
    refine Eq.trans ?_ (memory_digit (slice x 0 6) y (fun a => ram a j) (fun a => rd a j)
      (fun a => if load then inc a j else 0))
    apply congrArg (mleAt _)
    funext s
    simp only [Constraints.Run.Epoch1.source, ite_and, ram, rd, inc]
  have hl : (families p.frame).load.isSome = load :=
    (flags p.frame).1
  have cell : v.incrementValue =
      (if load then tableAt bridge.admitted inc (slice x 0 6) r else 0) := by
    rw [← hl]
    unfold CycleValues.incrementValue
    by_cases h : (families p.frame).load.isSome = true <;>
      simp only [h, ↓reduceIte, ↓reduceDIte] <;> rfl
  change mleAt r (cycleFactor bridge.admitted
    (Constraints.Run.Epoch1.source bridge.admitted.widths bits (Placed.rows p data) bridge.bytecode.pub
      true load .memory) (fun i => x (Router.Slots.sourceSlot true .memory i))) = _
  unfold cycleFactor
  erw [pt]
  rw [cell]
  refine (congrArg (mleAt r) (funext digit)).trans ?_
  simp only [extend_add, extend_scale]
  rw [Native.enabled_word bridge.admitted (slice x 0 6) r inc load]
  rfl

section Lanes

variable (input : Input bridge.admitted) (point : Fin bridge.admitted.logT → F128)
    (data : B.Data) (z : Bool)

/-- Variant includes both count cells before applying its selector. -/
private theorem variant_product :
    let index : Fin 5 := 0
    let router := memberCatalogueRouter index
    let sel := selectors bridge.bytecode input.slotPoint (bridge.trace data) router.toLane
    let weight := Protocol.eq input.outerCyclePoint point
    weight * mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane router))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z router i))) *
      mleAt point (sel 0) * mleAt point (sel 1) * mleAt point (sel 2) =
      weight * Configured.routerTerm z input.slotPoint (CrossingRegistration.IntegerHost.opening bridge p input point data).cells index := by
  intro index router sel weight
  let v := (CrossingRegistration.IntegerHost.opening bridge p input point data).cells
  let w := Protocol.eq input.outerCyclePoint point
  change w * mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .variant))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z .variant i))) * v.base.variant *
    mleAt point (fun _ => 1) * mleAt point (fun _ => 1) =
    w * Configured.routerTerm z input.slotPoint v 0
  rw [Native.ordinary_term _ _ _ 0 (by decide), variant_at bridge p, extend_constant, mul_one, mul_one]
  exact variant_distribute _ _ _ _

/-- Shift uses the second operand and the selected position. -/
private theorem shift_product :
    let index : Fin 5 := 1
    let router := memberCatalogueRouter index
    let sel := selectors bridge.bytecode input.slotPoint (bridge.trace data) router.toLane
    let weight := Protocol.eq input.outerCyclePoint point
    weight * mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane router))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z router i))) *
      mleAt point (sel 0) * mleAt point (sel 1) * mleAt point (sel 2) =
      weight * Configured.routerTerm z input.slotPoint (CrossingRegistration.IntegerHost.opening bridge p input point data).cells index := by
  intro index router sel weight
  let v := (CrossingRegistration.IntegerHost.opening bridge p input point data).cells
  let w := Protocol.eq input.outerCyclePoint point
  have src : mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .shift))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z .shift i))) = v.base.rs2 :=
    shift_source bridge.bytecode input.slotPoint point (bridge.trace data) [] true
  change w * mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .shift))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z .shift i))) * v.base.pos0 *
    v.base.pos1 * v.base.shiftKind = w * Configured.routerTerm z input.slotPoint v 1
  rw [Native.ordinary_term _ _ _ 1 (by decide), src]
  exact Native.product_three _ _ _ _ _

/-- The memory width determines whether the increment is addressable. -/
private theorem memory_product :
    let index : Fin 5 := 2
    let router := memberCatalogueRouter index
    let sel := selectors bridge.bytecode input.slotPoint (bridge.trace data) router.toLane
    let weight := Protocol.eq input.outerCyclePoint point
    weight * mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane router))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z router i))) *
      mleAt point (sel 0) * mleAt point (sel 1) * mleAt point (sel 2) =
      weight * Configured.routerTerm z input.slotPoint (CrossingRegistration.IntegerHost.opening bridge p input point data).cells index := by
  intro index router sel weight
  let v := (CrossingRegistration.IntegerHost.opening bridge p input point data).cells
  let w := Protocol.eq input.outerCyclePoint point
  change w * mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .memory))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z .memory i))) * v.base.pos0 *
    v.base.accessKind * mleAt point (fun _ => 1) = w * Configured.routerTerm z input.slotPoint v 2
  rw [extend_constant]
  cases z with
  | false =>
    rw [memory_narrow_at bridge p]
    exact Native.product_two _ _ _ _
  | true =>
    rw [memory_wide_at bridge p]
    exact Native.product_two _ _ _ _

/-- The comparison selectors use both operand words and the immediate. -/
private theorem compare_product :
    let index : Fin 5 := 3
    let router := memberCatalogueRouter index
    let sel := selectors bridge.bytecode input.slotPoint (bridge.trace data) router.toLane
    let weight := Protocol.eq input.outerCyclePoint point
    weight * mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane router))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z router i))) *
      mleAt point (sel 0) * mleAt point (sel 1) * mleAt point (sel 2) =
      weight * Configured.routerTerm z input.slotPoint (CrossingRegistration.IntegerHost.opening bridge p input point data).cells index := by
  intro index router sel weight
  let x := input.slotPoint
  let v := (CrossingRegistration.IntegerHost.opening bridge p input point data).cells
  let w := Protocol.eq input.outerCyclePoint point
  have src : mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .compare))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z .compare i))) =
      compareWordWeight x 0 * v.base.rs1 + compareWordWeight x 1 * v.base.rs2 +
        compareWordWeight x 2 * v.base.imm + compareOneWeight x :=
    compare_source bridge.bytecode x point (bridge.trace data) [] true
  change w * mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .compare))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z .compare i))) * v.base.pos0 *
    v.base.pos1 * v.base.keyKind = w * Configured.routerTerm z x v 3
  rw [Native.ordinary_term _ _ _ 3 (by decide), src]
  exact Native.product_three _ _ _ _ _

/-- The branch selector uses the two candidate program counters. -/
private theorem branch_product :
    let index : Fin 5 := 4
    let router := memberCatalogueRouter index
    let sel := selectors bridge.bytecode input.slotPoint (bridge.trace data) router.toLane
    let weight := Protocol.eq input.outerCyclePoint point
    weight * mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane router))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z router i))) *
      mleAt point (sel 0) * mleAt point (sel 1) * mleAt point (sel 2) =
      weight * Configured.routerTerm z input.slotPoint (CrossingRegistration.IntegerHost.opening bridge p input point data).cells index := by
  intro index router sel weight
  let x := input.slotPoint
  let v := (CrossingRegistration.IntegerHost.opening bridge p input point data).cells
  let w := Protocol.eq input.outerCyclePoint point
  have src : mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .branch))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z .branch i))) =
      branchWordWeight x 0 * v.base.fallThroughPC + branchWordWeight x 1 * v.base.pcPlusImm :=
    branch_source bridge.bytecode x point (bridge.trace data) [] true
  change w * mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub z ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane .branch))
      (fun i => input.slotPoint (Router.Slots.sourceSlot z .branch i))) * v.base.branch *
    v.base.shouldBranch * mleAt point (fun _ => 1) = w * Configured.routerTerm z x v 4
  rw [Native.ordinary_term _ _ _ 4 (by decide), src, extend_constant]
  exact Native.product_two _ _ _ _

end Lanes

/-- Each product uses the source and three selectors at the slot point of this input.
All five factors are extended separately to the common cycle point.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::term` -/
private theorem router_product (input : Input bridge.admitted) (point : Fin bridge.admitted.logT → F128)
    (data : B.Data) (index : Fin 5) :
    let f := CrossingRegistration.IntegerHost.factors bridge p input index data
    mleAt point (f 0) * mleAt point (f 1) * mleAt point (f 2) *
      mleAt point (f 3) * mleAt point (f 4) =
      Protocol.eq input.outerCyclePoint point * Configured.routerTerm
        bridge.bytecode.configuration.zicclsm input.slotPoint (CrossingRegistration.IntegerHost.opening bridge p input point data).cells
          index := by
  intro f
  let router := memberCatalogueRouter index
  let sel := selectors bridge.bytecode input.slotPoint (bridge.trace data) router.toLane
  change mleAt point (equalityTable bridge.admitted input.outerCyclePoint) *
    mleAt point (cycleFactor bridge.admitted
      (Constraints.Run.Epoch1.source bridge.admitted.widths (fieldTable (bridge.trace data))
        (Placed.rows p data) bridge.bytecode.pub bridge.bytecode.configuration.zicclsm ((portGeometry p.frame).occupied .load)
        (Protocol.Router.toLane router))
      (fun i => input.slotPoint (Router.Slots.sourceSlot bridge.bytecode.configuration.zicclsm router i))) *
    mleAt point (sel 0) * mleAt point (sel 1) * mleAt point (sel 2) = _
  have he : mleAt point (equalityTable bridge.admitted input.outerCyclePoint) =
      Protocol.eq input.outerCyclePoint point := extend_eq _ _
  rw [he]
  fin_cases index
  · exact variant_product bridge p input point data _
  · exact shift_product bridge p input point data _
  · exact memory_product bridge p input point data _
  · exact compare_product bridge p input point data _
  · exact branch_product bridge p input point data _

open CPoly in
/-- The checked host evaluates the five native terms at the common cycle point. -/
private theorem terminal (front : IntegerLayout p) (fit : BridgeShape p)
    (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route) (cov : Coverage bridge) (xs : Selections p.frame) :
    (CoveredCycles.joined front fit π ρ cov xs).toJoinHost.native.batch.toMemberBatch.TerminalAgrees := by
  let gs := CoveredCycles.gathers front π ρ cov xs
  change (CrossingRegistration.IntegerHost.routers bridge p gs).toMemberBatch.TerminalAgrees
  intro linked point values data reported index
  let input := inputOf bridge.admitted p.frame gs linked.statement
  change values = CrossingRegistration.IntegerHost.opening bridge p input point data at reported
  subst values
  refine (router_product bridge p input point data index).symm.trans ?_
  change _ = (Router.Cycles.cycleProduct (FixedCycleCoordinates.initial bridge.admitted)
    (CrossingRegistration.IntegerHost.factors bridge p input index data)).eval point
  simp only [Router.Cycles.cycleProduct, restrictedCycleTable, FixedCycleCoordinates.initial,
    CMvPolynomial.eval_mul, initial_table, bridge_mle]

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalTerminal
