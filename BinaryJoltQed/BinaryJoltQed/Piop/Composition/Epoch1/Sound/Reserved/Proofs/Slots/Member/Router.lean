import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.RouterTerminal

/-!
# The five cycle routers with a reserved table

The M provider adds an Advice cell to the native opening. The five router
members use the original trace and the two lists of placed rows. Variant
counts both families and Memory uses the same rows for the RAM history.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberRouter

open CrossingRegistration
open private IntegerHost.opening IntegerHost.routers IntegerHost.factors from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
open private Native.variant_ordinary Native.count_cell Native.enabled_word Native.ordinary_term Native.product_two Native.product_three from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RouterTerminal
open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge Reduce.Ports
open EvalContext (mleAt slice eqAt)
open Constraints.Run.Epoch1 (CrossingRow familyCount)
open private extend_eq extend_constant extend_add extend_scale extend_indicator from
  BinaryJoltQed.Piop.Router.Cycles.Proofs.OpeningValues
open private bridge_mle variant_distribute shift_source compare_source branch_source memory_digit from
  BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open private Configured.memory_pair from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Base.Products
open private initial_table from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.Bridge.Adapter

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {B : OracleBundle} {b : BridgeView B} (placement : Placement (committedTable b))

/-- The public class of a live rank identifies its reservation even on arbitrary sheets. -/
private theorem row_reserved (data : B.Data) (family : Straddle.Family)
    (row : CrossingRow) (mem : row ∈ (Placed.table placement data family).live) :
    (portGeometry placement.frame).occupied (if row.1.kind.isStore then .store else .load) =
      true := by
  unfold Straddle.Table.live at mem
  obtain ⟨i, hi, entry⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨flag, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp entry
  have kinds : ∀ p ∈ family.pairs,
      (if p.kind.isStore then StraddleFamily.store else .load) = family := by
    cases family <;> decide
  have reserved : i < placement.frame.ranks family :=
    lt_of_lt_of_le (List.mem_range.mp hi) (placement.frame.census_live_le_ranks family)
  change (portGeometry placement.frame).occupied
    (if (family.pair flag).kind.isStore then .store else .load) = true
  rw [kinds (family.pair flag) (List.get_mem _ _)]
  exact bne_iff_ne.mpr (Nat.ne_zero_of_lt reserved)

/-- The count table of an unreserved family vanishes. -/
private theorem absent_count (data : B.Data) (store : Bool)
    (missing : (portGeometry placement.frame).occupied (if store then .store else .load) ≠ true)
    {T : ℕ} (j : Fin T) : (familyCount (Placed.rows placement data) store j : F128) = 0 := by
  have empty : ((Placed.rows placement data).filter fun row =>
      row.2.cycle == j.val && row.1.kind.isStore == store) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro row h
    obtain ⟨mem, hit⟩ := List.mem_filter.mp h
    have kind := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2
    apply missing
    rw [← kind]
    rcases List.mem_append.mp mem with lo | st
    · exact row_reserved placement data .load row lo
    · exact row_reserved placement data .store row st
  simp only [familyCount, empty, List.length_nil, Nat.cast_zero]

/-- Only absent reservations suppress a count cell. A reserved but empty table
still has a cell whose actual interpolation is zero. -/
private theorem count_at (data : B.Data) (store : Bool)
    (x : Fin 10 → F128) (r : Fin b.admitted.logT → F128) (k : ℕ) (hk : k < 2 ^ 10) :
    mleAt r (fun j => mleAt x (fun s =>
      if s.val = k then familyCount (Placed.rows placement data) store j else 0)) =
    (if (portGeometry placement.frame).occupied (if store then .store else .load)
     then eqAt x k * mleAt r (familyCount (Placed.rows placement data) store) else 0) := by
  have single (c : F128) : mleAt x (fun s => if s.val = k then c else 0) = eqAt x k * c := by
    rw [← extend_indicator x k hk]
    simp only [mleAt, Finset.sum_mul, mul_assoc, ite_mul, zero_mul, one_mul]
  simp only [single, extend_scale]
  by_cases active : (portGeometry placement.frame).occupied (if store then .store else .load) = true
  · rw [ite_eq_left active]
  · rw [ite_eq_right active]
    simp only [show (familyCount (Placed.rows placement data) store : Fin (2 ^ b.admitted.logT) → F128) =
      fun _ => 0 from funext (absent_count placement data store active), extend_constant, mul_zero]

local notation "sourceAt" => (fun (input : Input b.admitted) (data : B.Data)
    (z : Bool) (router : Protocol.Router) =>
  cycleFactor b.admitted (Constraints.Run.Epoch1.source b.admitted.widths (fieldTable (b.trace data))
    (Placed.rows placement data) b.bytecode.pub z
    (PortGeometry.occupied (portGeometry placement.frame) Straddle.Family.load)
    (Protocol.Router.toLane router)) (fun i => Input.slotPoint input (Router.Slots.sourceSlot z router i)))

/-- The final two variant words interpolate the crossing counts. -/
private theorem variant_split (input : Input b.admitted) (r : Fin b.admitted.logT → F128)
    (data : B.Data) (z : Bool) :
    let x := input.slotPoint
    let count := fun (store : Bool) (k : ℕ) =>
      if (portGeometry placement.frame).occupied (if store then .store else .load)
      then eqAt (slice x 0 10) k * mleAt r (familyCount (Placed.rows placement data) store) else 0
    mleAt r (sourceAt input data z .variant) =
      mleAt r (cycleFactor b.admitted
        (Tables.source b.admitted.widths (fieldTable (b.trace data)) b.bytecode.pub .variant)
        (fun i => x (Router.Slots.sourceSlot true .variant i))) +
        (count false (64 * 13) + count true (64 * 14)) := by
  intro x count
  have pt : (fun i => x (Router.Slots.sourceSlot true .variant i)) = slice x 0 10 := by
    funext i; fin_cases i <;> rfl
  change mleAt r (cycleFactor b.admitted (Constraints.Run.Epoch1.source b.admitted.widths
    (fieldTable (b.trace data)) (Placed.rows placement data) b.bytecode.pub true
    ((portGeometry placement.frame).occupied .load) .variant)
    (fun i => x (Router.Slots.sourceSlot true .variant i))) = _
  unfold cycleFactor
  erw [pt]
  simp only [Constraints.Run.Epoch1.source, Constraints.Run.sourceBits, Tables.LaneRouter.sourceBits,
    count, extend_add, count_at placement data false _ r (64 * 13) (by decide),
    count_at placement data true _ r (64 * 14) (by decide), add_assoc]

/-- Variant uses the two count indices of the same ten-bit address as the ordinary source.
`crates/binary-jolt-verifier/src/public/routes/source_list.rs::VARIANT_COUNT_SOURCES` -/
private theorem variant_at (input : Input b.admitted) (r : Fin b.admitted.logT → F128)
    (data : B.Data) (z : Bool) :
    let x := input.slotPoint
    let v := (IntegerHost.opening b placement input r data).cells
    let count := eqAt (slice x 0 10)
    mleAt r (sourceAt input data z .variant) =
      (∑ n, variantWordWeight x n * variantWordValues v.base n) +
        v.base.variantBits + variantOneWeight x +
        ((if h : ((families placement.frame).load).isSome then count (64 * 13) * v.loadCount h
          else 0) +
         (if h : ((families placement.frame).store).isSome then count (64 * 14) * v.storeCount h
          else 0)) := by
  intro x v count
  have hl : ((families placement.frame).load).isSome =
      (portGeometry placement.frame).occupied .load := by
    simp only [families, cycleFamilies, crossingLinks]
    cases (portGeometry placement.frame).occupied .load <;> rfl
  have hs : ((families placement.frame).store).isSome =
      (portGeometry placement.frame).occupied .store := by
    simp only [families, cycleFamilies, crossingLinks]
    cases (portGeometry placement.frame).occupied .store <;> rfl
  let ram := tableAt b.admitted (Constraints.Run.Epoch1.ramRead b.admitted.widths
    (fieldTable (b.trace data)) (Placed.rows placement data) b.bytecode.pub) (slice x 0 6) r
  refine (variant_split placement input r data z).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact Native.variant_ordinary b.bytecode x r (b.trace data) ram
  · exact congrArg₂ (· + ·)
      (Native.count_cell hl (count (64 * 13)) (mleAt r (familyCount (Placed.rows placement data) false))
        v.loadCount (fun _ => rfl))
      (Native.count_cell hs (count (64 * 14)) (mleAt r (familyCount (Placed.rows placement data) true))
        v.storeCount (fun _ => rfl))

/-- At width seven, slot 9 chooses between the updated RAM history and RdPre.
No address in this cube selects word two. -/
private theorem memory_narrow_at (input : Input b.admitted) (r : Fin b.admitted.logT → F128)
    (data : B.Data) :
    let x := input.slotPoint
    let v := (IntegerHost.opening b placement input r data).cells.base
    mleAt r (sourceAt input data false .memory) =
      memoryWordWeight x 0 * v.ramRead + memoryWordWeight x 1 * v.rdPre := by
  intro x v
  let y := slice x 9 1
  have pt : (fun i => x (Router.Slots.sourceSlot false .memory i)) =
      Fin.append (slice x 0 6) y := by funext i; fin_cases i <;> rfl
  let bits := fieldTable (b.trace data)
  let load := (portGeometry placement.frame).occupied .load
  let ram := Constraints.Run.Epoch1.ramRead b.admitted.widths bits (Placed.rows placement data) b.bytecode.pub
  let rd := Tables.rdPre b.admitted.widths bits b.bytecode.pub
  let word := fun (t : Fin 64 → Fin (2 ^ b.admitted.logT) → F128) (j : Fin (2 ^ b.admitted.logT)) =>
    mleAt (slice x 0 6) fun a => t a j
  have digit (j : Fin (2 ^ b.admitted.logT)) :
      mleAt (Fin.append (slice x 0 6) y) (fun s =>
        Constraints.Run.Epoch1.source b.admitted.widths bits (Placed.rows placement data) b.bytecode.pub
          false load .memory s j) =
      eqAt y 0 * word ram j + eqAt y 1 * word rd j := by
    refine Eq.trans ?_ (Configured.memory_pair (slice x 0 6) y (fun a => ram a j) (fun a => rd a j))
    apply congrArg (mleAt _)
    funext s
    have small : s.val < 128 := s.isLt
    simp only [Constraints.Run.Epoch1.source, ram, rd, show s.val / 64 ≠ 2 by omega,
      false_and, ↓reduceIte]
  change mleAt r (cycleFactor b.admitted
    (Constraints.Run.Epoch1.source b.admitted.widths bits (Placed.rows placement data) b.bytecode.pub
      false load .memory) (fun i => x (Router.Slots.sourceSlot false .memory i))) = _
  unfold cycleFactor
  erw [pt]
  refine (congrArg (mleAt r) (funext digit)).trans ?_
  simp only [extend_add, extend_scale]
  rfl

/-- At width eight, slots 9 and 10 select the optional third word. The wire includes
that word exactly for a load reservation, independently of the store count.
`crates/binary-jolt-verifier/src/claims/router_cycle.rs::RouterCycleMemorySymbolic` -/
private theorem memory_wide_at (input : Input b.admitted) (r : Fin b.admitted.logT → F128)
    (data : B.Data) :
    let x := input.slotPoint
    let v := (IntegerHost.opening b placement input r data).cells
    let y := slice x 9 2
    mleAt r (sourceAt input data true .memory) =
      eqAt y 0 * v.base.ramRead + eqAt y 1 * v.base.rdPre + eqAt y 2 * v.incrementValue := by
  intro x v y
  have pt : (fun i => x (Router.Slots.sourceSlot true .memory i)) =
      Fin.append (slice x 0 6) y := by funext i; fin_cases i <;> rfl
  let bits := fieldTable (b.trace data)
  let load := (portGeometry placement.frame).occupied .load
  let ram := Constraints.Run.Epoch1.ramRead b.admitted.widths bits (Placed.rows placement data) b.bytecode.pub
  let rd := Tables.rdPre b.admitted.widths bits b.bytecode.pub
  let inc := Tables.incTable bits
  let word := fun (t : Fin 64 → Fin (2 ^ b.admitted.logT) → F128) (j : Fin (2 ^ b.admitted.logT)) =>
    mleAt (slice x 0 6) fun a => t a j
  have digit (j : Fin (2 ^ b.admitted.logT)) :
      mleAt (Fin.append (slice x 0 6) y) (fun s =>
        Constraints.Run.Epoch1.source b.admitted.widths bits (Placed.rows placement data) b.bytecode.pub
          true load .memory s j) =
      eqAt y 0 * word ram j + eqAt y 1 * word rd j + eqAt y 2 *
        mleAt (slice x 0 6) (fun a => if load then inc a j else 0) := by
    refine Eq.trans ?_ (memory_digit (slice x 0 6) y (fun a => ram a j) (fun a => rd a j)
      (fun a => if load then inc a j else 0))
    apply congrArg (mleAt _)
    funext s
    simp only [Constraints.Run.Epoch1.source, ite_and, ram, rd, inc]
  have hl : ((families placement.frame).load).isSome = load := by
    simp only [families, cycleFamilies, crossingLinks, load]
    cases (portGeometry placement.frame).occupied .load <;> rfl
  have cell : v.incrementValue =
      (if load then tableAt b.admitted inc (slice x 0 6) r else 0) := by
    rw [← hl]
    unfold CycleValues.incrementValue
    by_cases h : ((families placement.frame).load).isSome = true <;>
      simp only [h, ↓reduceIte, ↓reduceDIte] <;> rfl
  change mleAt r (cycleFactor b.admitted
    (Constraints.Run.Epoch1.source b.admitted.widths bits (Placed.rows placement data) b.bytecode.pub
      true load .memory) (fun i => x (Router.Slots.sourceSlot true .memory i))) = _
  unfold cycleFactor
  erw [pt]
  rw [cell]
  refine (congrArg (mleAt r) (funext digit)).trans ?_
  simp only [extend_add, extend_scale]
  rw [Native.enabled_word b.admitted (slice x 0 6) r inc load]
  rfl

/-- After separating out the equality factor the remaining product is the
selected router term, with the memory width fixed by the public program. -/
private theorem lane_product (input : Input b.admitted) (point : Fin b.admitted.logT → F128)
    (data : B.Data) (z : Bool) (index : Fin 5) :
  let router := memberCatalogueRouter index
  let sel := selectors b.bytecode input.slotPoint (b.trace data) router.toLane
  let weight := Protocol.eq input.outerCyclePoint point
  let opening := IntegerHost.opening b placement input point data
  weight * mleAt point (sourceAt input data z router) *
    mleAt point (sel 0) * mleAt point (sel 1) * mleAt point (sel 2) =
    weight * Configured.routerTerm z input.slotPoint opening.cells index := by
  let v := (IntegerHost.opening b placement input point data).cells
  let w := Protocol.eq input.outerCyclePoint point
  fin_cases index
  · change w * mleAt point (sourceAt input data z .variant) * v.base.variant *
      mleAt point (fun _ => 1) * mleAt point (fun _ => 1) =
      w * Configured.routerTerm z input.slotPoint v 0
    rw [Native.ordinary_term _ _ _ 0 (by decide), variant_at placement, extend_constant, mul_one, mul_one]
    exact variant_distribute _ _ _ _
  · have src : mleAt point (sourceAt input data z .shift) = v.base.rs2 :=
      shift_source b.bytecode input.slotPoint point (b.trace data) [] true
    change w * mleAt point (sourceAt input data z .shift) * v.base.pos0 *
      v.base.pos1 * v.base.shiftKind = w * Configured.routerTerm z input.slotPoint v 1
    rw [Native.ordinary_term _ _ _ 1 (by decide), src]
    exact Native.product_three _ _ _ _ _
  · change w * mleAt point (sourceAt input data z .memory) * v.base.pos0 *
      v.base.accessKind * mleAt point (fun _ => 1) = w * Configured.routerTerm z input.slotPoint v 2
    rw [extend_constant]
    cases z with
    | false =>
      rw [memory_narrow_at placement]
      exact Native.product_two _ _ _ _
    | true =>
      rw [memory_wide_at placement]
      exact Native.product_two _ _ _ _
  · let x := input.slotPoint
    have src : mleAt point (sourceAt input data z .compare) =
        compareWordWeight x 0 * v.base.rs1 + compareWordWeight x 1 * v.base.rs2 +
          compareWordWeight x 2 * v.base.imm + compareOneWeight x :=
      compare_source b.bytecode x point (b.trace data) [] true
    change w * mleAt point (sourceAt input data z .compare) * v.base.pos0 *
      v.base.pos1 * v.base.keyKind = w * Configured.routerTerm z x v 3
    rw [Native.ordinary_term _ _ _ 3 (by decide), src]
    exact Native.product_three _ _ _ _ _
  · let x := input.slotPoint
    have src : mleAt point (sourceAt input data z .branch) =
        branchWordWeight x 0 * v.base.fallThroughPC + branchWordWeight x 1 * v.base.pcPlusImm :=
      branch_source b.bytecode x point (b.trace data) [] true
    change w * mleAt point (sourceAt input data z .branch) * v.base.branch *
      v.base.shouldBranch * mleAt point (fun _ => 1) = w * Configured.routerTerm z x v 4
    rw [Native.ordinary_term _ _ _ 4 (by decide), src, extend_constant]
    exact Native.product_two _ _ _ _

/-- The product of the five extended factors equals the weighted router term. The first factor
is the equality table of the outer cycle point. Its extension is the cycle equality
`Protocol.eq input.outerCyclePoint point`. The other four are the source and three selectors at
the slot point of this input. They give the router term `Configured.routerTerm` of the opening.
All five factors are extended separately to the common cycle point.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::term` -/
theorem router_product (input : Input b.admitted) (point : Fin b.admitted.logT → F128)
    (data : B.Data) (index : Fin 5) :
    let f := IntegerHost.factors b placement input index data
    mleAt point (f 0) * mleAt point (f 1) * mleAt point (f 2) *
      mleAt point (f 3) * mleAt point (f 4) =
      Protocol.eq input.outerCyclePoint point * Configured.routerTerm
        b.bytecode.configuration.zicclsm input.slotPoint (IntegerHost.opening b placement input point data).cells
          index := by
  intro f
  let router := memberCatalogueRouter index
  let sel := selectors b.bytecode input.slotPoint (b.trace data) router.toLane
  change mleAt point (equalityTable b.admitted input.outerCyclePoint) *
    mleAt point (sourceAt input data b.bytecode.configuration.zicclsm router) *
    mleAt point (sel 0) * mleAt point (sel 1) * mleAt point (sel 2) = _
  have he : mleAt point (equalityTable b.admitted input.outerCyclePoint) =
      Protocol.eq input.outerCyclePoint point := extend_eq _ _
  rw [he]
  exact lane_product placement input point data _ index

open CPoly in
/-- The native part of the reserved host satisfies the terminal contract before
the optional gather and key members are attached. No input or link truth is required. -/
theorem routers_terminal (gs : List (Router.Slots.Virtual.RoutedGather B)) :
    (IntegerHost.routers b placement gs).toMemberBatch.TerminalAgrees := by
  intro linked point values data reported index
  let input := inputOf b.admitted placement.frame gs linked.statement
  change values = IntegerHost.opening b placement input point data at reported
  subst values
  refine (router_product placement input point data index).symm.trans ?_
  change _ = (Router.Cycles.cycleProduct (FixedCycleCoordinates.initial b.admitted)
    (IntegerHost.factors b placement input index data)).eval point
  simp only [Router.Cycles.cycleProduct, restrictedCycleTable, FixedCycleCoordinates.initial,
    CMvPolynomial.eval_mul, initial_table, bridge_mle]

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberRouter
