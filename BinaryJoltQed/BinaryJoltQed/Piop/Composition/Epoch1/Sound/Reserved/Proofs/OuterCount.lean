import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.OuterPrice
import BinaryJoltQed.Piop.Composition.Proofs.Position.Front
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PackedInput
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PublicRows
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.TailShape

/-!
# The reserved sparse draw and joint outer window

Binding the live counts changes neither the set of reserved opcodes nor their
capacities. These determine which blocks request sparse coefficients and the
degrees of each comparison and decoder. The auxiliary window is fixed by the
second level of the selected exponent schedule.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.OuterCount

open Interactive Interaction Hosted Integer Integer.Records Ledger Ledger.Epoch1
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary frontOf)
open private sparseDraws_zero sparseLoss_zero from
  BinaryJoltQed.Piop.Composition.Proofs.Position.Front
open private hosted_degrees_eq from BinaryJoltQed.Piop.Ledger.Proofs.Ports
open private PublicRows.point PublicRows.linear PublicRows.exit_rows from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PublicRows

/-- The auxiliary tables have the recovered variable counts. The optional auxiliary tables
of a sparse plan have exactly the variable counts of the recovered exponent schedule. This
includes the lower bound of nine variables. The premise `uses` says that the sparse plan uses
the arithmetic plan `p` at the capacities `caps` and the record counts `live`. -/
theorem auxiliary_variables_eq {p : Spec.BitzPlan} {plan : SparsePlan} {caps live}
    (uses : plan.UsesPlan p caps live) :
    auxiliaryVariables p = plan.shape.auxiliary.map AuxiliaryGeometry.variableCount := by
  unfold auxiliaryVariables
  rw [uses.2.2.2.2]
  simp only [SparsePlan.shape, SparsePlan.variableCount, SparsePlan.capacity,
    ExponentSchedule.levelCount]
  cases plan.schedule.nonterminalCount with
  | zero => rfl
  | succ n =>
    cases n <;> simp only [List.range_succ_eq_map, List.map_cons, List.map_nil,
      List.range_zero, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, Nat.succ_ne_zero,
      show Nat.succ 0 = 1 from rfl, Nat.succ.injEq, ↓reduceIte, Option.map_some,
      Option.getD_some, Option.some.injEq] <;> omega

/-- Sparse and auxiliary coefficients share a single priced phase. -/
private theorem auxiliary_zero (f : FrontShape) :
    coordinates f.auxiliaryGroups = 0 ↔ auxiliaryVariables f.plan = none := by
  rcases f with ⟨⟨kind, slots, bits, levels, rank, prime, work, rate⟩, caps, sampler, n, whir⟩
  have empty : coordinates [] = 0 := rfl
  rcases levels with _ | ⟨first, _ | ⟨second, tail⟩⟩ <;>
    simp [FrontShape.auxiliaryGroups, FrontShape.auxiliary, auxiliaryVariables,
      group_coordinates, GroupKind.len, empty]

/-- A concatenation of groups is empty in coordinates exactly when every block
has zero width. -/
private theorem flat_zero {X : Type} (xs : List X) (g : X → List ChallengeGroup) :
    coordinates (xs.flatMap g) = 0 ↔ ∀ x ∈ xs, coordinates (g x) = 0 := by
  induction xs with
  | nil => simp [coordinates]
  | cons x xs ih => simp only [List.flatMap_cons, coords_append, Nat.add_eq_zero_iff,
      ih, List.forall_mem_cons]

/-- The per-block coordinate test omits no decoder, comparison or sign extension. -/
private theorem sparse_zero (f : FrontShape) :
    coordinates f.sparseGroups = 0 ↔
      ∀ b ∈ f.blocks, SparseShape.hasDecoder b.opcode = false ∧
        SparseShape.comparisonDraws b = 0 ∧ SparseShape.signExtensionDraws b = 0 := by
  rw [FrontShape.sparseGroups, flat_zero]
  conv_rhs => rw [← List.zipIdx_map_fst 0 f.blocks]
  rw [List.forall_mem_map]
  apply forall_congr'
  rintro ⟨b, j⟩
  apply forall_congr'
  intro _
  have zero : coordinates [] = 0 := rfl
  cases h : SparseShape.hasComparison b.opcode <;>
    cases g : SparseShape.hasDecoder b.opcode <;>
    cases t : b.opcode.integerClass.signExtension.isSome <;>
    simp [h, g, t, coords_append, zero, group_coordinates, GroupKind.len,
      SparseShape.comparisonDraws, SparseShape.signExtensionDraws]

/-- The layout of a plan keeps the declared capacities. The physical class catalogue of the
layout gives each class its declared capacity, for primary and shared layouts alike. This holds
even for a fully idle reservation. -/
theorem toMLayout_capacities (p : Spec.BitzPlan) (caps : Fin Verifier.mClassCount → ℕ) :
    (p.toMLayout caps).capacities = fun op => caps op.index := by
  unfold Spec.BitzPlan.toMLayout
  cases p.layout with
  | primary => exact MLayout.capacity_map _ _ rfl
  | shared _ => rfl

variable {s : Spec.Epoch1.Shape} {i : Spec.Epoch1.Instance s} {π : ℕ → ℕ}
    (k : PackedInput.Input i) (a : Auxiliary)

/-- The front of the shape and the sparse plan of the reader agree. Both have the same
sparse degrees. The joint draw of the front has no coordinates exactly when the sparse plan
draws nothing. Hence both facts do not depend on the record counts of the instance. Read `f` as the front
built from the shape and `plan` as the sparse plan of the recovered levels. -/
theorem front_matches_sparse_plan :
    let f := frontOf s a k.a.plan
    let plan := k.u.sparse k.a.levels
    f.blocks.flatMap sparseDegrees = plan.layout.classBlocks.flatMap sparseDegrees ∧
      (coordinates f.prologueGroups = 0 ↔ plan.shape.drawCount = 0) := by
  intro f plan
  have reserved : f.layout.capacities = fun op => s.integerCapacity op.index :=
    toMLayout_capacities k.a.plan _
  have bound : plan.layout.capacities = fun op => s.integerCapacity op.index := k.capacities
  constructor
  · simp only [FrontShape.blocks, MLayout.classBlocks, reserved, bound, List.flatMap_map,
      sparseDegrees]
  · rw [FrontShape.prologueGroups, coords_append, Nat.add_eq_zero_iff, auxiliary_zero,
      sparse_zero, sparseDraws_zero plan k.sparse, sparseLoss_zero,
      ← auxiliary_variables_eq k.uses, and_comm]
    simp only [FrontShape.blocks, MLayout.classBlocks, reserved, bound, List.forall_mem_map,
      SparseShape.comparisonDraws, SparseShape.signExtensionDraws]
    rfl

/-- Each nonempty window prices every round of the longest member.
An empty window contributes zero rounds. -/
private theorem round_count (w : Ledger.Epoch1.Window) :
    ((sumcheck w).flatMap Event.nodes).length =
      (hostedDegrees w.rounds w.degree w.members).length := by
  unfold sumcheck
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    rfl
  · simp [Event.nodes, Window.nodes, Window.degrees]

/-- The public outer window has the sparse phase, then two vectors and the
joint rounds. No terminal message advances the charged position. -/
theorem outer_charged_length
    (front : (CrossingRegistration.AdmittedShape.replay i a).front = some (frontOf s a k.a.plan)) :
    let plan := k.u.sparse k.a.levels
    ((CrossingRegistration.AdmittedShape.replay i a).outerEvents.flatMap Event.nodes).length =
      (if plan.shape.drawCount = 0 then 0 else 1) +
        (2 + hostRounds (outerShape k.host.setup.bridge.logT) (sparseWindows plan.shape)) := by
  intro plan
  let r := CrossingRegistration.AdmittedShape.replay i a
  let f := frontOf s a k.a.plan
  have time : k.host.setup.bridge.logT = s.logT :=
    (congrArg Verifier.Admitted.logT k.selected.admitted).trans (TailShape.readerDimensions i).1
  have products : r.products = [] := rfl
  have f2 : r.f2Groups = group (.point (6 + s.logT)) 0 := by
    rw [ReplayShape.f2Groups, products]
    exact List.append_nil _
  have sizes := front_matches_sparse_plan k a
  have members : r.outerMembers =
      (sparseWindows plan.shape).map (fun m => List.ofFn m.degrees) := by
    rw [ReplayShape.outerMembers, front, products, List.map_nil, List.append_nil,
      Option.map_some, Option.getD_some, FrontShape.outerMembers, sizes.1,
      show (frontOf s a k.a.plan).plan = k.a.plan from rfl,
      auxiliary_variables_eq k.uses, Configured.sparse_window_degrees]
    rfl
  have rounds : (hostedDegrees (6 + r.logT) 3 r.outerMembers).length =
      hostRounds (outerShape s.logT) (sparseWindows plan.shape) := by
    rw [members]
    have eq := congrArg List.length (hosted_degrees_eq (outerShape s.logT)
      (sparseWindows plan.shape) 3 (fun _ => rfl)).symm
    rw [List.length_ofFn] at eq
    exact eq
  have sparse : (f.sparseEvents.flatMap Event.nodes).length =
      if plan.shape.drawCount = 0 then 0 else 1 := by
    rw [PublicLedger.sparse_nodes]
    by_cases h : plan.shape.drawCount = 0
    · rw [ite_eq_left (sizes.2.mpr h), ite_eq_left h]
      rfl
    · rw [ite_eq_right (mt sizes.2.mp h), ite_eq_right h]
      rfl
  have point : ((draw .f2 (.phase 1) [r.f2Groups]).flatMap Event.nodes).length = 1 := by
    rw [f2, ← PublicRows.rows_nodes, PublicRows.point _ _ (by omega)]
    rfl
  have mix : ((plainLinear (.batching .outer) (1 + r.outerMembers.length)).flatMap
      Event.nodes).length = 1 := by
    rw [← PublicRows.rows_nodes, PublicRows.linear _ _ (by omega)]
    rfl
  have done : (r.exit .outer).flatMap Event.nodes = [] := by
    rw [← PublicRows.rows_nodes, PublicRows.exit_rows]
    rfl
  rw [ReplayShape.outerEvents, front, Option.map_some, Option.getD_some, time]
  dsimp only [r, f] at done point mix sparse rounds
  simp only [List.flatMap_append, done, List.append_nil, List.length_append, point, mix,
    sparse, round_count, rounds]
  omega

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.OuterCount
