import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.FrontCount
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.JoinRows
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.OuterCount
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.AppendPrice

/-!
# The reserved price of the sparse draw

After the front, the reserved ledger lists the sparse draw when the prologue has coordinates.
Its price is the loss of the prologue groups. Let `m` be the log capacity. Each comparison block
puts at most three groups on one relation, with loss `m + 7`. Each sign extension puts at most
two groups on one relation, with loss `m + 6`. At `m = 0` the point of width `m` has no
coordinates. The ledger then omits its group, which would add nothing to the loss. Every listed
group costs at least one. So the ledger loss bounds the loss of the prologue.

## Main results

* `prologue_le`: the loss of the prologue is at most the loss of the prologue groups.
* `sparse_ledger`: the reserved ledger lists the sparse nodes right after the front.
* `sparse_price`: on that ledger, each challenge of the sparse draw costs at least the loss
  of the prologue.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SparsePrice

open scoped ENNReal
open Interactive Interaction Hosted Integer Integer.Records Ledger Ledger.Epoch1
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary frontOf)
open PathBudget (atNode)

section Loss

/-- Every element of a list is at most its maximum. -/
private theorem le_fold {l : List ℕ} {x : ℕ} (mem : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at mem
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

/-- A maximum with a start is bounded by any bound of the start and the elements. -/
private theorem fold_le {l : List ℕ} {start bound : ℕ} (first : start ≤ bound)
    (each : ∀ x ∈ l, x ≤ bound) : l.foldr max start ≤ bound := by
  induction l with
  | nil => exact first
  | cons y l ih =>
    rw [List.foldr_cons]
    exact max_le (each y List.mem_cons_self) (ih fun x mem => each x (List.mem_cons_of_mem _ mem))

/-- **The groups of one relation cost at most the loss of the phase.** Take some groups of a phase,
all on the relation `tag`. Their losses add up to at most the loss of the phase.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem relation_le {groups part : List ChallengeGroup} (tag : ℕ) (sub : part.Sublist groups)
    (enters : ∀ g ∈ part, tag ∈ g.relations) :
    (part.map (·.kind.loss)).sum ≤ phaseLoss groups := by
  rcases part with _ | ⟨g, rest⟩
  · exact Nat.zero_le _
  let bits := (groups.flatMap fun g => g.relations.map relationBit).dedup
  let keep := fun g : ChallengeGroup => decide (relationBit tag ∈ g.relations.map relationBit)
  have bit : relationBit tag ∈ bits := by
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨g, sub.subset List.mem_cons_self, List.mem_map_of_mem (enters g List.mem_cons_self)⟩
  have full : bits.isEmpty = false := by
    cases h : bits with
    | nil => rw [h] at bit; exact absurd bit List.not_mem_nil
    | cons _ _ => rfl
  have kept : (g :: rest).filter keep = g :: rest :=
    List.filter_eq_self.mpr fun x mem => decide_eq_true (List.mem_map_of_mem (enters x mem))
  have smaller : ((g :: rest).map (·.kind.loss)).sum ≤
      ((groups.filter keep).map (·.kind.loss)).sum := by
    rw [← kept]
    exact ((sub.filter keep).map _).sum_le_sum fun _ _ => Nat.zero_le _
  unfold phaseLoss
  change _ ≤ if bits.isEmpty = true then 1 else (bits.map fun bit =>
    ((groups.filter fun g => bit ∈ g.relations.map relationBit).map (·.kind.loss)).sum).foldr
      max 0
  rw [full, ite_eq_right Bool.false_ne_true]
  exact smaller.trans (le_fold (List.mem_map_of_mem (f := fun bit =>
    ((groups.filter fun g => bit ∈ g.relations.map relationBit).map (·.kind.loss)).sum) bit))

/-- A group that costs at least one and names a relation. -/
private def Priced (g : ChallengeGroup) : Prop :=
  1 ≤ g.kind.loss ∧ g.relations ≠ []

private theorem point_priced (n r : ℕ) : ∀ g ∈ group (.point n) r, Priced g := by
  unfold group
  split
  · simp
  · rename_i h
    simp only [List.mem_singleton, forall_eq, Priced, GroupKind.loss, ne_eq, List.cons_ne_nil,
      not_false_eq_true, and_true]
    simp only [GroupKind.len] at h
    omega

private theorem linear_priced (n r : ℕ) : ∀ g ∈ group (.linear n) r, Priced g := by
  unfold group
  split <;> simp [Priced, GroupKind.loss]

/-- Every group of the sparse prologue costs at least one and names a relation. -/
private theorem groups_priced (f : FrontShape) : ∀ g ∈ f.prologueGroups, Priced g := by
  rw [FrontShape.prologueGroups, List.forall_mem_append]
  constructor
  · intro g mem
    obtain ⟨⟨b, j⟩, -, mem⟩ := List.mem_flatMap.mp mem
    simp only [List.mem_append] at mem
    rcases mem with (mem | mem) | mem
    · split at mem
      · simp only [List.mem_append] at mem
        rcases mem with (h | h) | h
        · exact point_priced _ _ g h
        · exact point_priced _ _ g h
        · exact linear_priced _ _ g h
      · simp at mem
    · split at mem
      · exact linear_priced _ _ g mem
      · simp at mem
    · split at mem
      · rcases List.mem_append.mp mem with h | h
        · exact point_priced _ _ g h
        · exact point_priced _ _ g h
      · simp at mem
  · intro g mem
    unfold FrontShape.auxiliaryGroups at mem
    split at mem
    · exact linear_priced _ _ g mem
    · simp at mem

/-- A phase whose groups each cost at least one costs at least one. -/
private theorem phase_pos {groups : List ChallengeGroup} (priced : ∀ g ∈ groups, Priced g) :
    1 ≤ phaseLoss groups := by
  rcases groups with _ | ⟨g, rest⟩
  · rfl
  obtain ⟨tag, mem⟩ := List.exists_mem_of_ne_nil _ (priced g List.mem_cons_self).2
  have bound := relation_le (groups := g :: rest) tag
    (List.singleton_sublist.mpr List.mem_cons_self)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact mem)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at bound
  exact (priced g List.mem_cons_self).1.trans bound

/-- The groups of one block form a sublist of the sparse groups. -/
private theorem block_sublist (f : FrontShape) {b : Block} {j : ℕ} (mem : (b, j) ∈ f.blocks.zipIdx)
    {part : List ChallengeGroup}
    (inside : part.Sublist ((if SparseShape.hasComparison b.opcode then
      group (.point b.logCapacity) (3 * j) ++ group (.point 6) (3 * j) ++ group (.linear 2) (3 * j)
    else []) ++
    (if SparseShape.hasDecoder b.opcode then group (.linear 2) (3 * j + 1) else []) ++
    (if b.opcode.integerClass.signExtension.isSome then
      group (.point b.logCapacity) (3 * j + 2) ++ group (.point 6) (3 * j + 2)
    else []))) :
    part.Sublist f.prologueGroups := by
  refine inside.trans (List.Sublist.trans ?_ (List.sublist_append_left _ _))
  rw [FrontShape.sparseGroups, List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun x : Block × ℕ => _) mem)

/-- Each group of `group kind tag` names the relation `tag`. -/
private theorem group_enters (kind : GroupKind) (tag : ℕ) :
    ∀ g ∈ group kind tag, tag ∈ g.relations := by
  unfold group
  split <;> simp

/-- The point groups of a block cost its point width. -/
private theorem point_loss (n tag : ℕ) : ((group (.point n) tag).map (·.kind.loss)).sum = n := by
  unfold group
  split <;> simp_all [GroupKind.len, GroupKind.loss]

/-- The linear group of a block costs one. -/
private theorem linear_loss (tag : ℕ) : ((group (.linear 2) tag).map (·.kind.loss)).sum = 1 := by
  simp [group, GroupKind.len, GroupKind.loss]

/-- The position of a block among the blocks of the front. -/
private theorem block_index {f : FrontShape} {b : Block} (mem : b ∈ f.blocks) :
    ∃ j, (b, j) ∈ f.blocks.zipIdx := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  exact ⟨j, List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)⟩

/-- A comparison block costs its capacity bits and seven. -/
private theorem comparison_le (f : FrontShape) {b : Block} (mem : b ∈ f.blocks)
    (compare : SparseShape.hasComparison b.opcode = true) :
    b.logCapacity + 7 ≤ phaseLoss f.prologueGroups := by
  obtain ⟨j, at_j⟩ := block_index mem
  let part := group (.point b.logCapacity) (3 * j) ++ group (.point 6) (3 * j) ++
    group (.linear 2) (3 * j)
  have sub : part.Sublist f.prologueGroups := by
    refine block_sublist f at_j ?_
    rw [ite_eq_left compare]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
  have bound := relation_le (3 * j) sub (by
    simp only [part, List.forall_mem_append]
    exact ⟨⟨group_enters _ _, group_enters _ _⟩, group_enters _ _⟩)
  simp only [part, List.map_append, List.sum_append, point_loss, linear_loss] at bound
  omega

/-- A sign-extension block costs its capacity bits and six. -/
private theorem sign_le (f : FrontShape) {b : Block} (mem : b ∈ f.blocks)
    (sign : b.opcode.integerClass.signExtension.isSome = true) :
    b.logCapacity + 6 ≤ phaseLoss f.prologueGroups := by
  obtain ⟨j, at_j⟩ := block_index mem
  let part := group (.point b.logCapacity) (3 * j + 2) ++ group (.point 6) (3 * j + 2)
  have sub : part.Sublist f.prologueGroups := by
    refine block_sublist f at_j ?_
    rw [ite_eq_left sign]
    exact List.sublist_append_right _ _
  have bound := relation_le (3 * j + 2) sub (by
    simp only [part, List.forall_mem_append]
    exact ⟨group_enters _ _, group_enters _ _⟩)
  simp only [part, List.map_append, List.sum_append, point_loss] at bound
  omega

/-- **The loss of the prologue is at most the loss of its groups.** Take a sparse shape with
the blocks of the front. Rust's prologue loss is then at most the loss of the priced phase.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseGeometry::prologue_loss` -/
theorem prologue_le (f : FrontShape) (shape : SparseShape)
    (blocks : ∀ b ∈ shape.blocks, ∃ c ∈ f.blocks, c.opcode = b.opcode ∧
      c.logCapacity = b.logCapacity) :
    shape.prologueLoss ≤ phaseLoss f.prologueGroups := by
  have one := phase_pos (groups_priced f)
  unfold SparseShape.prologueLoss
  refine fold_le (by split <;> omega) ?_
  intro x mem
  obtain ⟨b, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨c, front, opcode, width⟩ := blocks b inside
  rw [← opcode, ← width]
  refine max_le ?_ ?_
  · split
    · exact comparison_le f front (by assumption)
    · exact Nat.zero_le _
  · split
    · exact sign_le f front (by assumption)
    · exact Nat.zero_le _

end Loss

variable {s : Spec.Epoch1.Shape} {i : Spec.Epoch1.Instance s} (k : PackedInput.Input i)
    (a : Auxiliary)

/-- Each block of the bound sparse plan has a block of the ledger's front with the same class
and capacity. -/
private theorem front_blocks :
    ∀ b ∈ (k.u.sparse k.a.levels).layout.classBlocks, ∃ c ∈ (frontOf s a k.a.plan).blocks,
      c.opcode = b.opcode ∧ c.logCapacity = b.logCapacity := by
  have reserved : (frontOf s a k.a.plan).layout.capacities =
      fun op => s.integerCapacity op.index :=
    ReservedExtraction.OuterCount.toMLayout_capacities k.a.plan _
  have bound : (k.u.sparse k.a.levels).layout.capacities =
      fun op => s.integerCapacity op.index := k.capacities
  intro b mem
  rw [MLayout.classBlocks, bound, List.mem_map] at mem
  obtain ⟨op, inside, rfl⟩ := mem
  refine ⟨⟨op, (frontOf s a k.a.plan).layout.counts op, Nat.clog 2 (s.integerCapacity op.index),
    0⟩, ?_, rfl, rfl⟩
  rw [FrontShape.blocks, MLayout.classBlocks, reserved, List.mem_map]
  exact ⟨op, inside, rfl⟩

/-- **The reserved ledger lists the sparse nodes after the front.**
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` -/
theorem sparse_ledger :
    let r := AdmittedShape.replay i a
    ∃ rest : List Node, (reservedNodes s).drop (r.frontEvents.flatMap Event.nodes).length =
      (frontOf s a k.a.plan).sparseEvents.flatMap Event.nodes ++ rest := by
  intro r
  let f := frontOf s a k.a.plan
  have front : r.front = some f := by
    erw [ReplayShape.front, ReservedExtraction.FrontCount.selected_bridge_table k a]
  obtain ⟨tail, whole⟩ : ∃ tail, reservedNodes s =
      r.frontEvents.flatMap Event.nodes ++ (r.outerEvents.flatMap Event.nodes ++ tail) :=
    ⟨_, (ReservedExtraction.JoinRows.reservedNodes_eq_events i a).trans (by simp only [List.append_assoc]; rfl)⟩
  obtain ⟨more, outer⟩ : ∃ more, r.outerEvents = f.sparseEvents ++ more := by
    rw [ReplayShape.outerEvents, front, Option.map_some, Option.getD_some]
    simp only [List.append_assoc]
    exact ⟨_, rfl⟩
  refine ⟨more.flatMap Event.nodes ++ tail, ?_⟩
  rw [whole, List.drop_left, outer, List.flatMap_append, List.append_assoc]

/-- **Each challenge of the sparse draw costs at least the loss of the prologue.** Take a ledger
that begins with the sparse nodes. The sparse draw is charged its phase loss there. That loss bounds
the loss of the prologue.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseGeometry::prologue_loss` -/
theorem sparse_price (rest : List Node) :
    let plan := k.u.sparse k.a.levels
    ∀ (u : Choreo.UniformChallenges (sparseDrawProtocolSpec plan.shape.drawCount)) c,
      (plan.shape.prologueLoss : ℝ≥0∞) / 2 ^ 128 ≤
        atNode u ((frontOf s a k.a.plan).sparseEvents.flatMap Event.nodes ++ rest) c := by
  intro plan
  let f := frontOf s a k.a.plan
  have zero := (ReservedExtraction.OuterCount.front_matches_sparse_plan k a).2
  have loss : plan.shape.prologueLoss ≤ phaseLoss f.prologueGroups :=
    prologue_le f plan.shape (front_blocks k a)
  revert zero
  generalize plan.shape.drawCount = n
  intro zero u c
  cases n with
  | zero => exact c.val.elim
  | succ m =>
    let node : Node := ⟨.draw .sparsePrologue 0, .binary (phaseLoss f.prologueGroups)⟩
    have nodes : f.sparseEvents.flatMap Event.nodes = [node] := by
      rw [PublicLedger.sparse_nodes, ite_eq_right (fun h => Nat.succ_ne_zero m (zero.mp h))]
    have draws : BinaryDraws (sparseDrawProtocolSpec (m + 1)) [(m + 1, node)] :=
      .vector (Nat.succ_pos m) .done
    rw [nodes, show [node] ++ rest = [(m + 1, node)].map Prod.snd ++ rest from rfl,
      PathBudget.binary_price_append u draws rest, BinaryDraws.price_singleton draws]
    change _ ≤ nodeError (phaseLoss f.prologueGroups)
    rw [nodeError, fieldSize, field_card_eq_two_pow_128, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr loss) _

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SparsePrice
