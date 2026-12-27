import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.FrontCount
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Front.Spelled
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.JoinRows

/-!
# The reserved front nodes have the prices of the front phases

The reserved ledger starts with the nodes of the BitZ front. They list, in order, the prices of
the arithmetic phases and then of the exponent phases. So the ledger charges each phase of the
front its ledger price.

## Main results

* `front_prices`: the front nodes have the prices of the front phases, in order.
* `front_cover`: the reserved ledger charges each front phase its ledger price.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.FrontPrice

open scoped ENNReal
open Ledger Ledger.Epoch1
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary frontOf)

section Lists

/-- The events price their nodes as the phases price themselves. -/
private def Matches (events : List Event) (phases : List Phase) : Prop :=
  (events.flatMap Event.nodes).map Node.price = phases.map Phase.price

private theorem Matches.append {a b : List Event} {p q : List Phase} (left : Matches a p)
    (right : Matches b q) : Matches (a ++ b) (p ++ q) := by
  unfold Matches at *
  rw [List.flatMap_append, List.map_append, List.map_append, left, right]

private theorem Matches.flatMap {α : Type} (l : List α) {es : α → List Event}
    {ps : α → List Phase} (each : ∀ x, Matches (es x) (ps x)) :
    Matches (l.flatMap es) (l.flatMap ps) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (each x).append ih

/-- Indexing a list does not change the values it lists. -/
private theorem zipIdx_values {α β γ : Type} (f : α × ℕ → β) (g : β → γ) (h : α → γ)
    (same : ∀ x n, g (f (x, n)) = h x) (l : List α) (n : ℕ) :
    ((l.zipIdx n).map f).map g = l.map h := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [List.zipIdx_cons, List.map_cons, same, ih]

private theorem draw_prices (batch : Batch) (layer : ℕ) (draws : List Draw) (start : ℕ) :
    (drawPhases batch layer draws start).map Phase.price = draws.map Draw.price :=
  zipIdx_values _ _ _ (fun _ _ => rfl) draws start

private theorem round_prices (batch : Batch) (layer : ℕ) (name : String) (prices : List Price) :
    (roundPhases batch layer name prices).map Phase.price = prices := by
  rw [roundPhases, zipIdx_values _ _ id (fun _ _ => rfl), List.map_id]

end Lists

section Events

/-- A vector draw has one node exactly when it has a coordinate. -/
private theorem vector_prices (site : Site) (field : Ledger.Epoch1.Field)
    (g : List ChallengeGroup) :
    ((fieldDraw site field (.phase 1) [g]).flatMap Event.nodes).map Node.price =
      if coordinates g = 0 then [] else [field.price (phaseLoss g)] := by
  by_cases h : coordinates g = 0 <;>
    simp [fieldDraw, h, Event.nodes, Squeeze.nodes, Guard.priced]

/-- A native window has one node of its degree per round. -/
private theorem round_nodes (stage : Stage) (field : Ledger.Epoch1.Field) (n d : ℕ) :
    ((sumcheck ⟨stage, field, n, d, [], [], []⟩).flatMap Event.nodes).map Node.price =
      List.replicate n (field.price d) := by
  by_cases h : n = 0
  · subst h
    rfl
  have degrees : (⟨stage, field, n, d, [], [], []⟩ : Ledger.Epoch1.Window).degrees =
      List.replicate n d := by
    simp only [Window.degrees, List.getD_nil, Nat.max_zero]
    rw [List.zipIdx_map_fst]
    simp [hostedDegrees, Hosted.paddedDegree, List.ofFn_const]
  simp only [rounds_native, h, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Event.nodes, Window.nodes, degrees]
  rw [zipIdx_values _ _ field.price (fun _ _ => rfl), List.map_replicate]

/-- A point of dimension `n` on one relation has loss factor `n`, which gives error $n/q$ over a
field of size $q$. -/
private theorem point_loss {n : ℕ} (pos : n ≠ 0) : phaseLoss (group (.point n) 0) = n := by
  simp [group, GroupKind.len, pos, phaseLoss, relationBit, GroupKind.loss]

/-- A nonempty linear group on one relation has loss factor one, which gives error $1/q$ over a
field of size $q$. -/
private theorem linear_loss {n : ℕ} (pos : n ≠ 0) : phaseLoss (group (.linear n) 0) = 1 := by
  simp [group, GroupKind.len, pos, phaseLoss, relationBit, GroupKind.loss]

/-- The joint draw `τ ‖ η` puts both groups on one relation. -/
private theorem joint_loss (m : ℕ) {e : ℕ} (pos : 0 < e) (some : m + (e - 1) ≠ 0) :
    phaseLoss (group (.point m) 0 ++ group (.linear (e - 1)) 0) =
      m + if 1 < e then 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  rw [Nat.add_sub_cancel] at some ⊢
  rcases m with _ | m <;> rcases n with _ | n
  · exact absurd rfl some
  · simp [group, GroupKind.len, phaseLoss, relationBit, GroupKind.loss]
  · simp [group, GroupKind.len, phaseLoss, relationBit, GroupKind.loss]
  · rw [show group (.point (m + 1)) 0 ++ group (.linear (n + 1)) 0 =
        [⟨.point (m + 1), [0]⟩, ⟨.linear (n + 1), [0]⟩] by simp [group, GroupKind.len]]
    change max (m + 1 + (1 + 0)) 0 = _
    simp

/-- A vector draw of one point is priced at its dimension. -/
private theorem point_nodes (site : Site) (n : ℕ) :
    ((draw site (.phase 1) [group (.point n) 0]).flatMap Event.nodes).map Node.price =
      if n = 0 then [] else [.binary n] := by
  unfold draw
  rw [vector_prices, group_coordinates, GroupKind.len]
  by_cases h : n = 0
  · simp [h]
  · simp [h, point_loss h, Field.price]

/-- The combination of the claim table is priced at one. -/
private theorem combination_nodes (n : ℕ) :
    ((draw .combination (.phase 1) [group (.linear (3 * n + 2)) 0]).flatMap Event.nodes).map
      Node.price = [.binary 1] := by
  unfold draw
  rw [vector_prices, group_coordinates, GroupKind.len, ite_eq_right (by omega),
    linear_loss (by omega)]
  rfl

/-- The exponent forest prices its column and slot points at their dimensions. It prices its
rounds at degree four, each child point at two and the combination at one. -/
private theorem exponent_prices (f : FrontShape) :
    Matches f.exponentEvents (exponentPhases f.plan) := by
  unfold FrontShape.exponentEvents exponentPhases
  cases f.plan.toExponentSchedule with
  | none => rfl
  | some sched =>
    have roots : ((if 0 < sched.nonterminalCount then [Event.absorb .exponentRoots] else []
        ).flatMap Event.nodes) = [] := by split <;> rfl
    have layers := Matches.flatMap (List.range sched.layerCount)
      (es := fun layer =>
        sumcheck ⟨.exponentLayer layer, .binary, sched.parentVars layer, 4, [], [], []⟩ ++
          [.absorb (.exponentChildren layer), .check (.layerProduct layer)] ++
          draw (.exponentChild layer) (.phase 1) [group (.point 2) 0])
      (ps := fun layer =>
        roundPhases .bitzExponentLayer layer "bitz.exponent round"
            (List.replicate (sched.parentVars layer) (.binary 4)) ++
          drawPhases .bitzExponentLayer layer [binaryDraw "bitz.exponent child" 2])
      fun layer => by
        unfold Matches
        rw [List.flatMap_append, List.flatMap_append, List.map_append, List.map_append,
          List.map_append, round_nodes, round_prices, draw_prices, point_nodes]
        simp only [List.flatMap_cons, List.flatMap_nil, Event.nodes, List.map_nil,
          List.append_nil]
        rfl
    unfold Matches at layers ⊢
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_append, List.map_append, Event.nodes, List.nil_append, roots, layers,
      point_nodes, combination_nodes, draw_prices]
    split_ifs <;> rfl

/-- The prime projection, the joint point, both windows and the coefficients `λ` have the
prices of the arithmetic phases. -/
private theorem arithmetic_prices (f : FrontShape) :
    Matches (f.primeEvents ++ f.arithmeticEvents) (arithmeticPhases f.capacities f.plan) := by
  have pos : 0 < (f.plan.toMLayout f.capacities).equationCount := f.layout.equationCount_pos
  have weights : 3 * (f.plan.toMLayout f.capacities).equationCount ≠ 0 := by omega
  have field (d : ℕ) : f.field.price d = .prime (primeLowerBound f.plan) d := rfl
  unfold Matches
  rw [List.flatMap_append, PublicLedger.sampler_nodes]
  simp only [FrontShape.arithmeticEvents, FrontShape.equations, FrontShape.layout,
    List.flatMap_append, List.map_append, vector_prices, round_nodes, List.flatMap_cons,
    List.flatMap_nil, Event.nodes, List.append_nil, coords_append,
    group_coordinates, GroupKind.len, field, weights, ↓reduceIte, linear_loss weights,
    arithmeticPhases, draw_prices, round_prices, List.map_cons, List.map_nil]
  rw [show f.plan.logSlots + (f.plan.toMLayout f.capacities).equationCount - 1 =
    f.plan.logSlots + ((f.plan.toMLayout f.capacities).equationCount - 1) by omega]
  by_cases joint : f.plan.logSlots + ((f.plan.toMLayout f.capacities).equationCount - 1) = 0
  · simp only [joint, ↓reduceIte]
    cases f.plan.prime <;> rfl
  · simp only [joint, ↓reduceIte, joint_loss _ pos joint]
    cases f.plan.prime <;> rfl

/-- The front events have the prices of the arithmetic and exponent phases. The auxiliary
commitment has no node. -/
private theorem events_prices (f : FrontShape) :
    Matches f.events (arithmeticPhases f.capacities f.plan ++ exponentPhases f.plan) := by
  have arithmetic := arithmetic_prices f
  have exponent := exponent_prices f
  unfold Matches at arithmetic exponent ⊢
  unfold FrontShape.events
  rw [List.flatMap_append, List.map_append, List.flatMap_append, PublicLedger.commit_nodes,
    List.append_nil, arithmetic, exponent, List.map_append]

end Events

variable {s : Spec.Epoch1.Shape} {i : Spec.Epoch1.Instance s} (k : PackedInput.Input i)
    (a : Auxiliary)

/-- **The front nodes have the prices of the front phases.** The reserved ledger lists the
arithmetic phases of the selected plan. Then it lists the exponent phases, at their prices.
`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs::arithmetic_rows` -/
theorem front_prices :
    (((AdmittedShape.replay i a).frontEvents.flatMap Event.nodes).map Node.price) =
      (arithmeticPhases s.integerCapacity k.a.plan ++ exponentPhases k.a.plan).map
        Phase.price := by
  rw [ReplayShape.frontEvents, ReservedExtraction.FrontCount.selected_bridge_table k a]
  exact events_prices (frontOf s a k.a.plan)

/-- **The reserved ledger charges each front phase its ledger price.** The front nodes come
first in the reserved ledger. The node at a front position has the price of the phase there.
`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs::arithmetic_rows` -/
theorem front_cover (j : ℕ)
    (inside : j < (arithmeticPhases s.integerCapacity k.a.plan ++ exponentPhases k.a.plan).length) :
    (arithmeticPhases s.integerCapacity k.a.plan ++ exponentPhases k.a.plan)[j].price.error ≤
      PathBudget.lookup (reservedNodes s) j := by
  let a : Auxiliary := ⟨⟨0, 0⟩, 0, []⟩
  let front := (AdmittedShape.replay i a).frontEvents.flatMap Event.nodes
  obtain ⟨tail, whole⟩ : ∃ tail, reservedNodes s = front ++ tail :=
    ⟨_, (ReservedExtraction.JoinRows.reservedNodes_eq_events i a).trans (by simp only [List.append_assoc]; rfl)⟩
  have prices := front_prices k a
  have lengths := congrArg List.length prices
  rw [List.length_map, List.length_map] at lengths
  have here : j < front.length := lengths ▸ inside
  have same := List.getElem_of_eq prices (by rw [List.length_map]; exact here)
  rw [List.getElem_map, List.getElem_map] at same
  unfold PathBudget.lookup
  rw [whole, List.getElem?_append_left here, List.getElem?_eq_getElem here, Option.map_some,
    Option.getD_some, same]

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.FrontPrice
