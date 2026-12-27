import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.FrontCount
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.JoinRows
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.OuterCount
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoverageJoin

/-!
# The reserved price of the joint outer batch

After the front and the sparse draw, the reserved ledger lists the equality draw of the
joint outer batch, its batching draw and its rounds. The equality draw costs its point
width. The rest of the batch costs exactly the host error of the outer shape and the sparse
windows. The ledger names the rounds after the outer stage. Only the prices are compared.

## Main results

* `joint_rate`: on a list with these prices, the batch is charged its host errors.
* `joint_ledger`: the reserved ledger lists these prices after the sparse draw.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.OuterPrice

open Interactive Interaction Hosted Integer Integer.Records Ledger Ledger.Epoch1
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary frontOf)
open Router.Slots (Errors)
open PathBudget (atNode)
open BytecodeRows (hostRows)
open private PublicRows.point PublicRows.linear PublicRows.exit_rows from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PublicRows

/-- The rows priced like the joint outer batch: the equality point, then the host draws.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
def jointRows (t : ℕ) (shapes : List MemberShape) : List PublicRows.Row :=
  (6 + t, ⟨.draw .f2 0, .binary (6 + t)⟩) :: hostRows (outerShape t) shapes

/-- The joint batch draws a point vector and then runs the host. -/
theorem joint_draws (t : ℕ) (shapes : List MemberShape) :
    BinaryDraws (CoverageJoin.outerMoves t shapes).spec (jointRows t shapes) :=
  .vector (Nat.add_pos_left (by decide : 0 < 6) _)
    (BytecodeRows.host_draws (outerShape t) shapes Nat.one_pos)

/-- A lookup reads only the prices of the nodes. -/
private theorem lookup_prices {ns ms : List Node}
    (same : ns.map (·.price.error) = ms.map (·.price.error)) :
    PathBudget.lookup ns = PathBudget.lookup ms := by
  funext j
  have at_j := congrArg (·[j]?) same
  simp only [List.getElem?_map] at at_j
  simp only [PathBudget.lookup, at_j]

/-- **The joint batch is charged its host errors.** Take any list that begins with the prices of
the joint rows. The point draw costs its width, and the host costs its round-by-round error.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem joint_rate (t : ℕ) (shapes : List MemberShape)
    (u : Choreo.UniformChallenges (CoverageJoin.outerMoves t shapes).spec)
    (ns later : List Node)
    (prices : ns.map (·.price.error) = (jointRows t shapes).map (·.2.price.error)) :
    let err := atNode u (ns ++ later)
    err ⟨.inl ⟨⟩, rfl⟩ = nodeError (6 + t) ∧
      ∀ tau, errChild oracleRoles err tau = hostRbrError (outerShape t) shapes := by
  intro err
  let rows := jointRows t shapes
  have same : atNode u (ns ++ later) = atNode u (rows.map Prod.snd ++ later) := by
    unfold atNode
    rw [lookup_prices (ms := rows.map Prod.snd ++ later)]
    simp only [List.map_append, prices, List.map_map, Function.comp_def, rows]
  have priced : err = BinaryDraws.price rows :=
    same.trans (PathBudget.binary_price_append u (joint_draws t shapes) later)
  rw [priced]
  constructor
  · change (((rows.take rows.length)[0]?).map fun row => row.2.price.error).getD 0 = _
    rw [List.take_length]
    rfl
  intro tau
  funext c
  rw [← BytecodeRows.host_price]
  change (((rows.take rows.length)[1 + PhaseMap.localIndex c]?).map
      fun row => row.2.price.error).getD 0 =
    ((((hostRows (outerShape t) shapes).take (hostRows (outerShape t) shapes).length)[
      PhaseMap.localIndex c]?).map fun row => row.2.price.error).getD 0
  simp only [List.take_length, rows, jointRows, Nat.one_add,
    List.getElem?_cons_succ]

/-- The rounds of a window cost the errors of their degrees. -/
private theorem round_prices (rounds degree : ℕ) (members : List (List ℕ)) :
    ((sumcheck ⟨.outer, .binary, rounds, degree, members, [], []⟩).flatMap Event.nodes).map
      (·.price.error) = (hostedDegrees rounds degree members).map nodeError := by
  have ds : (⟨.outer, .binary, rounds, degree, members, [], []⟩ : Window).degrees =
      hostedDegrees rounds degree members := by
    simp only [Window.degrees, List.getD_nil, Nat.max_zero]
    rw [List.zipIdx_map_fst]
  unfold sumcheck
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    rfl
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Event.nodes, Window.nodes,
      ds, Field.price, List.map_map]
    conv_rhs => rw [← List.zipIdx_map_fst 0 (hostedDegrees rounds degree members)]
    rw [List.map_map]
    rfl

/-- The joint rows cost the point width, one batching draw and the scheduled round degrees. -/
private theorem row_prices (t : ℕ) (shapes : List MemberShape) :
    (jointRows t shapes).map (·.2.price.error) =
      nodeError (6 + t) :: nodeError 1 ::
        (List.ofFn (degreeSchedule (outerShape t) shapes)).map nodeError := by
  simp only [jointRows, hostRows, BytecodeRows.roundNodes, List.map_cons, List.map_map]
  congr 2
  conv_rhs => rw [← List.zipIdx_map_fst 0 (List.ofFn (degreeSchedule (outerShape t) shapes))]
  rw [List.map_map]
  rfl

variable {s : Spec.Epoch1.Shape} {i : Spec.Epoch1.Instance s} (k : PackedInput.Input i)
    (a : Auxiliary)

/-- **The reserved ledger prices the joint batch after the sparse draw.** Take the nodes after the
front and the sparse draw. They begin with nodes priced like the joint rows. The rest of the ledger
follows the outer report.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem joint_ledger :
    let r := AdmittedShape.replay i a
    let plan := k.u.sparse k.a.levels
    let sparse := if plan.shape.drawCount = 0 then 0 else 1
    ∃ ns : List Node,
      ns.map (·.price.error) = (jointRows k.host.setup.bridge.logT
        (sparseWindows plan.shape)).map (·.2.price.error) ∧
      ((reservedNodes s).drop (r.frontEvents.flatMap Event.nodes).length).drop sparse =
        ns ++ (reservedNodes s).drop ((r.frontEvents ++ r.outerEvents).flatMap Event.nodes).length
    := by
  intro r plan sparse
  let f := frontOf s a k.a.plan
  have front : r.front = some f := by
    erw [ReplayShape.front, ReservedExtraction.FrontCount.selected_bridge_table k a]
  have time : k.host.setup.bridge.logT = s.logT :=
    (congrArg Verifier.Admitted.logT k.selected.admitted).trans (TailShape.readerDimensions i).1
  have f2 : r.f2Groups = group (.point (6 + s.logT)) 0 := by
    rw [ReplayShape.f2Groups, show r.products = [] from rfl]
    exact List.append_nil _
  have sizes := ReservedExtraction.OuterCount.front_matches_sparse_plan k a
  have members : r.outerMembers =
      (sparseWindows plan.shape).map (fun m => List.ofFn m.degrees) := by
    rw [ReplayShape.outerMembers, front, show r.products = [] from rfl, List.map_nil,
      List.append_nil, Option.map_some, Option.getD_some, FrontShape.outerMembers, sizes.1,
      show f.plan = k.a.plan from rfl, ReservedExtraction.OuterCount.auxiliary_variables_eq k.uses,
      Configured.sparse_window_degrees]
    rfl
  have degrees := Configured.outer_degree_schedule_eq s.logT (sparseWindows plan.shape)
  have head : (f.sparseEvents.flatMap Event.nodes).length = sparse := by
    rw [PublicLedger.sparse_nodes]
    by_cases h : plan.shape.drawCount = 0
    · rw [ite_eq_left (sizes.2.mpr h)]
      exact (ite_eq_left h).symm
    · rw [ite_eq_right (mt sizes.2.mp h)]
      exact (ite_eq_right h).symm
  have point : (draw .f2 (.phase 1) [r.f2Groups]).flatMap Event.nodes =
      [⟨.draw .f2 0, .binary (6 + s.logT)⟩] := by
    rw [f2, ← PublicRows.rows_nodes, PublicRows.point _ _ (by omega)]
    rfl
  have mix : (plainLinear (.batching .outer) (1 + r.outerMembers.length)).flatMap Event.nodes =
      [⟨.draw (.batching .outer) 0, .binary 1⟩] := by
    rw [← PublicRows.rows_nodes, PublicRows.linear _ _ (by omega)]
    rfl
  have done : (r.exit .outer).flatMap Event.nodes = [] := by
    rw [← PublicRows.rows_nodes, PublicRows.exit_rows]
    rfl
  let rounds := (sumcheck ⟨.outer, .binary, 6 + r.logT, 3, r.outerMembers, [], []⟩).flatMap
    Event.nodes
  refine ⟨⟨.draw .f2 0, .binary (6 + s.logT)⟩ :: ⟨.draw (.batching .outer) 0, .binary 1⟩ ::
    rounds, ?_, ?_⟩
  · rw [time, row_prices, List.map_cons, List.map_cons, round_prices, members, degrees]
    rfl
  obtain ⟨tail, whole⟩ : ∃ tail, reservedNodes s =
      r.frontEvents.flatMap Event.nodes ++ (r.outerEvents.flatMap Event.nodes ++ tail) :=
    ⟨_, (ReservedExtraction.JoinRows.reservedNodes_eq_events i a).trans (by simp only [List.append_assoc]; rfl)⟩
  have outer : r.outerEvents.flatMap Event.nodes = f.sparseEvents.flatMap Event.nodes ++
      (⟨.draw .f2 0, .binary (6 + s.logT)⟩ :: ⟨.draw (.batching .outer) 0, .binary 1⟩ ::
        rounds) := by
    rw [ReplayShape.outerEvents, front, Option.map_some, Option.getD_some]
    simp only [List.flatMap_append, point, mix, done, List.append_nil, List.cons_append,
      List.nil_append, List.append_assoc, rounds]
  rw [whole, List.flatMap_append, List.length_append, outer, ← head]
  simp only [List.length_append, List.append_assoc, ← List.drop_drop, List.drop_left]

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.OuterPrice
