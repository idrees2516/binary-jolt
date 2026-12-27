import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ProductExchanges

/-!
# The rows of the BitZ front under Xbigint, phase by phase

Under Xbigint the ledger opens with the BitZ front of the arithmetic classes. This file cuts its
rows into the four phases that Rust runs, and counts the ledger nodes of each.

The phases are the prime phase, the integer argument over $\mathbb{F}_q$, the auxiliary
commitment and the exponent forest (`FullShape.frontEvents_eq`). The integer argument holds the
joint draw $\tau \| \eta$, the outer rounds, the coefficients $\lambda$ and the inner rounds. With
the Keccak GKR in shared ticks, the forest's rows also hold the Keccak rows.

Exact pricing reads only the number of nodes. So each phase's count is the width lemma that its
pricing needs.

* The prime phase has one node for a sampled prime: the sampler's draws, read as one vector.
* The integer argument has one node for a nonempty joint draw, one per outer round, one for the
  coefficients $\lambda$ and one per inner round.
* The auxiliary commitment has none: its sample draw is a draw of the opening.
* The lone forest has one node per nonempty point, one per layer round, one per child point and
  one for the combination.

## Main definitions

* `FullShape.frontForestRows`: the exponent forest, alone or with the Keccak GKR in shared ticks.
* `forestDraws`: the number of priced draws of an exponent forest.

## Main results

* `FullShape.frontEvents_eq`: the front is its four phases in order.
* `length_ledgerNodes_primeEvents`, `length_ledgerNodes_arithmeticEvents`,
  `length_ledgerNodes_auxiliaryCommitEvents`, `length_ledgerNodes_exponentEvents`: the node
  count of each phase.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Ledger (ChallengeGroup GroupKind group)
open Ledger.Epoch1 (coordinates FrontShape)
open Ledger.Full (FullShape ArithmeticFront lift)

/-! ### The phases -/

namespace FullShape

variable (full : FullShape)

/-- **The exponent forest of a front, as the ledger lists it.** With the Keccak GKR and a forest
of at least one layer, the two share ticks, and the Keccak rows sit inside the forest's rows.
Otherwise the forest runs alone.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def frontForestRows (front : FrontShape) : List Ledger.Full.Event :=
  match full.keccak with
  | some shape =>
    if 0 < Ledger.Full.forestLayers front then Ledger.Full.sharedExponentEvents front shape
    else lift front.exponentEvents
  | none => lift front.exponentEvents

/-- **The front under Xbigint is its four phases in order.** First the prime phase, then the
integer argument, then the auxiliary commitment, then the exponent forest.

Read `xbigint` and `occupied` as the case where the front exists: Xbigint is on and some
arithmetic class is occupied.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem frontEvents_eq (arithmetic : ArithmeticFront) (xbigint : full.xbigint = true)
    (occupied : full.arithmetic = some arithmetic) :
    full.frontEvents =
      lift arithmetic.primeEvents ++ lift arithmetic.arithmeticEvents ++
        lift arithmetic.front.auxiliaryCommitEvents ++ frontForestRows full arithmetic.front := by
  simp only [Ledger.Full.FullShape.frontEvents, xbigint, ite_true, occupied, Option.map_some,
    Option.getD_some, Ledger.Full.FullShape.chainedFront, ArithmeticFront.openingEvents]
  unfold frontForestRows
  cases full.keccak with
  | none => simp [List.append_assoc]
  | some shape => split_ifs <;> simp [List.append_assoc]

end FullShape

/-! ### Node counts -/

/-- **Lifted rows keep their nodes.** An epoch-1 row has as many full ledger nodes as epoch-1
nodes. -/
theorem length_ledgerNodes_lift (events : List Ledger.Epoch1.Event) :
    (ledgerNodes (lift events)).length =
      (events.flatMap Ledger.Epoch1.Event.nodes).length := by
  simp [ledgerNodes, lift, List.length_flatMap, Ledger.Full.Event.nodes, Function.comp_def]

/-- **A priced draw of one part has one node, or none when it draws nothing.** This holds over
every field. -/
theorem length_nodes_fieldDraw (site : Ledger.Epoch1.Site) (field : Ledger.Epoch1.Field)
    {guard : Ledger.Epoch1.Guard} (priced : guard.priced = true) (groups : List ChallengeGroup) :
    ((Ledger.Epoch1.fieldDraw site field guard [groups]).flatMap
        Ledger.Epoch1.Event.nodes).length = if coordinates groups = 0 then 0 else 1 := by
  unfold Ledger.Epoch1.fieldDraw
  by_cases zero : coordinates groups = 0
  · simp [zero]
  · simp [zero, Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Squeeze.nodes, priced]

/-- **A draw of the opening has no node.** The analysis of the opening prices it. -/
theorem length_nodes_openingDraw (site : Ledger.Epoch1.Site) (groups : List ChallengeGroup) :
    ((Ledger.Epoch1.draw site .opening [groups]).flatMap Ledger.Epoch1.Event.nodes).length = 0 := by
  unfold Ledger.Epoch1.draw Ledger.Epoch1.fieldDraw
  split_ifs <;> simp [Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Squeeze.nodes,
    Ledger.Epoch1.Guard.priced]

/-- **A Sum-check without members has one node per round.** -/
theorem length_nodes_sumcheck (stage : Ledger.Epoch1.Stage) (field : Ledger.Epoch1.Field)
    (rounds degree : ℕ) :
    ((Ledger.Epoch1.sumcheck ⟨stage, field, rounds, degree, [], [], []⟩).flatMap
        Ledger.Epoch1.Event.nodes).length = rounds := by
  have degrees : Ledger.hostedDegrees rounds degree [] = List.replicate rounds degree := by
    simp [Ledger.hostedDegrees, Hosted.paddedDegree, List.ofFn_const]
  unfold Ledger.Epoch1.sumcheck
  rw [degrees]
  split_ifs with empty
  · simp only [List.isEmpty_iff, List.replicate_eq_nil_iff] at empty
    simp [empty]
  · simp [Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Window.nodes, Ledger.Epoch1.Window.degrees,
      degrees]

/-- The number of priced draws of the prime phase: one for a sampled prime, none for a fixed
one. -/
def primeDraws : Spec.BitzPrime → ℕ
  | .sampled _ => 1
  | .fixed => 0

/-- **The prime phase has one node for a sampled prime.** The sampler's draws are one priced
squeeze of one part, and the work-reservation check has no node. Rust draws them one at a time;
the ledger and the spec each read them as one vector.
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_stream` -/
theorem length_ledgerNodes_primeEvents (arithmetic : ArithmeticFront) :
    (ledgerNodes (lift arithmetic.primeEvents)).length =
      primeDraws arithmetic.front.plan.prime := by
  rw [length_ledgerNodes_lift]
  unfold ArithmeticFront.primeEvents
  cases arithmetic.front.plan.prime with
  | fixed => simp [Ledger.Epoch1.Event.nodes, primeDraws]
  | sampled choice =>
    have pos : coordinates (group (.linear arithmetic.front.primeDraws) 0) ≠ 0 := by
      rw [coordinates_group]
      simp [GroupKind.len, FrontShape.primeDraws]
    simp [Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Squeeze.nodes, Ledger.Epoch1.Guard.priced,
      primeDraws, pos]

/-- **The integer argument has a node per priced draw.** One for the joint draw of
$m + E - 1$ coordinates when it is nonempty, one per outer round, one for the $3E \ge 3$
coefficients $\lambda$, and one per inner round. Its absorbs and checks have none.
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` -/
theorem length_ledgerNodes_arithmeticEvents (arithmetic : ArithmeticFront) :
    (ledgerNodes (lift arithmetic.arithmeticEvents)).length =
      (if arithmetic.front.plan.logSlots + (arithmetic.equations - 1) = 0 then 0 else 1) +
        arithmetic.front.plan.logSlots + 1 + arithmetic.front.plan.logBits := by
  have joint : coordinates arithmetic.jointGroups =
      arithmetic.front.plan.logSlots + (arithmetic.equations - 1) := by
    rw [ArithmeticFront.jointGroups, coordinates_append, coordinates_group, coordinates_group]
    rfl
  have lambda : coordinates (group (.linear
      (Integer.BitzVersion.xbigint.lambdaCount arithmetic.classes)) 0) ≠ 0 := by
    rw [coordinates_group]
    simp only [GroupKind.len, Integer.BitzVersion.lambdaCount, Integer.BitzVersion.frontEquations]
    have := le_max_left 1 (max arithmetic.classes.mEquations
      (if Integer.BitzVersion.xbigint.coversBigint arithmetic.classes then
        Integer.bigintEquationCount else 0))
    omega
  rw [length_ledgerNodes_lift]
  simp only [ArithmeticFront.arithmeticEvents, List.flatMap_append, List.length_append,
    length_nodes_fieldDraw _ _ (show (Ledger.Epoch1.Guard.phase 1).priced = true from rfl),
    length_nodes_sumcheck, joint, lambda]
  simp [Ledger.Epoch1.Event.nodes]

/-- **The auxiliary commitment has no node.** Its sample positions are a draw of the opening,
which the opening's analysis prices; its root and answers are absorbs.
`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::commit_stream` -/
theorem length_ledgerNodes_auxiliaryCommitEvents (front : FrontShape) :
    (ledgerNodes (lift front.auxiliaryCommitEvents)).length = 0 := by
  rw [length_ledgerNodes_lift]
  unfold FrontShape.auxiliaryCommitEvents
  split_ifs
  · simp only [List.flatMap_append, List.length_append, length_nodes_openingDraw]
    simp [Ledger.Epoch1.Event.nodes]
  · rfl

/-- **The number of priced draws of the forest's layers**: per layer, one per round and one for
the child point. -/
def layerDraws {bits : ℕ} (schedule : Integer.ExponentSchedule bits) : ℕ :=
  ((List.range schedule.layerCount).map fun layer => schedule.parentVars layer + 1).sum

/-- **The number of priced draws of an exponent forest.** One for the column point when it has a
coordinate, one for the slot point when it has one, then per layer one per round and one for
the child point, and one for the combination of the claim tables. -/
def forestDraws {bits : ℕ} (schedule : Integer.ExponentSchedule bits) : ℕ :=
  (if schedule.maxColumnLog = 0 then 0 else 1) +
    ((if schedule.slotLog = 0 then 0 else 1) + (layerDraws schedule + 1))

/-- **One lone layer has one node per round and one for its child point.** -/
theorem length_nodes_layer {bits : ℕ} (schedule : Integer.ExponentSchedule bits) (layer : ℕ) :
    ((Ledger.Epoch1.sumcheck
        ⟨.exponentLayer layer, .binary, schedule.parentVars layer, 4, [], [], []⟩ ++
      ([.absorb (.exponentChildren layer), .check (.layerProduct layer)] :
        List Ledger.Epoch1.Event) ++
      Ledger.Epoch1.draw (.exponentChild layer) (.phase 1) [group (.point 2) 0]).flatMap
        Ledger.Epoch1.Event.nodes).length = schedule.parentVars layer + 1 := by
  simp only [List.flatMap_append, List.length_append, length_nodes_sumcheck, Ledger.Epoch1.draw,
    length_nodes_fieldDraw _ _ (show (Ledger.Epoch1.Guard.phase 1).priced = true from rfl),
    coordinates_group]
  simp [Ledger.Epoch1.Event.nodes, GroupKind.len]

/-- **The lone exponent forest has one node per priced draw** (`forestDraws`), or none without a
forest. Its absorbs and checks have none.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent` -/
theorem length_ledgerNodes_exponentEvents (front : FrontShape) :
    (ledgerNodes (lift front.exponentEvents)).length =
      (front.plan.toExponentSchedule.map forestDraws).getD 0 := by
  rw [length_ledgerNodes_lift]
  unfold FrontShape.exponentEvents
  cases front.plan.toExponentSchedule with
  | none => rfl
  | some schedule =>
    have phase : (Ledger.Epoch1.Guard.phase 1).priced = true := rfl
    have layers : (((List.range schedule.layerCount).flatMap fun layer =>
        Ledger.Epoch1.sumcheck
            ⟨.exponentLayer layer, .binary, schedule.parentVars layer, 4, [], [], []⟩ ++
          ([.absorb (.exponentChildren layer), .check (.layerProduct layer)] :
            List Ledger.Epoch1.Event) ++
          Ledger.Epoch1.draw (.exponentChild layer) (.phase 1) [group (.point 2) 0]).flatMap
            Ledger.Epoch1.Event.nodes).length =
        layerDraws schedule := by
      rw [List.flatMap_assoc, List.length_flatMap, layerDraws]
      simp only [length_nodes_layer]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_append, List.length_append, Option.map_some, Option.getD_some]
    rw [layers]
    simp only [Ledger.Epoch1.draw, length_nodes_fieldDraw _ _ phase, coordinates_group,
      GroupKind.len, forestDraws]
    split_ifs <;> simp [Ledger.Epoch1.Event.nodes] at * <;> omega

end BinaryJoltQed.Piop.Composition.Full
