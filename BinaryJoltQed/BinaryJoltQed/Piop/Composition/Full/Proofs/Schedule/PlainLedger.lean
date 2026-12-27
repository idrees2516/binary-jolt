import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Full.Headline
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.ReductionSpan
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.JoinRows

/-!
# At a shape with no add-on the full ledger is epoch 1's

Take a plain full shape `s` (`Schedule.PlainShape`: add-on mask 0 to 3, a public program, no
advice) whose epoch-1 core `s.core` has an admitted instance. This file compares the full ledger
of `s` with the two ledgers of epoch 1 at `s.core`.

* **The public ledger.** The full schedule is the epoch-1 schedule, entry by entry, and the full
  ledger's nodes are the epoch-1 public nodes (`schedule_eq`, `ledgerNodes_eq`).
* **The compressed ledger.** Epoch 1 reads its node errors from `compressedNodes`. The verifier
  draws the native coefficients of the cycle reduction and every family coefficient as one
  challenge. The public ledger lists the native row, then one row per family group with a claim
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`), and Rust prices
  each such row as its own phase (`grinding/phase.rs::loss`). The compressed ledger drops exactly
  those family rows and keeps every other row in order (`jointRows`). The full ledger keeps them:
  the joint span map gives the joint draw the native row and the family rows
  (`reductionLeadEvents`).
* **The errors.** So the joint draw's error at the joint span map is the compressed error of
  the joint draw plus the errors of the family rows (`jointRows_error`). It equals the compressed
  error only when no family group has a claim. Each family row costs one linear draw, so at a
  shape with a family claim, such as one with a load or store crossing, the joint span error is
  larger. Both totals keep the family rows: the sum of the full ledger's node errors is the
  epoch-1 ledger total `Epoch1.binaryJoltError s.core`, which is the compressed sum plus the
  family rows (`sum_ledgerNodes_eq`, `sum_compressed_add_family`).

## Main definitions

* `beforeReduction`, `jointDraws`: the epoch-1 events before the cycle reduction, and the draws
  of its joint challenge.
* `fullBeforeReduction`: the full events before the cycle reduction.

## Main results

* `schedule_eq`, `ledgerNodes_eq`: the full ledger is the epoch-1 public ledger.
* `publicNodes_split`: the epoch-1 public and compressed ledgers around the joint draw.
* `jointRows`, `jointRows_error`: the same for the full ledger and the rows of the joint span.
* `sum_ledgerNodes_eq`, `sum_compressed_add_family`, `total_eq_sum_ledgerNodes`: the totals.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.PlainLedger

open scoped ENNReal
open Ledger Ledger.Epoch1
open Spec.Full.Epoch1 (Shape ledgerBase_eq_ofShape ofShape_committed)
open Composition.Epoch1 (familyCoefficientRow compressedNodes)
open Composition.Epoch1.Configured (publicNodes publicNodes_eq publicNodes_nodup)
open Composition.Epoch1.RowBlocks (nativeRow batchRow familyRow)
open Composition.Epoch1.CrossingRegistration.AdmittedShape (Auxiliary)
open Composition.Epoch1.ReservedExtraction
open private JoinRows.reduction JoinRows.erase_groups from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.JoinRows
open private Composition.Epoch1.PublicLedger.linear_node from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PublicLedger

local notation "replay" => Composition.Epoch1.CrossingRegistration.AdmittedShape.replay

/-! ### The epoch-1 ledger around the joint draw -/

/-- **The epoch-1 events before the cycle reduction**: the BitZ front through the bytecode
batch.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def beforeReduction (r : ReplayShape) : List Ledger.Epoch1.Event :=
  r.frontEvents ++ r.outerEvents ++ r.slotEvents ++ r.cycleEvents ++ r.readEvents ++
    r.imageEvents ++ r.valueEvents ++ r.bytecodeEvents

/-- **The draws of the family coefficients of the cycle reduction**: one plain linear draw per
family group, left out when the group has no claim.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131` -/
def familyDraws (r : ReplayShape) : List Ledger.Epoch1.Event :=
  r.familyGroups.flatMap fun (family, tensor, deferred) =>
    draw (.familyGammas family) .plain [group (.linear (tensor + deferred)) 0]

/-- **The draws of the cycle reduction's joint challenge**: the native coefficients, then the
family coefficients.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:301` (the native
draw), `:306-317` (the family call), `:371` (`verify_in`: the native draw with no family),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`
(the family draws) -/
def jointDraws (r : ReplayShape) : List Ledger.Epoch1.Event :=
  plainLinear (.challenges .reduction) r.reduceChallenges ++ familyDraws r

/-- If `x` occurs at the same place on both sides and in neither prefix, the prefixes agree and
so do the suffixes. -/
theorem split_unique {α : Type} {x : α} :
    ∀ {l₁ m₁ l₂ m₂ : List α}, x ∉ l₁ → x ∉ m₁ →
      l₁ ++ x :: l₂ = m₁ ++ x :: m₂ → l₁ = m₁ ∧ l₂ = m₂
  | [], [], _, _, _, _, h => ⟨rfl, List.cons.inj h |>.2⟩
  | [], y :: _, _, _, _, hm, h => absurd (List.mem_cons.mpr (.inl (List.cons.inj h).1)) hm
  | y :: _, [], _, _, hl, _, h => absurd (List.mem_cons.mpr (.inl (List.cons.inj h).1.symm)) hl
  | _ :: _, _ :: _, _, _, hl, hm, h => by
    obtain ⟨head, tail⟩ := List.cons.inj h
    obtain ⟨pre, post⟩ := split_unique (fun mem => hl (.tail _ mem))
      (fun mem => hm (.tail _ mem)) tail
    exact ⟨head ▸ pre ▸ rfl, post⟩

/-- A node whose identifier occurs once in a list is not in the part before it. -/
theorem not_mem_of_nodup {pre rest : List Ledger.Epoch1.Node} {x : Ledger.Epoch1.Node}
    (nodup : ((pre ++ x :: rest).map (·.id)).Nodup) : x ∉ pre := fun mem => by
  have sub : List.Sublist [x, x] (pre ++ x :: rest) :=
    (List.singleton_sublist.mpr mem).append (List.singleton_sublist.mpr List.mem_cons_self)
  have twice := nodup.sublist (sub.map (·.id))
  simp at twice

/-- A row that is not a family row is in no list of family rows. -/
theorem not_mem_of_family {l : List Ledger.Epoch1.Node} {x : Ledger.Epoch1.Node}
    (family : ∀ n ∈ l, familyCoefficientRow n = true) (keeps : familyCoefficientRow x = false) :
    x ∉ l := fun mem => by
  rw [family x mem] at keeps
  exact Bool.noConfusion keeps

/-- A Sum-check window has round rows only, none of them a family row. -/
theorem sumcheck_keeps (w : Window) :
    ∀ n ∈ (sumcheck w).flatMap Event.nodes, familyCoefficientRow n = false := by
  intro n mem
  unfold sumcheck at mem
  split at mem
  · simp at mem
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Event.nodes,
      Window.nodes] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl

/-- **The cycle reduction's rows**: the native row, the family rows, the batching row, then
rows that are not family rows. -/
theorem reduction_nodes (r : ReplayShape) :
    ∃ rounds : List Ledger.Epoch1.Node,
      r.reductionEvents.flatMap Event.nodes =
        nativeRow :: ((familyDraws r).flatMap Event.nodes ++ batchRow :: rounds) ∧
      (∀ n ∈ rounds, familyCoefficientRow n = false) := by
  have native := Composition.Epoch1.PublicLedger.linear_node (.challenges .reduction)
    r.reduceChallenges (by unfold ReplayShape.reduceChallenges; omega)
  have batch (k : ℕ) : (plainLinear (.batching .reduction) (4 + k)).flatMap Event.nodes =
      [batchRow] :=
    Composition.Epoch1.PublicLedger.linear_node (.batching .reduction) (4 + k) (by omega)
  refine ⟨(sumcheck ⟨.reduction, .binary, r.logT, r.reduceDegree,
    if r.familyReduction then [List.replicate r.logT 2] else [], [], []⟩ ++
      r.exit .reduction).flatMap Event.nodes, ?_, ?_⟩
  · simp only [ReplayShape.reductionEvents, familyDraws, List.flatMap_append, native, batch,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · intro n mem
    rw [List.flatMap_append, List.mem_append] at mem
    rcases mem with mem | mem
    · exact sumcheck_keeps _ n mem
    · simp [ReplayShape.exit, Ledger.Epoch1.exit, Event.nodes] at mem

/-- The family draws have family rows only. -/
theorem familyDraws_family (r : ReplayShape) :
    ∀ n ∈ (familyDraws r).flatMap Event.nodes, familyCoefficientRow n = true := by
  intro n mem
  simpa using List.filter_eq_nil_iff.mp (JoinRows.erase_groups r.familyGroups) n mem

/-- **The epoch-1 public and compressed ledgers around the joint draw.** Take a shape with an
admitted instance. Its public ledger is the rows before the cycle reduction, the native row,
the family rows and the rest. Its compressed ledger is the same without the family rows. The
draws of the joint challenge have the native row and the family rows. This holds with or without
an integer reservation, the two branches of `compressedNodes`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131` -/
theorem publicNodes_split {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    ∃ post : List Ledger.Epoch1.Node,
      publicNodes core = (beforeReduction (ReplayShape.ofShape core)).flatMap Event.nodes ++
        nativeRow :: ((familyDraws (ReplayShape.ofShape core)).flatMap Event.nodes ++ post) ∧
      compressedNodes core = (beforeReduction (ReplayShape.ofShape core)).flatMap Event.nodes ++
        nativeRow :: post := by
  have admitted : Nonempty (Spec.Epoch1.Instance core) := ⟨i⟩
  let a : Auxiliary := ⟨⟨0, 0⟩, 0, []⟩
  let j := Classical.choice admitted
  obtain ⟨r, hr⟩ : ∃ r, replay j a = r := ⟨_, rfl⟩
  have shape : ReplayShape.ofShape core = r := by
    rw [ReplayShape.ofShape, dite_eq_left admitted]
    exact hr
  rw [shape]
  obtain ⟨rounds, red, keep⟩ := reduction_nodes r
  have family := familyDraws_family r
  have nodes : publicNodes core = (beforeReduction r).flatMap Event.nodes ++
      nativeRow :: ((familyDraws r).flatMap Event.nodes ++
        (batchRow :: rounds ++ r.openingEvents.flatMap Event.nodes)) := by
    rw [publicNodes_eq j a, hr, Composition.Epoch1.PublicLedger.nodes_split,
      Composition.Epoch1.PublicLedger.body]
    simp only [beforeReduction, List.flatMap_append, red, List.append_assoc, List.cons_append]
  refine ⟨batchRow :: rounds ++ r.openingEvents.flatMap Event.nodes, nodes, ?_⟩
  by_cases off : core.placement.integer = none
  · obtain ⟨tail, chosen, full⟩ := Composition.Epoch1.RowBlocks.selection j a off
    rw [compressedNodes, ite_eq_left off, chosen, hr]
    rw [chosen, hr] at full
    have unique := publicNodes_nodup core
    simp only [Composition.Epoch1.RowBlocks.Cut.full, List.append_assoc, List.singleton_append]
      at full
    have before := not_mem_of_nodup (full ▸ unique)
    have before' := not_mem_of_nodup (nodes ▸ unique)
    obtain ⟨pre, post⟩ := split_unique before before' (full.symm.trans nodes)
    have gamma : ∀ n ∈ (familyRow core).toList, familyCoefficientRow n = true := by
      unfold familyRow
      split <;> simp [familyCoefficientRow, Composition.Epoch1.RowBlocks.gammaRow]
    obtain ⟨-, rest⟩ :=
      split_unique (not_mem_of_family gamma rfl) (not_mem_of_family family rfl) post
    simp only [Composition.Epoch1.RowBlocks.Cut.compressed, pre, rest, List.append_assoc,
      List.cons_append, List.nil_append, List.append_eq]
  · rw [compressedNodes, ite_eq_right off]
    have project := JoinRows.reservedNodes_eq_events j a
    have filtered := JoinRows.reduction (replay j a) j.dimensions.hTrace.1
    rw [hr] at project filtered
    rw [red] at filtered
    have keepRounds : rounds.filter (fun n => !familyCoefficientRow n) = rounds :=
      List.filter_eq_self.mpr fun n mem => by simp [keep n mem]
    have erased : ((familyDraws r).flatMap Event.nodes).filter
        (fun n => !familyCoefficientRow n) = [] := JoinRows.erase_groups r.familyGroups
    simp only [List.filter_cons, List.filter_append, erased, keepRounds, List.nil_append]
      at filtered
    simp only [familyCoefficientRow, nativeRow, batchRow, Bool.not_false, ↓reduceIte,
      List.cons.injEq, true_and] at filtered
    rw [project, ← filtered]
    simp only [beforeReduction, List.flatMap_append, List.append_assoc, List.cons_append]

/-! ### The full ledger at a plain shape -/

/-- **The full events before the cycle reduction**: the front through the bytecode batch.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def fullBeforeReduction (full : Ledger.Full.FullShape) : List Ledger.Full.Event :=
  full.frontEvents ++ full.registrationEvents ++ full.keccakEvents ++ full.outerEvents ++
    full.slotEvents ++ full.cycleEvents ++ full.readEvents ++
    Ledger.Full.lift full.base.imageEvents ++ full.adviceEvents ++
    Ledger.Full.lift full.base.valueEvents ++ full.bytecodeEvents

/-- The full schedule is the events before the cycle reduction, the joint draw's rows, then the
host batch and the openings. -/
theorem schedule_split (full : Ledger.Full.FullShape) :
    full.schedule = fullBeforeReduction full ++ reductionLeadEvents full ++
      (reductionHostEvents full ++ full.openingEvents) := by
  simp only [Ledger.Full.FullShape.schedule, fullBeforeReduction, reductionEvents_eq,
    List.append_assoc]

/-- The nodes of lifted epoch-1 events are their epoch-1 nodes. -/
theorem ledgerNodes_lift (events : List Ledger.Epoch1.Event) :
    ledgerNodes (Ledger.Full.lift events) =
      (events.flatMap Event.nodes).map Ledger.Full.Node.ofBase := by
  simp [ledgerNodes, Ledger.Full.lift, List.flatMap_map, Ledger.Full.Event.nodes, List.map_flatMap]

variable {full : Ledger.Full.FullShape}

/-- At a plain ledger shape the events before the cycle reduction are epoch 1's. -/
theorem fullBeforeReduction_of_plain (plain : full.Plain) :
    fullBeforeReduction full = Ledger.Full.lift (beforeReduction full.base) := by
  simp only [fullBeforeReduction, beforeReduction,
    Ledger.Full.FullShape.frontEvents_of_plain plain,
    Ledger.Full.FullShape.outerEvents_of_plain plain,
    Ledger.Full.FullShape.slotEvents_of_plain plain,
    Ledger.Full.FullShape.cycleEvents_of_plain plain,
    Ledger.Full.FullShape.readEvents_of_plain plain,
    Ledger.Full.FullShape.bytecodeEvents_of_plain plain]
  simp [Ledger.Full.FullShape.registrationEvents, Ledger.Full.FullShape.keccakEvents,
    Ledger.Full.FullShape.adviceEvents, plain.bigint, plain.keccak, plain.advice]

/-- At a plain ledger shape the joint draw's rows are epoch 1's. -/
theorem reductionLeadEvents_of_plain (plain : full.Plain) :
    reductionLeadEvents full = Ledger.Full.lift (jointDraws full.base) := by
  by_cases family : full.base.familyReduction <;>
    simp [reductionLeadEvents, jointDraws, Ledger.Full.FullShape.reduceChallenges,
      ReplayShape.reduceChallenges, Ledger.Full.FullShape.familyEvents, ReplayShape.familyGroups,
      familyDraws, Ledger.Full.gammaEvents, Ledger.Full.FullShape.gfGroups,
      Ledger.Full.FullShape.integerCarrylessGroups, Ledger.Full.FullShape.straddleGroups,
      Ledger.Full.FullShape.familyReduction_of_plain plain,
      Ledger.Full.FullShape.ports_of_plain plain, plain.keccak, plain.bigint, plain.gf, plain.cl,
      family]

/-- The events before the cycle reduction do not read the image words of an uncommitted shape. -/
theorem beforeReduction_logImageWords (r : ReplayShape) (uncommitted : r.committed = false)
    (n : ℕ) : beforeReduction { r with logImageWords := n } = beforeReduction r := by
  cases r
  subst uncommitted
  rfl

/-- The draws of the joint challenge do not read the image words. -/
theorem jointDraws_logImageWords (r : ReplayShape) (n : ℕ) :
    jointDraws { r with logImageWords := n } = jointDraws r := by
  cases r
  rfl

/-- The joint challenge's rows are the native row, then the family rows. -/
theorem jointDraws_nodes (r : ReplayShape) :
    (jointDraws r).flatMap Event.nodes = nativeRow :: (familyDraws r).flatMap Event.nodes := by
  rw [jointDraws, List.flatMap_append, Composition.Epoch1.PublicLedger.linear_node
    (.challenges .reduction) r.reduceChallenges (by unfold ReplayShape.reduceChallenges; omega)]
  rfl

/-- At a plain shape the full ledger shape is plain, whatever the ledger inputs. -/
theorem ledgerShape_plain {s : Shape} (plain : Schedule.PlainShape s)
    (inputs : Spec.Full.Epoch1.LedgerInputs) : (s.ledgerShape inputs).Plain := by
  have keccak := Schedule.occupied_eq_false (k := .keccak) plain.enabled plain.xkeccak
  have bigint := Schedule.occupied_eq_false (k := .bigint) plain.enabled plain.xbigint
  have gf := Schedule.occupied_eq_false (k := .gfMultiply) plain.enabled plain.xgf128
  have cl := Schedule.occupied_eq_false (k := .carrylessMultiply) plain.enabled plain.zbc
  exact ⟨plain.xkeccak, plain.xbigint, by simp [Shape.ledgerShape, keccak],
    by simp [Shape.ledgerShape, bigint], by simp [Shape.ledgerShape, plain.noAdvice],
    by simp [Shape.ledgerShape, Shape.ledgerBase, Shape.product, gf],
    by simp [Shape.ledgerShape, Shape.ledgerBase, Shape.product, cl]⟩

/-- On a shape with an admitted instance, today's ledger shape has the public nodes. -/
theorem ofShape_nodes {core : Spec.Epoch1.Shape} (admitted : Nonempty (Spec.Epoch1.Instance core)) :
    (ReplayShape.ofShape core).nodes = publicNodes core := by
  rw [ReplayShape.ofShape, dite_eq_left admitted, publicNodes, dite_eq_left admitted]

variable {s : Shape}

/-- **At a plain shape the full schedule is the epoch-1 schedule**, entry by entry: each full
event is an epoch-1 event of `s.core` (`Event.base`). The core needs an admitted instance, since
today's ledger shape reads one.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
theorem schedule_eq (plain : Schedule.PlainShape s)
    (admitted : Nonempty (Spec.Epoch1.Instance s.core)) (inputs : Spec.Full.Epoch1.LedgerInputs) :
    (s.ledgerShape inputs).schedule = Ledger.Full.lift (ReplayShape.ofShape s.core).schedule := by
  rw [Ledger.Full.FullShape.schedule_eq_of_plain (ledgerShape_plain plain inputs)]
  show Ledger.Full.lift s.ledgerBase.schedule = _
  rw [ledgerBase_eq_ofShape plain admitted,
    Spec.Full.Epoch1.schedule_logImageWords _ (ofShape_committed _)]

/-- **At a plain shape the full ledger's nodes are the epoch-1 public nodes**, in order, each as
a full node (`Node.ofBase`). -/
theorem ledgerNodes_eq (plain : Schedule.PlainShape s)
    (admitted : Nonempty (Spec.Epoch1.Instance s.core)) (inputs : Spec.Full.Epoch1.LedgerInputs) :
    ledgerNodes (s.ledgerShape inputs).schedule =
      (publicNodes s.core).map Ledger.Full.Node.ofBase := by
  rw [schedule_eq plain admitted, ledgerNodes_lift]
  exact congrArg (List.map _) (ofShape_nodes admitted)

/-- **At a plain shape the compressed ledger drops exactly the family rows of the joint draw.**
The full ledger at `s` is `pre`, the native row, the family rows `family`, then `post`, each as a
full node. Here `pre` are the rows of the events before the cycle reduction, and the native row
and `family` are the rows of the joint draw (`reductionLeadEvents`): the rows that the joint span
map gives that draw. The epoch-1 compressed ledger of `s.core` is `pre`, the native row, `post`.
Every row of `family` is a family coefficient row.

Rust prices each row as its own phase (`grinding/phase.rs::loss`) and draws one coefficient per
family claim (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`) right
after the native coefficients
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:301`, `:306-317`). -/
theorem jointRows (plain : Schedule.PlainShape s) (i : Spec.Epoch1.Instance s.core)
    (inputs : Spec.Full.Epoch1.LedgerInputs) :
    ∃ pre family post : List Ledger.Epoch1.Node,
      ledgerNodes (fullBeforeReduction (s.ledgerShape inputs)) =
        pre.map Ledger.Full.Node.ofBase ∧
      ledgerNodes (reductionLeadEvents (s.ledgerShape inputs)) =
        (nativeRow :: family).map Ledger.Full.Node.ofBase ∧
      ledgerNodes (s.ledgerShape inputs).schedule =
        (pre ++ nativeRow :: (family ++ post)).map Ledger.Full.Node.ofBase ∧
      compressedNodes s.core = pre ++ nativeRow :: post ∧
      ∀ n ∈ family, familyCoefficientRow n = true := by
  obtain ⟨post, nodes, compressed⟩ := publicNodes_split i
  have base : (s.ledgerShape inputs).base =
      { ReplayShape.ofShape s.core with logImageWords := 0 } := ledgerBase_eq_ofShape plain ⟨i⟩
  have lp := ledgerShape_plain plain inputs
  refine ⟨(beforeReduction (ReplayShape.ofShape s.core)).flatMap Event.nodes,
    (familyDraws (ReplayShape.ofShape s.core)).flatMap Event.nodes, post, ?_, ?_, ?_, compressed,
    familyDraws_family _⟩
  · rw [fullBeforeReduction_of_plain lp, ledgerNodes_lift, base,
      beforeReduction_logImageWords _ (ofShape_committed _)]
  · rw [reductionLeadEvents_of_plain lp, ledgerNodes_lift, base, jointDraws_logImageWords,
      jointDraws_nodes]
  · rw [ledgerNodes_eq plain ⟨i⟩, nodes]

/-- **The joint draw's span error is its compressed error plus the family rows.** At the joint
span map the joint draw takes the errors of all the rows of `reductionLeadEvents`
(`spanLedgerError_jointSpan_root`). Epoch 1 reads its error from the compressed ledger at the
same position `pre.length`, the native row. The difference is the errors of the family rows,
one per family group with a claim. Each family row is a linear draw of positive error, so the two
agree only when no family group has a claim. -/
theorem jointRows_error (plain : Schedule.PlainShape s) (i : Spec.Epoch1.Instance s.core)
    (inputs : Spec.Full.Epoch1.LedgerInputs) :
    ∃ pre family : List Ledger.Epoch1.Node,
      (ledgerNodes (fullBeforeReduction (s.ledgerShape inputs))).length = pre.length ∧
      (compressedNodes s.core)[pre.length]? = some nativeRow ∧
      ((ledgerNodes (reductionLeadEvents (s.ledgerShape inputs))).map (·.charge.error)).sum =
        nativeRow.price.error + (family.map (·.price.error)).sum ∧
      family.length = (reductionFamilyCounts (s.ledgerShape inputs)).countP (· ≠ 0) ∧
      ∀ n ∈ family, familyCoefficientRow n = true := by
  obtain ⟨pre, family, post, before, lead, -, compressed, rows⟩ := jointRows plain i inputs
  have count := length_ledgerNodes_reductionLeadEvents (s.ledgerShape inputs)
  rw [lead, List.length_map, List.length_cons] at count
  refine ⟨pre, family, by rw [before, List.length_map], ?_, ?_, by omega, rows⟩
  · rw [compressed, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [lead, List.map_map, List.map_cons, List.sum_cons]
    rfl

/-- **The full ledger total is the sum of its node errors.** -/
theorem total_eq_sum_ledgerNodes (P : FullProtocolParts) (s : Shape) :
    P.total s = ((ledgerNodes (P.ledger s).schedule).map (·.charge.error)).sum :=
  rfl

/-- **At a plain shape the full node errors sum to the epoch-1 ledger total**
`Epoch1.binaryJoltError s.core`, the bound of the epoch-1 path statement
(`binaryJolt_pathError_le`). -/
theorem sum_ledgerNodes_eq (plain : Schedule.PlainShape s)
    (admitted : Nonempty (Spec.Epoch1.Instance s.core)) (inputs : Spec.Full.Epoch1.LedgerInputs) :
    ((ledgerNodes (s.ledgerShape inputs).schedule).map (·.charge.error)).sum =
      Composition.Epoch1.binaryJoltError s.core := by
  rw [ledgerNodes_eq plain admitted, List.map_map, Composition.Epoch1.binaryJoltError,
    ReplayShape.ledgerError, ofShape_nodes admitted]
  rfl

/-- **The epoch-1 total is the compressed sum plus the family rows.** At a plain shape the
compressed node errors and the errors of the family rows of the joint draw add up to the epoch-1
ledger total. The family rows are the rows of `reductionLeadEvents` after the native row. -/
theorem sum_compressed_add_family (plain : Schedule.PlainShape s)
    (i : Spec.Epoch1.Instance s.core) (inputs : Spec.Full.Epoch1.LedgerInputs) :
    ∃ family : List Ledger.Epoch1.Node,
      ledgerNodes (reductionLeadEvents (s.ledgerShape inputs)) =
        (nativeRow :: family).map Ledger.Full.Node.ofBase ∧
      ((compressedNodes s.core).map (·.price.error)).sum + (family.map (·.price.error)).sum =
        Composition.Epoch1.binaryJoltError s.core := by
  obtain ⟨pre, family, post, -, lead, nodes, compressed, -⟩ := jointRows plain i inputs
  refine ⟨family, lead, ?_⟩
  rw [← sum_ledgerNodes_eq plain ⟨i⟩ inputs, nodes, compressed, List.map_map]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  change _ = (pre.map (·.price.error)).sum + (nativeRow.price.error +
    ((family.map (·.price.error)).sum + (post.map (·.price.error)).sum))
  ring

end BinaryJoltQed.Piop.Composition.Full.PlainLedger
