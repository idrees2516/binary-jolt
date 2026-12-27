import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Ledger
import BinaryJoltQed.Piop.Composition.Full.Interface.Host
import BinaryJoltQed.Piop.Composition.Full.Interface.Offsets

/-!
# One ordered decomposition of the host's stages

The verifier after the commitments is a list of stages in Rust's order. Some stages are the
host's own. At four of them the add-ons run their exchanges. Each stage draws its challenges in
one section of the ledger. This file records all of that in one list, `hostSegments`. The stage
order, the exchange positions and the ledger sections are read off it, so they cannot drift
apart.

The list also fixes where each exchange's rows sit in the ledger. A ledger layout
(`LedgerLayout`) gives the rows of each stage and says that the ledger is those rows in the
list's order. Then the rows reserved at an exchange position start at a fixed offset
(`LedgerLayout.slotOffset`). The offsets of two positions are ordered as their stages, and their
rows never overlap (`LedgerLayout.slot_disjoint`).

## Main definitions

* `StagePart`: what a stage is in the decomposition: the host's, an exchange, or carried by one.
* `HostSegment`, `hostSegments`: the stages in Rust's order, each with its part and ledger
  section.
* `ExchangePosition.segmentIndex`: the place of a position's exchanges in the list.
* `LedgerLayout`: the ledger as the rows of the stages, in the list's order.

## Main results

* `hostSegments_stages`, `hostSegments_ledgerSection`, `hostSegments_sections`: the stage
  order and the ledger sections are projections of the list.
* `LedgerLayout.schedule_split`: the ledger is the rows before a position, the position's rows,
  then the rest.
* `LedgerLayout.slot_disjoint`: the rows of two positions occupy disjoint, ordered ranges.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Schedule (Stage LedgerSection)
open Spec.Full.Epoch1 (Shape)

/-- **What a stage is in the decomposition of the host.**

* `host`: the host runs the stage itself.
* `exchanges p`: the add-ons' exchanges at the position `p` run at this stage.
* `carried p`: an add-on stage whose work the exchanges at `p` carry. It adds no move and no
  ledger row of its own.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
inductive StagePart
  | host
  | exchanges (p : ExchangePosition)
  | carried (p : ExchangePosition)
  deriving DecidableEq, Repr

/-- The position whose exchanges run at a stage of this part, if any. -/
def StagePart.exchange? : StagePart → Option ExchangePosition
  | .exchanges p => some p
  | _ => none

/-- Whether an add-on's exchanges cover a stage of this part. -/
def StagePart.isAddon : StagePart → Bool
  | .host => false
  | _ => true

/-- **One stage of the decomposition.** The stage, its part, and the ledger section that holds
its draws. The commitments and the final checks draw nothing after the sheet message, so they
have no section. -/
structure HostSegment where
  /-- The stage. -/
  stage : Stage
  /-- What the stage is: the host's, an exchange, or carried by one. -/
  part : StagePart
  /-- The ledger section of the stage's draws. -/
  ledger : Option LedgerSection
  deriving DecidableEq, Repr

open StagePart ExchangePosition Schedule.LedgerSection in
/-- **The stages of the verifier in Rust's order**, each with its part and ledger section.

* Before `spartan.outer`, the Xbigint front anchors the exchanges `beforeOuter`. Xbigint's
  registration and the Keccak chain with its RAM gathers are carried by them.
* Before `router.slots`, the product registration anchors `beforeSlots`.
* After `router.cycles`, the Xbigint records anchor `afterCycles`. The product reads are
  carried.
* At the start of `memory.bytecode`, the Keccak record phase anchors `beforeBytecode`. The
  product preparation and the Keccak finish are carried.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
def hostSegments : List HostSegment :=
  [⟨.commit, host, none⟩,
    ⟨.mFront, host, some front⟩,
    ⟨.bigintFront, exchanges beforeOuter, some front⟩,
    ⟨.bigintRegistration, carried beforeOuter, some registration⟩,
    ⟨.keccakNative, carried beforeOuter, some keccak⟩,
    ⟨.keccakRam, carried beforeOuter, some keccak⟩,
    ⟨.spartanOuter, host, some outer⟩,
    ⟨.mRegistration, host, some slots⟩,
    ⟨.productRegistration, exchanges beforeSlots, some slots⟩,
    ⟨.crossingValues, host, some slots⟩,
    ⟨.routerSlots, host, some slots⟩,
    ⟨.routerCycles, host, some cycles⟩,
    ⟨.crossingWeights, host, some cycles⟩,
    ⟨.bigintRecords, exchanges afterCycles, some cycles⟩,
    ⟨.productReads, carried afterCycles, some cycles⟩,
    ⟨.coverage, host, some cycles⟩,
    ⟨.pointerCertificate, host, some cycles⟩,
    ⟨.memoryRead, host, some read⟩,
    ⟨.memoryImage, host, some image⟩,
    ⟨.adviceReduction, host, some advice⟩,
    ⟨.memoryValue, host, some value⟩,
    ⟨.bytecodeChallenges, host, some bytecode⟩,
    ⟨.keccakRecords, exchanges beforeBytecode, some bytecode⟩,
    ⟨.productPreparation, carried beforeBytecode, some bytecode⟩,
    ⟨.portParameters, host, some bytecode⟩,
    ⟨.memoryBytecode, host, some bytecode⟩,
    ⟨.keccakFinish, carried beforeBytecode, some bytecode⟩,
    ⟨.reduceCycles, host, some reduction⟩,
    ⟨.columnOpening, host, some opening⟩,
    ⟨.sheetFold, host, some opening⟩,
    ⟨.traceOpening, host, some opening⟩,
    ⟨.auxiliaryOpening, host, some opening⟩,
    ⟨.adviceOpening, host, some opening⟩,
    ⟨.finish, host, none⟩]

/-! ### The stage order and the ledger sections are projections -/

/-- **The stage order is the decomposition's.** -/
theorem hostSegments_stages : hostSegments.map HostSegment.stage = Stage.all := by
  decide

/-- **Each stage's ledger section is the decomposition's.** -/
theorem hostSegments_ledgerSection :
    ∀ e ∈ hostSegments, e.stage.ledgerSection = e.ledger := by
  decide

/-- **The ledger sections, in ledger order, are those of the decomposition.** Each section is
one run of consecutive stages. -/
theorem hostSegments_sections :
    (hostSegments.filterMap HostSegment.ledger).dedup = LedgerSection.all := by
  decide

/-- **The exchange positions in the order the verifier runs them.** -/
theorem hostSegments_exchanges :
    hostSegments.filterMap (·.part.exchange?) =
      [.beforeOuter, .beforeSlots, .afterCycles, .beforeBytecode] := by
  decide

/-! ### Where the exchanges of a position sit -/

/-- **The place of a position's exchanges in the decomposition.** -/
def ExchangePosition.segmentIndex : ExchangePosition → ℕ
  | .beforeOuter => 2
  | .beforeSlots => 8
  | .afterCycles => 13
  | .beforeBytecode => 22

/-- **The segment at a position's index anchors that position.** -/
theorem ExchangePosition.segment_part (p : ExchangePosition) :
    (hostSegments[p.segmentIndex]?).map HostSegment.part = some (.exchanges p) := by
  cases p <;> decide

/-- **The stage where a position's exchanges run**, read off the decomposition. -/
def ExchangePosition.segmentStage (p : ExchangePosition) : Stage :=
  ((hostSegments[p.segmentIndex]?).map HostSegment.stage).getD .commit

/-- **No other segment anchors the position.** -/
theorem ExchangePosition.segment_unique (p : ExchangePosition) (i : ℕ)
    (h : (hostSegments[i]?).map HostSegment.part = some (.exchanges p)) :
    i = p.segmentIndex := by
  have all : ∀ j : Fin hostSegments.length,
      ∀ q ∈ [ExchangePosition.beforeOuter, .beforeSlots, .afterCycles, .beforeBytecode],
      (hostSegments[j.1]?).map HostSegment.part = some (.exchanges q) → j.1 = q.segmentIndex := by
    decide
  by_cases small : i < hostSegments.length
  · exact all ⟨i, small⟩ p (by cases p <;> simp) h
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt small)] at h
    simp at h

/-! ### The ledger laid out over the decomposition -/

/-- **The ledger of a shape as the rows of its stages, in the decomposition's order.**

* `rows st` are the ledger rows that the stage `st` draws.
* The ledger is the rows of the stages, in order.
* The rows reserved at a position are the rows of its anchor stage.
* A carried stage has no rows: its draws are the exchanges' rows at the anchor.

One layout fixes every offset at once. Separate infix witnesses for each position could place
two positions on the same rows, or leave a gap that shifts the next exchange.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
structure LedgerLayout (H : Host) (s : Shape) where
  /-- The ledger rows of each stage. -/
  rows : Stage → List Ledger.Full.Event
  /-- The ledger is the rows of the stages, in the decomposition's order. -/
  schedule_eq : H.schedule s = hostSegments.flatMap fun e => rows e.stage
  /-- The rows reserved at a position are its anchor stage's rows. -/
  slotEvents_eq : ∀ p, H.slotEvents s p = rows p.segmentStage
  /-- A carried stage has no rows of its own. -/
  carried_nil : ∀ e ∈ hostSegments, ∀ p, e.part = .carried p → rows e.stage = []

/-- A list's `flatMap` splits at an index: the part before it, the element there, the rest. -/
theorem flatMap_eq_take_getElem_drop {α β : Type*} (l : List α) (f : α → List β) {i : ℕ}
    (small : i < l.length) :
    l.flatMap f = (l.take i).flatMap f ++ f l[i] ++ (l.drop (i + 1)).flatMap f := by
  have whole := congrArg (List.flatMap f) (List.take_append_drop i l)
  rw [List.drop_eq_getElem_cons small, List.flatMap_append, List.flatMap_cons] at whole
  rw [← whole, List.append_assoc]

namespace LedgerLayout

variable {H : Host} {s : Shape} (L : LedgerLayout H s)

/-- The rows of the first `i` stages of the decomposition. -/
def before (i : ℕ) : List Ledger.Full.Event :=
  (hostSegments.take i).flatMap fun e => L.rows e.stage

/-- **The offset of a position's rows**: the ledger nodes of the stages before its anchor. -/
def slotOffset (p : ExchangePosition) : ℕ :=
  (ledgerNodes (L.before p.segmentIndex)).length

/-- **The ledger is the rows before a position, the position's rows, then the rest.** -/
theorem schedule_split (p : ExchangePosition) :
    H.schedule s = L.before p.segmentIndex ++ H.slotEvents s p ++
      (hostSegments.drop (p.segmentIndex + 1)).flatMap fun e => L.rows e.stage := by
  have small : p.segmentIndex < hostSegments.length := by cases p <;> decide
  have stage : hostSegments[p.segmentIndex].stage = p.segmentStage := by
    simp [ExchangePosition.segmentStage, List.getElem?_eq_getElem small]
  rw [L.schedule_eq, L.slotEvents_eq, before, ← stage]
  exact flatMap_eq_take_getElem_drop _ _ small

/-- The nodes before a later stage include the nodes before an earlier one. -/
theorem before_length_mono {i j : ℕ} (h : i ≤ j) :
    (ledgerNodes (L.before i)).length ≤ (ledgerNodes (L.before j)).length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [before, ledgerNodes, List.take_add, List.flatMap_append, List.length_append]
  omega

/-- **The rows of an earlier position end before those of a later one start.** Positions run in
the order of their anchors, so their ranges of ledger nodes are ordered and disjoint. -/
theorem slot_disjoint {p q : ExchangePosition} (lt : p.segmentIndex < q.segmentIndex) :
    L.slotOffset p + (ledgerNodes (H.slotEvents s p)).length ≤ L.slotOffset q := by
  have small : p.segmentIndex < hostSegments.length := by cases p <;> decide
  have stage : hostSegments[p.segmentIndex].stage = p.segmentStage := by
    simp [ExchangePosition.segmentStage, List.getElem?_eq_getElem small]
  have next : L.before (p.segmentIndex + 1) = L.before p.segmentIndex ++ H.slotEvents s p := by
    rw [before, before, List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem small]
    simp [stage, L.slotEvents_eq]
  have mono := L.before_length_mono (Nat.succ_le_of_lt lt)
  rw [next, ledgerNodes, List.flatMap_append, List.length_append] at mono
  exact mono

/-- **The reserved rows sit inside the ledger**, as the host's law `slotEvents_infix` asks. The
layout gives this for every position at once. -/
theorem slotEvents_infix (L : LedgerLayout H s) (p : ExchangePosition) :
    H.slotEvents s p <:+: H.schedule s := by
  rw [L.schedule_split p]
  exact ⟨L.before p.segmentIndex, _, rfl⟩

end LedgerLayout

end BinaryJoltQed.Piop.Composition.Full
