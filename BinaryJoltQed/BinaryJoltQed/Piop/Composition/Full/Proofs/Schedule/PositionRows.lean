import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.BodyRows
import BinaryJoltQed.Piop.Composition.Full.Interface.Examples

/-!
# The rows reserved at a position, add-on by add-on

`LedgerLayout.schedule_eq_bodyRows` asks that the rows the host reserves at each position be
the rows of the exchanges that run there (`positionRows`). The host's law `slotEvents_infix` and
the add-on law `AddonPricesMatch` do not say it alone. This file states what the equality needs,
derives the premise from it, and proves both needs from the add-ons' proofs.

Two facts give the equality.

* The reserved rows are the add-ons' rows, one add-on after another, in the order
  `Addon.exchangeOrder` (`ReservedRowsAssemble`).
* An exchange that does not run has no rows (`IdleExchangesEmpty`).

The add-ons' proofs give both. Take one proved add-on per add-on with exchanges, in body order,
whose rows assemble into the reserved rows (`EventsAssemble`). Then the first fact holds
(`reservedRowsAssemble_of_extensions`). Each add-on's `AddonPricesMatch` gives the second
(`idleExchangesEmpty_of_proved`).

At every position the body runs the exchanges in the same add-on order: Xbigint, Xkeccak, the
GF product, the CL product. Each exchange runs at one stage at most. So the rows of a position
are, add-on by add-on, the rows of the exchanges that run (`positionRows_eq`).

## Main definitions

* `Addon.exchangeOrder`: the add-ons with exchanges, in body order.
* `ReservedRowsAssemble`, `IdleExchangesEmpty`: the two facts above.
* `extensionEvents`: the rows of one add-on among a list of add-on slots.

## Main results

* `positionRows_eq`: the rows of a position, add-on by add-on.
* `slotEvents_eq_positionRows`: the premise `slot` of `LedgerLayout.schedule_eq_bodyRows`.
* `reservedRowsAssemble_of_extensions`: the reserved rows from a list of add-on slots.
* `idleExchangesEmpty_of_proved`: idle exchanges have no rows, from the add-ons' proofs.
* `LedgerLayout.schedule_eq_bodyRows_of_proved`: the host's ledger is the body's rows, then the
  closing rows, from proved add-ons in body order.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Schedule
open Spec.Full.Epoch1 (Shape)

namespace Schedule

/-- **The add-ons with exchanges, in the order the body runs them.** At every position, an
Xbigint exchange comes before an Xkeccak one, which comes before the products, GF then CL. The
add-ons M and Zicclsm have no exchange.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def Addon.exchangeOrder : List Addon :=
  [.xbigint, .xkeccak, .xgf128, .zbc]

/-- **No add-on with exchanges hosts an entry in a host stage.** -/
theorem Addon.hostedAt_of_mem_exchangeOrder {a : Addon} (mem : a ∈ Addon.exchangeOrder)
    (p : ExchangePosition) : a.hostedAt p = false := by
  simp only [Addon.exchangeOrder, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> cases p <;> rfl

/-- **An exchange with no stage at a position never runs there.** -/
theorem Addon.runsAt_of_stagesAt_nil {facts : DerivedFacts} {s : Shape} {a : Addon}
    {p : ExchangePosition} (h : a.stagesAt p = []) : a.runsAt facts s p = false := by
  simp [Addon.runsAt, Addon.callStage?, h]

/-- **An exchange with one stage runs at that stage exactly when it runs.** -/
theorem Addon.callsAt_of_stagesAt_single {facts : DerivedFacts} {s : Shape} {a : Addon}
    {p : ExchangePosition} {st : Stage} (h : a.stagesAt p = [st]) :
    a.callsAt facts s p st = a.runsAt facts s p := by
  unfold Addon.callsAt Addon.runsAt Addon.callStage?
  rw [h]
  cases c : (a.partCondition st).holds facts s <;> simp [c]

/-- **The rows of an exchange with two stages.** It runs at one of them at most, so the rows at
the two stages are its rows when it runs, and none otherwise. -/
theorem Addon.rows_of_stagesAt_pair {α : Type*} {facts : DerivedFacts} {s : Shape} {a : Addon}
    {p : ExchangePosition} {st₁ st₂ : Stage} (h : a.stagesAt p = [st₁, st₂]) (ne : st₁ ≠ st₂)
    (rows rest : List α) :
    ((bif a.callsAt facts s p st₁ then rows else []) ++
        ((bif a.callsAt facts s p st₂ then rows else []) ++ rest)) =
      (bif a.runsAt facts s p then rows else []) ++ rest := by
  unfold Addon.callsAt Addon.runsAt Addon.callStage?
  rw [h]
  cases e : a.enabled s.configuration <;>
    cases c₁ : (a.partCondition st₁).holds facts s <;>
    cases c₂ : (a.partCondition st₂).holds facts s <;>
    simp [c₁, c₂, ne, Ne.symm ne]

/-- The stages at each position, in the decomposition's order. -/
private theorem position_stages (p : ExchangePosition) :
    (hostSegments.filter fun e => decide (e.part.position? = some p)).map HostSegment.stage =
      match p with
      | .beforeOuter => [.bigintFront, .bigintRegistration, .keccakNative, .keccakRam]
      | .beforeSlots => [.productRegistration]
      | .afterCycles => [.bigintRecords, .productReads]
      | .beforeBytecode => [.keccakRecords, .productPreparation, .keccakFinish] := by
  cases p <;> decide

/-- **The rows of a position, add-on by add-on.** They are the rows of each add-on's exchange
there when it runs, in `Addon.exchangeOrder`. -/
theorem positionRows_eq (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (facts : DerivedFacts) (s : Shape) (p : ExchangePosition) :
    positionRows events facts s p =
      Addon.exchangeOrder.flatMap fun a => bif a.runsAt facts s p then events a p else [] := by
  rw [positionRows, ← List.flatMap_map (f := HostSegment.stage)
    (g := exchangeRows events facts s), position_stages]
  cases p <;>
    simp only [List.flatMap_cons, List.flatMap_nil, exchangeRows, Stage.exchanges,
      Addon.exchangeOrder, List.append_nil,
      Addon.runsAt_of_stagesAt_nil (a := .xbigint) (p := .beforeSlots) rfl,
      Addon.runsAt_of_stagesAt_nil (a := .xkeccak) (p := .beforeSlots) rfl,
      Addon.runsAt_of_stagesAt_nil (a := .xkeccak) (p := .afterCycles) rfl,
      Addon.runsAt_of_stagesAt_nil (a := .xbigint) (p := .beforeBytecode) rfl,
      Addon.runsAt_of_stagesAt_nil (a := .xgf128) (p := .beforeOuter) rfl,
      Addon.runsAt_of_stagesAt_nil (a := .zbc) (p := .beforeOuter) rfl,
      Addon.callsAt_of_stagesAt_single (a := .xgf128) (p := .beforeSlots) rfl,
      Addon.callsAt_of_stagesAt_single (a := .zbc) (p := .beforeSlots) rfl,
      Addon.callsAt_of_stagesAt_single (a := .xbigint) (p := .afterCycles) rfl,
      Addon.callsAt_of_stagesAt_single (a := .xgf128) (p := .afterCycles) rfl,
      Addon.callsAt_of_stagesAt_single (a := .zbc) (p := .afterCycles) rfl,
      Addon.callsAt_of_stagesAt_single (a := .xkeccak) (p := .beforeBytecode) rfl,
      Addon.callsAt_of_stagesAt_single (a := .xgf128) (p := .beforeBytecode) rfl,
      Addon.callsAt_of_stagesAt_single (a := .zbc) (p := .beforeBytecode) rfl,
      Bool.cond_false, List.nil_append]
  · rw [Addon.rows_of_stagesAt_pair (a := .xbigint) (p := .beforeOuter) rfl (by decide)]
    simpa using Addon.rows_of_stagesAt_pair (facts := facts) (s := s) (a := .xkeccak)
      (p := .beforeOuter) rfl (by decide) (events .xkeccak .beforeOuter) []

end Schedule

/-- **The host reserves exactly the add-ons' rows, in order.** At each position, the rows the
host reserves are the rows of the add-ons of `Addon.exchangeOrder` there, one after another.

The host's law `slotEvents_infix` gives only that the reserved rows lie inside the ledger. This
fact says that the reserved rows are the add-ons' rows, in the body's order.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
def ReservedRowsAssemble (H : Host) (s : Shape)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) : Prop :=
  ∀ p, H.slotEvents s p = Addon.exchangeOrder.flatMap (events · p)

/-- **An exchange that does not run has no rows.** If the configuration disables the add-on, or
no part of the exchange runs at the shape, the exchange draws nothing. Entries that run in a host
stage (`Addon.hostedAt`) are exempt: they have rows there.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def IdleExchangesEmpty (facts : DerivedFacts) (s : Shape)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) : Prop :=
  ∀ a p, a.hostedAt p = false → a.runsAt facts s p = false → events a p = []

/-- **The rows the host reserves at a position are the rows of the exchanges that run there.**
This is the premise `slot` of `LedgerLayout.schedule_eq_bodyRows`.

Premise `assemble`: the reserved rows are the add-ons' rows in body order. Premise `idle`: an
exchange that does not run has no rows. Without it, a reserved row could belong to an exchange
that the body skips. -/
theorem slotEvents_eq_positionRows {H : Host} {s : Shape} {facts : DerivedFacts}
    {events : Addon → ExchangePosition → List Ledger.Full.Event}
    (assemble : ReservedRowsAssemble H s events) (idle : IdleExchangesEmpty facts s events)
    (p : ExchangePosition) : H.slotEvents s p = positionRows events facts s p := by
  rw [assemble p, positionRows_eq]
  refine List.flatMap_congr fun a mem => ?_
  cases r : a.runsAt facts s p
  · exact idle a p (Addon.hostedAt_of_mem_exchangeOrder mem p) r
  · rfl

/-- **The host's ledger is the body's rows, then the closing rows**, from the two facts on the
reserved rows. See `slotEvents_eq_positionRows` for the premises.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
theorem LedgerLayout.schedule_eq_bodyRows_of_assemble {H : Host} {s : Shape}
    (L : LedgerLayout H s) (facts : DerivedFacts)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (assemble : ReservedRowsAssemble H s events) (idle : IdleExchangesEmpty facts s events) :
    H.schedule s = bodyRows L.rows events facts s ++ L.rows .finish :=
  L.schedule_eq_bodyRows facts events (slotEvents_eq_positionRows assemble idle)

/-- **The rows of the add-on `a` at `p` among a list of add-on slots.** These are the rows of
the slots for `a`, in list order. -/
def extensionEvents {H : HostObjects} (exts : List (ExtensionSlots H)) (s : Shape) (a : Addon)
    (p : ExchangePosition) : List Ledger.Full.Event :=
  (exts.filter fun e => e.semantics.addon = a).flatMap fun e => e.contents.events s p

/-- **The reserved rows from a list of add-on slots.** Take one slot per add-on with exchanges,
in body order. If the reserved rows at each position are the slots' rows in list order, then
the host reserves exactly the add-ons' rows.

Premise `order`: the slots are those of `Addon.exchangeOrder`, in that order. Premise
`assemble`: this is `EventsAssemble` of the interface examples, for that list. -/
theorem reservedRowsAssemble_of_extensions {H : Host} {s : Shape}
    (exts : List (ExtensionSlots H.toHostObjects))
    (order : exts.map (·.semantics.addon) = Addon.exchangeOrder)
    (assemble : ∀ p, exts.flatMap (fun e => e.contents.events s p) = H.slotEvents s p) :
    ReservedRowsAssemble H s (extensionEvents exts s) := by
  intro p
  rw [← assemble p]
  rcases exts with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨e₃, _ | ⟨e₄, _ | ⟨e₅, rest⟩⟩⟩⟩⟩ <;>
    simp [Addon.exchangeOrder] at order
  obtain ⟨h₁, h₂, h₃, h₄⟩ := order
  simp [extensionEvents, Addon.exchangeOrder, h₁, h₂, h₃, h₄]

/-- **The anchor rows are the rows of all the slots**, when every slot's add-on has exchanges.
`EventsAssemble` leaves out hosted entries, and these add-ons host none. -/
theorem EventsAssemble.flatMap_eq {H : Host} {s : Shape}
    {exts : List (ExtensionSlots H.toHostObjects)}
    (order : exts.map (·.semantics.addon) = Addon.exchangeOrder) (assemble : EventsAssemble exts s)
    (p : ExchangePosition) : exts.flatMap (fun e => e.contents.events s p) = H.slotEvents s p := by
  rw [← assemble p, List.filter_eq_self.2]
  intro e mem
  have inOrder : e.semantics.addon ∈ Addon.exchangeOrder := by
    rw [← order]
    exact List.mem_map_of_mem mem
  rw [Addon.hostedAt_of_mem_exchangeOrder inOrder p]
  rfl

/-- **Idle exchanges have no rows, for proved add-ons.** Take any list of proved add-ons at a
supported shape. Among their rows, an add-on's exchange that does not run at the shape has none.
Each add-on's `AddonPricesMatch` says this for its own rows. -/
theorem idleExchangesEmpty_of_proved {H : Host} {support : SupportFlags} {s : Shape}
    (hs : SupportedShape support s) (l : List (ProvedExtension H support)) :
    IdleExchangesEmpty s.derivedFacts s (extensionEvents (l.map (·.slots)) s) := by
  intro a p hosted idle
  simp only [extensionEvents, List.flatMap_eq_nil_iff, List.mem_filter, List.mem_map,
    decide_eq_true_eq]
  rintro _ ⟨⟨q, -, rfl⟩, rfl⟩
  exact (q.proof.prices s hs p).2 hosted idle

/-- **The host's ledger is the body's rows, then the closing rows**, for proved add-ons. Take one
proved add-on per add-on with exchanges, in body order: Xbigint, Xkeccak, the GF product, the CL
product. Suppose their rows, one add-on after another, are the rows the host reserves. Then the
ledger is the body's rows at the shape's facts, then the closing rows.

Premise `order`: Rust's phase table places the add-ons' rows in this order at every position.
Premise `assemble`: the add-ons' rows are exactly the reserved rows (`EventsAssemble`).
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
theorem LedgerLayout.schedule_eq_bodyRows_of_proved {H : Host} {support : SupportFlags}
    {s : Shape} (L : LedgerLayout H s) (hs : SupportedShape support s)
    (l : List (ProvedExtension H support))
    (order : l.map (·.slots.semantics.addon) = Addon.exchangeOrder)
    (assemble : EventsAssemble (l.map (·.slots)) s) :
    H.schedule s =
      bodyRows L.rows (extensionEvents (l.map (·.slots)) s) s.derivedFacts s ++ L.rows .finish := by
  have order' : (l.map (·.slots)).map (·.semantics.addon) = Addon.exchangeOrder := by
    rw [List.map_map]
    exact order
  exact L.schedule_eq_bodyRows_of_assemble _ _
    (reservedRowsAssemble_of_extensions _ order' (assemble.flatMap_eq order'))
    (idleExchangesEmpty_of_proved hs l)

end BinaryJoltQed.Piop.Composition.Full
