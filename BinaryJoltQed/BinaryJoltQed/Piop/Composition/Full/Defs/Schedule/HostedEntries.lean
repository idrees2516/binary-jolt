import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Addons

/-!
# The slot entries of M and Zicclsm that host stages run

M and Zicclsm have no exchange among the add-on stages (`ExchangePosition.addons`). Four host
stages do their work instead:

* `mRegistration` runs M's entry before `router.slots`: the membership point and the gather
  coefficients.
* `crossingValues` runs Zicclsm's entry before `router.slots`: the value point, the values, the
  identity and the gather of each occupied crossing family.
* `crossingWeights` runs Zicclsm's entry after `router.cycles`: the crossing weights.
* `pointerCertificate` runs M's entry after `router.cycles`: the pointer certificate and its
  column reads.

This file states that table (`Stage.hostedEntry`) and its facts. Each such stage is a host
stage, so its step comes from the host batches (`hostedEntry_stageStep`). It runs exactly under
its own condition, which names the add-on's records or switch (`hostedEntry_runs`). And no
add-on stage ever calls an M or Zicclsm exchange (`exchanges_not_hosted`).

The table names no stage for M's and Zicclsm's entries before `spartan.outer` or before
`memory.bytecode`.

## Main definitions

* `Stage.hostedEntry`: the add-on and position whose slot entry a host stage runs.

## Main results

* `Stage.hostedEntry_eq_some_iff`: the four stages and their entries.
* `Stage.hostedEntry_stageStep`: such a stage takes its step from the host batches.
* `Stage.hostedEntry_runs`: when each such stage runs.
* `Stage.exchanges_not_hosted`: the add-on stages call no M or Zicclsm exchange.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)

namespace Stage

/-- **The slot entry that a host stage runs**, as the add-on and its position. M's registration
and pointer certificate, and Zicclsm's crossing values and weights, run in host stages. Every
other stage runs no M or Zicclsm entry.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer`,
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::draw`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` (the calls of
`Straddles::bind` and `prepare`) -/
def hostedEntry : Stage → Option (Addon × ExchangePosition)
  | mRegistration => some (.m, .beforeSlots)
  | crossingValues => some (.zicclsm, .beforeSlots)
  | crossingWeights => some (.zicclsm, .afterCycles)
  | pointerCertificate => some (.m, .afterCycles)
  | _ => none

/-- **The four host stages and their entries.** A stage runs the entry of `a` at `p` exactly in
these four cases. -/
theorem hostedEntry_eq_some_iff (st : Stage) (a : Addon) (p : ExchangePosition) :
    st.hostedEntry = some (a, p) ↔
      (st = mRegistration ∧ a = .m ∧ p = .beforeSlots) ∨
      (st = crossingValues ∧ a = .zicclsm ∧ p = .beforeSlots) ∨
      (st = crossingWeights ∧ a = .zicclsm ∧ p = .afterCycles) ∨
      (st = pointerCertificate ∧ a = .m ∧ p = .afterCycles) := by
  cases st <;> cases a <;> cases p <;> decide

/-- **Only M and Zicclsm have entries in host stages**, and only before `router.slots` and after
`router.cycles`. -/
theorem hostedEntry_addon {st : Stage} {a : Addon} {p : ExchangePosition}
    (h : st.hostedEntry = some (a, p)) :
    (a = .m ∨ a = .zicclsm) ∧ (p = .beforeSlots ∨ p = .afterCycles) := by
  rcases (hostedEntry_eq_some_iff st a p).1 h with
    ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp

/-- **A stage with a hosted entry is a host stage.** It is neither an extension stage nor an
add-on stage. -/
theorem hostedEntry_host {st : Stage} {e : Addon × ExchangePosition}
    (h : st.hostedEntry = some e) : st.isExtension = false ∧ st.addonOwned = false := by
  cases st <;> simp_all [hostedEntry, isExtension, addonOwned]

/-- **A stage with a hosted entry takes its step from the host batches.** So the host's
certificate of that stage covers the add-on's entry there. -/
theorem hostedEntry_stageStep {I : Type} {B : OracleBundle} {σ : Type}
    (host : HostBatches I B σ) (ext : Extensions I B σ) {st : Stage}
    {e : Addon × ExchangePosition} (h : st.hostedEntry = some e) :
    stageStep host ext st = host.step st := by
  obtain ⟨a, p⟩ := e
  rw [stageStep, (hostedEntry_host h).1]
  rcases (hostedEntry_eq_some_iff st a p).1 h with
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- **When the stages with hosted entries run.** M's registration runs when M is on. M's pointer
certificate runs when the M placement reserves records. The crossing stages run when a crossing
family has records. These are the stage conditions of the table (`Stage.condition`). -/
theorem hostedEntry_runs (facts : DerivedFacts) (s : Shape) :
    mRegistration.runs facts s = Addon.m.enabled s.configuration ∧
      pointerCertificate.runs facts s = s.core.placement.integer.isSome ∧
      crossingValues.runs facts s =
        (familyOccupied s .straddleLoad || familyOccupied s .straddleStore) ∧
      crossingWeights.runs facts s =
        (familyOccupied s .straddleLoad || familyOccupied s .straddleStore) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The add-on stages call no M or Zicclsm exchange.** Every exchange of every stage belongs
to Xbigint, Xkeccak, Xgf128 or Zbc. So an M or Zicclsm entry runs only in a host stage. -/
theorem exchanges_not_hosted (st : Stage) {a : Addon} {p : ExchangePosition}
    (h : (a, p) ∈ st.exchanges) : a ≠ .m ∧ a ≠ .zicclsm := by
  revert h
  cases st <;> cases a <;> cases p <;> decide

end Stage

end BinaryJoltQed.Piop.Composition.Full.Schedule
