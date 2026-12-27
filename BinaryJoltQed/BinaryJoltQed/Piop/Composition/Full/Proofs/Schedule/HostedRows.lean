import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PositionRows
import BinaryJoltQed.Piop.Composition.Full.Interface.Proof
import BinaryJoltQed.Piop.Composition.Full.Interface.ScheduledView

/-!
# Hosted entries sit in their own host stage's rows

Four slot entries run in host stages, not at their position's anchor. M's registration runs in
`mRegistration` and its pointer certificate in `pointerCertificate`. Zicclsm's crossing values
run in `crossingValues` and its weights in `crossingWeights` (`Stage.hostedEntry`).

`AddonPricesMatch` does not place such an entry: it only exempts it from the rule that an idle
exchange has no rows. This file places it in the rows of its own host stage. A ledger layout (`LedgerLayout`) gives each stage its rows. The
premise `HostedRowsAssemble` says that a stage with a hosted entry has that entry's rows. Then
the entry's rows sit at the stage's place in the ledger (`hostedRows_split`). They lie apart
from the rows reserved at the position's anchor (`hostedRows_apart`).

## Main definitions

* `Schedule.Addon.hostedIndex?`: the place in the decomposition of the stage that hosts an entry.
* `HostedRowsAssemble`: each host stage with an entry of the add-on has that entry's rows.

## Main results

* `Schedule.Addon.hostedIndex?_stage`: that place holds a host stage naming the entry.
* `LedgerLayout.split_at`: the ledger is the rows before a stage, its rows, then the rest.
* `hostedRows_split`, `hostedRows_apart`: a hosted entry's rows in the ledger.
* `scheduledWithRunView_hostedRows`: both facts for the scheduled host with the run view.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction Schedule
open Spec.Full.Epoch1 (Shape)

namespace Schedule

/-- **The place of the host stage that runs the entry of `a` at `p`.** It is the stage's index in
the decomposition `hostSegments`, or `none` if the entry runs at the anchor.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` (the call of
`Straddles::bind`) -/
def Addon.hostedIndex? : Addon → ExchangePosition → Option ℕ
  | .m, .beforeSlots => some 7
  | .zicclsm, .beforeSlots => some 9
  | .zicclsm, .afterCycles => some 12
  | .m, .afterCycles => some 16
  | _, _ => none

/-- **An entry has a host place exactly when it is hosted.** -/
theorem Addon.hostedIndex?_isSome (a : Addon) (p : ExchangePosition) :
    (a.hostedIndex? p).isSome = a.hostedAt p := by
  cases a <;> cases p <;> rfl

/-- **The host place holds a host stage that names the entry.** The segment there is a host
segment, and its stage runs the entry of `a` at `p`. -/
theorem Addon.hostedIndex?_stage {a : Addon} {p : ExchangePosition} {i : ℕ}
    (h : a.hostedIndex? p = some i) :
    ∃ small : i < hostSegments.length, hostSegments[i].stage.hostedEntry = some (a, p) ∧
      hostSegments[i].part = .host := by
  cases a <;> cases p <;> simp [Addon.hostedIndex?] at h <;> subst h <;> decide

/-- **The host place is not the anchor.** A hosted entry runs at another place than the
position's exchanges. -/
theorem Addon.hostedIndex?_ne {a : Addon} {p : ExchangePosition} {i : ℕ}
    (h : a.hostedIndex? p = some i) : i ≠ p.segmentIndex := by
  cases a <;> cases p <;> simp [Addon.hostedIndex?] at h <;> subst h <;> decide

end Schedule

namespace LedgerLayout

variable {H : Host} {s : Shape} (L : LedgerLayout H s)

/-- **The ledger is the rows before a stage, the stage's rows, then the rest.** -/
theorem split_at {i : ℕ} (small : i < hostSegments.length) :
    H.schedule s = L.before i ++ L.rows hostSegments[i].stage ++
      (hostSegments.drop (i + 1)).flatMap fun e => L.rows e.stage := by
  rw [L.schedule_eq, before]
  exact flatMap_eq_take_getElem_drop _ _ small

/-- The rows up to and including a stage are the rows before it, then its rows. -/
theorem before_succ {i : ℕ} (small : i < hostSegments.length) :
    L.before (i + 1) = L.before i ++ L.rows hostSegments[i].stage := by
  rw [before, before, List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem small]
  simp

/-- **A stage's rows end before a later stage's rows start.** -/
theorem rows_end_le {i j : ℕ} (small : i < hostSegments.length) (lt : i < j) :
    (ledgerNodes (L.before i)).length + (ledgerNodes (L.rows hostSegments[i].stage)).length ≤
      (ledgerNodes (L.before j)).length := by
  have mono := L.before_length_mono (Nat.succ_le_of_lt lt)
  rw [L.before_succ small, ledgerNodes, List.flatMap_append, List.length_append] at mono
  exact mono

end LedgerLayout

/-- **Each host stage with an entry of `a` has that entry's rows.** Here `events p` are the rows
of the add-on's entry at the position `p`. The stages `mRegistration`, `pointerCertificate`,
`crossingValues` and `crossingWeights` run only their entry, so in Rust their ledger rows are the
entry's rows.

This is the hosted counterpart of `ReservedRowsAssemble`. Nothing in the layout proves it: the
layout fixes no rows of a host stage.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
def HostedRowsAssemble {H : Host} {s : Shape} (L : LedgerLayout H s) (a : Addon)
    (events : ExchangePosition → List Ledger.Full.Event) : Prop :=
  ∀ st p, st.hostedEntry = some (a, p) → L.rows st = events p

section Layout

variable {H : Host} {s : Shape} (L : LedgerLayout H s) {a : Addon}
  {events : ExchangePosition → List Ledger.Full.Event}

/-- **A hosted entry's rows sit at its host stage's place in the ledger.** Take the entry of `a`
at `p`, hosted by the stage at place `i`. The ledger is the rows of the stages before `i`, the
entry's rows, then the rows of the later stages.

Premise `hosted`: the host stage's rows are the entry's rows. -/
theorem hostedRows_split (hosted : HostedRowsAssemble L a events) {p : ExchangePosition} {i : ℕ}
    (h : a.hostedIndex? p = some i) :
    H.schedule s = L.before i ++ events p ++
      (hostSegments.drop (i + 1)).flatMap fun e => L.rows e.stage := by
  obtain ⟨small, entry, -⟩ := Addon.hostedIndex?_stage h
  rw [L.split_at small, hosted _ _ entry]

/-- **A hosted entry's rows lie apart from the anchor's rows.** The entry of `a` at `p` is hosted
by the stage at place `i`. Its ledger nodes start at the nodes before `i`. They end before the
rows reserved at `p` start, or start after those end.

Premise `hosted`: the host stage's rows are the entry's rows. -/
theorem hostedRows_apart (hosted : HostedRowsAssemble L a events) {p : ExchangePosition} {i : ℕ}
    (h : a.hostedIndex? p = some i) :
    (ledgerNodes (L.before i)).length + (ledgerNodes (events p)).length ≤ L.slotOffset p ∨
      L.slotOffset p + (ledgerNodes (H.slotEvents s p)).length ≤
        (ledgerNodes (L.before i)).length := by
  obtain ⟨small, entry, -⟩ := Addon.hostedIndex?_stage h
  have anchorSmall : p.segmentIndex < hostSegments.length := by cases p <;> decide
  have anchorStage : hostSegments[p.segmentIndex].stage = p.segmentStage := by
    simp [ExchangePosition.segmentStage, List.getElem?_eq_getElem anchorSmall]
  rcases Nat.lt_or_gt_of_ne (Addon.hostedIndex?_ne h) with lt | gt
  · left
    have := L.rows_end_le small lt
    rwa [hosted _ _ entry] at this
  · right
    have := L.rows_end_le anchorSmall gt
    rwa [anchorStage, ← L.slotEvents_eq] at this

end Layout

/-- **Hosted entries in the scheduled host with the run view.** Take a ledger layout of
`Host.scheduledWithRunView` at `s`, and an add-on's slot contents `c`. Suppose each host stage
of the add-on's hosted entries has that entry's rows. Then each hosted entry's rows sit at its
host stage's place in that host's ledger, apart from the rows reserved at the anchor.

The host's interface has no rows per stage, so the layout `L` supplies them.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
theorem scheduledWithRunView_hostedRows (H : Host) (σ : Shape → Type)
    (facts : Shape → DerivedFacts)
    (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (ext : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (hostFree : ∀ s, (batches s).RouteFree) (extFree : ∀ s st, (ext s st).RouteFree)
    (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
    (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p) {s : Shape}
    (L : LedgerLayout (H.scheduledWithRunView σ facts batches ext hostFree extFree decode
      expose) s)
    {a : Addon} (c : SlotContents H.toHostObjects) (hosted : HostedRowsAssemble L a (c.events s))
    {p : ExchangePosition} {i : ℕ} (h : a.hostedIndex? p = some i) :
    (H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose).schedule s =
        L.before i ++ c.events s p ++
          (hostSegments.drop (i + 1)).flatMap (fun e => L.rows e.stage) ∧
      ((ledgerNodes (L.before i)).length + (ledgerNodes (c.events s p)).length ≤
          L.slotOffset p ∨
        L.slotOffset p + (ledgerNodes ((H.scheduledWithRunView σ facts batches ext hostFree extFree
          decode expose).slotEvents s p)).length ≤ (ledgerNodes (L.before i)).length) :=
  ⟨hostedRows_split L hosted h, hostedRows_apart L hosted h⟩

end BinaryJoltQed.Piop.Composition.Full
