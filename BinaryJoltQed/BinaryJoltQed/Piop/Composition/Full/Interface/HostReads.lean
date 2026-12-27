import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Addons
import BinaryJoltQed.Piop.Composition.Full.Interface.Decomposition

/-!
# Where the add-ons read the host's draws, on the decomposition

The host exposes challenges and prover values to the add-ons at six places (`HostPosition`).
The exchange at each position reads one of them, through the value passed between stages
(`SlotContents.callAt`). This file places each place on the decomposition `hostSegments`, at the
first stage that reads it.

* The exchanges at a position read the host's draws at `ExchangePosition.hostPosition`. The
  exchange before `memory.bytecode` reads the place `bytecode`. The other three read the place
  of the same name (`SlotContents.callAt_exchange_congr`).
* Each of those places sits at its exchange's anchor stage
  (`ExchangePosition.hostPosition_segmentIndex`).
* An exchange runs at a stage of its position's run of add-on stages, after the anchor. Only
  add-on stages lie between the anchor and that stage, so no host stage runs in between
  (`Schedule.Addon.stagesAt_after_anchor`). The draws it reads are those the host exposed at the anchor.
* The members of `spartan.outer` read the place `outer`, and the tensor claims of
  `reduce.cycles` read `reduce`. Those places sit at the host's own stages.

## Main definitions

* `ExchangePosition.hostPosition`: the place whose draws an exchange position reads.
* `HostPosition.segmentIndex`, `HostPosition.segmentStage`: where a place sits.

## Main results

* `SlotContents.callAt_exchange_congr`: an exchange reads the host only at its place.
* `ExchangePosition.hostPosition_segmentIndex`: that place sits at the exchange's anchor.
* `Schedule.Addon.stagesAt_after_anchor`: no host stage runs between the anchor and an exchange.
* `HostPosition.segmentIndex_strictMono`: the places sit in the order of their stages.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Schedule (Stage Addon SlotAccess)
open Spec.Full.Epoch1 (Shape)

/-- **The place whose host draws the exchanges at a position read.** The exchange before
`memory.bytecode` reads the place `bytecode`, the start of that stage.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def ExchangePosition.hostPosition : ExchangePosition → HostPosition
  | .beforeOuter => .beforeOuter
  | .beforeSlots => .beforeSlots
  | .afterCycles => .afterCycles
  | .beforeBytecode => .bytecode

/-- **The segment where a place sits**: the first stage of the decomposition that reads it.

The four places of the exchanges sit at their anchors. `outer` sits at `spartan.outer`, and
`reduce` at `reduce.cycles`. -/
def HostPosition.segmentIndex : HostPosition → ℕ
  | .beforeOuter => 2
  | .outer => 6
  | .beforeSlots => 8
  | .afterCycles => 13
  | .bytecode => 22
  | .reduce => 27

/-- **The stage where a place sits**, read off the decomposition. -/
def HostPosition.segmentStage (p : HostPosition) : Stage :=
  ((hostSegments[p.segmentIndex]?).map HostSegment.stage).getD .commit

/-- **The stages where the places sit.** -/
theorem HostPosition.segmentStage_eq :
    [HostPosition.beforeOuter, .outer, .beforeSlots, .afterCycles, .bytecode, .reduce].map
        HostPosition.segmentStage =
      [.bigintFront, .spartanOuter, .productRegistration, .bigintRecords, .keccakRecords,
        .reduceCycles] := by
  decide

/-- **The places sit in the order of their stages.** `outer` lies between the first two
exchange positions, and `reduce` after the last. -/
theorem HostPosition.segmentIndex_strictMono :
    List.Pairwise (· < ·)
      ([HostPosition.beforeOuter, .outer, .beforeSlots, .afterCycles, .bytecode, .reduce].map
        HostPosition.segmentIndex) := by
  decide

/-- **`outer` and `reduce` sit at host stages.** -/
theorem HostPosition.segment_part_host :
    (hostSegments[HostPosition.outer.segmentIndex]?).map HostSegment.part = some .host ∧
      (hostSegments[HostPosition.reduce.segmentIndex]?).map HostSegment.part = some .host := by
  decide

/-- **The place an exchange position reads sits at its anchor.** -/
theorem ExchangePosition.hostPosition_segmentIndex (p : ExchangePosition) :
    p.hostPosition.segmentIndex = p.segmentIndex := by
  cases p <;> rfl

/-- **No host stage runs between the anchor and an exchange.** Each stage `st` where the
exchange of `a` at `p` may run sits at an index `i` of the decomposition, at or after the
anchor. Every stage from the anchor to `i` belongs to the add-ons.

So the host exposes the draws that the exchange reads before the anchor. The add-on stages in
between draw on the add-ons' own rows.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Schedule.Addon.stagesAt_after_anchor (a : Addon) (p : ExchangePosition) :
    ∀ st ∈ a.stagesAt p, ∃ i : Fin hostSegments.length,
      hostSegments[i].stage = st ∧ p.segmentIndex ≤ i.1 ∧
        ∀ j : Fin hostSegments.length, p.segmentIndex ≤ j.1 → j.1 ≤ i.1 →
          hostSegments[j].part.isAddon = true := by
  cases a <;> cases p <;> decide

namespace SlotContents

variable {H : HostObjects} {σ : Type}

/-- **An exchange reads the host only at its place.** Two accesses that read the same add-on
record, and the same host draws at `p.hostPosition`, give the same exchange at `p`.

The statement is an `HEq` because the type of the exchange's result depends on `p`. -/
theorem callAt_exchange_congr (c : SlotContents H) (s : Shape) (a a' : SlotAccess H c s σ)
    (p : ExchangePosition) (get : a.get = a'.get)
    (draws : a.draws p.hostPosition = a'.draws p.hostPosition) :
    HEq (c.callAt s a p).exchange (c.callAt s a' p).exchange := by
  cases p <;>
  · apply heq_of_eq
    funext i x
    simp only [callAt, SlotAccess.transcript]
    dsimp only [ExchangePosition.hostPosition] at draws
    rw [get, draws]

end SlotContents

end BinaryJoltQed.Piop.Composition.Full
