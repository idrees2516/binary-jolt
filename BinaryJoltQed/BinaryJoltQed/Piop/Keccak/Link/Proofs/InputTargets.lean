import BinaryJoltQed.Piop.Keccak.Link.Proofs.InputStates
import BinaryJoltQed.Piop.Keccak.Link.Routed

/-!
# Closed pre-state endpoints give the input targets

The GKR's segment starts take segment 1 from the committed checkpoints and segment 0 from a
table `base` (`CornerRecords.checkpointStates`). Rust never opens segment 0 from a Keccak column:
each boundary opening's input target goes to the RAM gather on the pre-state source, with the
partitions' input flags times the flavours' initialization constants
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:74-113`, `RamGatherPoint::add_input`).

This module states, as `InputLayout`, what `base` must be for that gather to name segment 0: at
the opening's point, segment 0's value is the records' input port words in the RAM minus those
constants. Under that layout a closed pre-state endpoint makes the input target segment 0's
value, and with true routed checkpoint claims both boundary openings hold.

## Main definitions

* `InputLayout`: segment 0 of `base` at a point is the records' RAM input words minus the
  constants at the endpoint's flags.

## Main statements

* `inputTarget_eq_of_closed`: under the layout, a closed input endpoint's target is segment 0's
  value.
* `CheckedSplit.boundaryHolds_of_closed`: closed pre-state endpoints, the layout at both
  openings and true routed checkpoint claims make the boundary openings hold.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Router.Slots.Virtual (RamSources)
open Piop.Keccak (States)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

variable {entries : RecordEntries} {bundle : Interactive.OracleBundle} {keccak : KeccakShape}

/-- **Segment 0 of `base` is the records' RAM input words at a point (unproved for any concrete
`base`).** At the boundary point `p`, segment 0's value is the input port words of the records
`g`, each read in the RAM before its cycle, minus every corner's input flags `flags` times the
flavours' initialization constants.

How to read it: it is the layout of segment 0 that Rust's pre-state gather assumes. It holds
for the starts that read each instance's input from the RAM, when `flags` are the committed
flags at the point's record coordinates. No module defines that `base` or proves the
multilinear identity.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:74-113`, `RamGatherPoint::add_input` -/
def InputLayout (g : CornerRecords keccak entries) (ramAt : ℕ → Ports.Ram) (base : States)
    (flags : Fin keccak.partitions.length → Fin 2 → F128)
    (p : Fin (keccak.instanceLog + 12) → F128) : Prop :=
  segmentValue keccak base p 0 =
    inputValue keccak g.tables g.records ramAt (openingPointOf keccak p) -
      ∑ c, inputConstants keccak (openingPointOf keccak p) flags c

/-- **A closed input endpoint's target is segment 0's value.** If the RAM sources name the
records' port words and segment 0 of `base` follows `InputLayout` at the point, a closed
pre-state endpoint at that point has target segment 0's value of `base`.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:433-437`, `Routing::finish` -/
theorem inputTarget_eq_of_closed (g : CornerRecords keccak entries) (ramAt : ℕ → Ports.Ram)
    (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak g.tables g.records ramAt sources data) (base : States)
    (p : Fin (keccak.instanceLog + 12) → F128) (target : F128)
    (flags : Fin keccak.partitions.length → Fin 2 → F128)
    (layout : InputLayout g ramAt base flags p)
    (closed : (inputEndpoint keccak g.tables (openingPointOf keccak p) target flags).residual
      sources data = 0) :
    target = segmentValue keccak base p 0 := by
  rw [layout, inputValue_eq_of_closed keccak g ramAt sources data named _ _ flags closed,
    add_sub_cancel_right]

/-- **Closed pre-state endpoints certify the boundary openings** on the starts built from the
committed records. The premises: the RAM sources name the records' port words, segment 0 of
`base` follows `InputLayout` at the middle opening with the output flags and at the input
opening with the short flags, the routed checkpoint claims hold, and the first two RAM endpoints
of the pass close.

Why each premise: `named` is the RAM sources' content. The layouts are what `base` must be, as
`InputLayout` says. `holds` is what the opening stage certifies. Rust passes the output flags as
the middle opening's input flags (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:457`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:438-472`, `Routing::finish` -/
theorem CheckedSplit.boundaryHolds_of_closed {claims : Piop.Keccak.Claims (gkrShape keccak) F128}
    (split : CheckedSplit keccak claims) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (g : CornerRecords keccak entries) (base : States)
    (nonempty : keccak.partitions ≠ [])
    (holds : RoutedCheckpointsHold g
      (routedOf split.targets outputs (checkedOpenings keccak claims split)))
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak g.tables g.records ramAt sources data)
    (middleLayout : InputLayout g ramAt base outputs.flags (boundaryPoint split.middle))
    (inputsLayout : InputLayout g ramAt base
      (fun c => if cornerPartition keccak c = .short then split.targets.shortFlags else 0)
      (boundaryPoint claims.inputs))
    (closes : ∀ e ∈ ramEndpoints keccak g.tables low outputs
      (checkedOpenings keccak claims split), e.residual sources data = 0) :
    claims.BoundaryHolds (g.checkpointStates base) :=
  split.boundaryHolds_of_routed outputs g base nonempty holds
    (inputTarget_eq_of_closed g ramAt sources data named base _ _ _ middleLayout
      (closes _ (List.mem_append_left _ (List.mem_cons.2 (Or.inl rfl)))))
    (inputTarget_eq_of_closed g ramAt sources data named base _ _ _ inputsLayout
      (closes _ (List.mem_append_left _
        (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))))))

end BinaryJoltQed.Piop.Keccak.Link
