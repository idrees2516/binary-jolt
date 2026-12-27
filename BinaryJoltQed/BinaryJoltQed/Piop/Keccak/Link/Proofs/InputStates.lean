import BinaryJoltQed.Piop.Keccak.Link.Proofs.CommittedStarts
import BinaryJoltQed.Piop.Keccak.Link.Proofs.Endpoints

/-!
# The Keccak input states are read from the RAM

The GKR's segment starts take segment 1 from the committed checkpoints. They take segment 0
from a table `base` (`CornerRecords.checkpointStates`). Rust never opens segment 0 from a Keccak
column. It sends the input opening's input target to the RAM gather on the pre-state source.
This module ties `base` to the claim of that gather endpoint.

## Main statements

* `segmentValue_checkpointStates_zero`: segment 0 of the built starts is segment 0 of `base`.
* `inputValue_eq_of_closed`: a closed input endpoint equates the records' input port words with
  the target plus the constants.
* `baseInputs_eq_ramInputs`: at the input opening, segment 0 of `base` equals the records' input
  port words in the RAM, minus the constants. `baseInputs_checked` drops the premise `closed`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Router.Slots.Virtual (RamSources)
open Piop.Keccak (States boundaryTable)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

variable {entries : RecordEntries} {bundle : Interactive.OracleBundle}

/-- **Segment 0 of the built starts is segment 0 of `base`.** The checkpoints fill only
segment 1, so the value of segment 0 at any point is read from `base`. -/
theorem segmentValue_checkpointStates_zero {keccak : KeccakShape}
    (g : CornerRecords keccak entries) (base : States)
    (point : Fin (keccak.instanceLog + 12) → F128) :
    segmentValue keccak (g.checkpointStates base) point 0 = segmentValue keccak base point 0 := by
  have h : ∀ inst, g.checkpointStates base inst 0 = base inst 0 :=
    fun inst => CornerRecords.checkpointStates_of_ne_one g base inst zero_ne_one
  simp only [segmentValue, segmentValueAt, h]

/-- **A closed input endpoint gives the input port words.** When the endpoint's residual is
zero, the records' input port words at the opening equal the target plus the constants.

How to read it: `closed` says the RAM gather on the pre-state source closes this endpoint.
`baseInputs_checked` (`Proofs/RamDraw.lean`) removes this premise: the coefficient draw closes
a false endpoint with probability at most `1/q`. `named` says the RAM
sources hold the records' port words, as `honestSources_name` shows for the honest sources.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:433-437`, `Routing::finish` -/
theorem inputValue_eq_of_closed (keccak : KeccakShape) (corners : CornerRecords keccak entries)
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak corners.tables corners.records ramAt sources data)
    (o : OpeningPoint keccak) (target : F128)
    (flags : Fin keccak.partitions.length → Fin 2 → F128)
    (closed : (inputEndpoint keccak corners.tables o target flags).residual sources data = 0) :
    inputValue keccak corners.tables corners.records ramAt o =
      target + ∑ c, inputConstants keccak o flags c := by
  rw [checkedInput_residual keccak corners ramAt sources data named] at closed
  exact sub_eq_zero.1 closed

/-- **Segment 0 of `base` is the RAM's input words.** At the input opening, segment 0 of `base`
equals the records' input port words in the RAM, minus the endpoint's constants.

How to read it: the GKR runs on the starts `g.checkpointStates base`. Rust sends the input
opening's input target to the RAM gather on the pre-state source. The split check makes that
target segment 0's value. The closed endpoint makes it the port words minus the constants.

Why each premise: `nonempty`, `middle` and `inputs` certify the checkpoint sides, as in
`checkedCheckpoints_of_committed`. `holds` is the GKR's claim on the input opening.
`selector` excludes selector 1, which a GKR challenge misses except with probability $1/q$.
`named` and `closed` are as in `inputValue_eq_of_closed`. `flags` are the endpoint's input
flags, which only the constants read.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:433-437`, `Routing::finish` -/
theorem baseInputs_eq_ramInputs {keccak : KeccakShape}
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (g : CornerRecords keccak entries) (base : States) (nonempty : keccak.partitions ≠ [])
    (middle : CheckpointClaimsHold g (boundaryPoint split.middle) split.targets.middle)
    (inputs : CheckpointClaimsHold g (boundaryPoint claims.inputs) split.targets.inputs)
    (holds : claims.inputs.Holds (boundaryTable (gkrShape keccak) (g.checkpointStates base)))
    (selector : openingSelector keccak (boundaryPoint claims.inputs) ≠ 1)
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak g.tables g.records ramAt sources data)
    (flags : Fin keccak.partitions.length → Fin 2 → F128)
    (closed : (inputEndpoint keccak g.tables (openingPointOf keccak (boundaryPoint claims.inputs))
      split.targets.inputs.input flags).residual sources data = 0) :
    segmentValue keccak base (boundaryPoint claims.inputs) 0 =
      inputValue keccak g.tables g.records ramAt
          (openingPointOf keccak (boundaryPoint claims.inputs)) -
        ∑ c, inputConstants keccak (openingPointOf keccak (boundaryPoint claims.inputs))
          flags c := by
  rw [← segmentValue_checkpointStates_zero g base,
    ← split.inputs_input_eq_opened _ holds
      (checkedCheckpoints_of_committed split g base nonempty middle inputs) selector,
    inputValue_eq_of_closed keccak g ramAt sources data named _ _ flags closed,
    add_sub_cancel_right]

end BinaryJoltQed.Piop.Keccak.Link
