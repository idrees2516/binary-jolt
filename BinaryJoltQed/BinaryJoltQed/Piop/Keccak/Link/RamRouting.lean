import BinaryJoltQed.Piop.Keccak.Link.Endpoints

/-!
# The routing pass that computes the Keccak RAM openings and endpoints

After the GKR and the split values, `Routing::finish` computes the RAM equations of the Keccak
chain (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:370-496`). It fails without a middle
opening. For the middle and the input opening in turn it starts a pre-state endpoint at the
virtual input target and walks the partitions: each corner adds its padding constants and then
its input port weights (`RamGatherPoint::add_input`,
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:74-113`). It then adds one post-state
endpoint per partition (`RamGatherPoint::output`,
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:117-147`).

This module writes that pass as Rust runs it, corner by corner, and proves that its endpoints are
`ramEndpoints` at the openings it reads.

## Main definitions

* `routingOpenings`: the RAM openings from the GKR claims and the split values.
* `addInput`, `inputPass`: one corner's step on a pre-state endpoint, and the walk over corners.
* `routingEndpoints`: the endpoints of the pass, in Rust's order.

## Main statements

* `inputPass_eq`: the walk gives `inputEndpoint`.
* `routingEndpoints_eq`: the pass gives `ramEndpoints` at `routingOpenings`.
* `routingEndpoints_length`: two endpoints plus one per partition.
* `routingOpenings_checked`: at a checked split the openings are `checkedOpenings`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)
open Router.Slots.Virtual (OffsetWeight)

variable (keccak : KeccakShape)

/-- **The RAM openings that the pass reads.** Without a middle opening Rust fails
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:377-380`). Otherwise the middle and input
points are the boundary openings' points
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:410-424`), the targets and the short flags
are the split values (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:406-409`,
`:452-453`), and the output points come from the output opening
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:478-485`). -/
def routingOpenings (claims : Piop.Keccak.Claims (gkrShape keccak) F128)
    (targets : SplitTargets keccak) : Option (RamOpenings keccak) :=
  claims.middle.map fun middle =>
    { middle := openingPointOf keccak (boundaryPoint middle)
      middleTarget := targets.middle.input
      inputs := openingPointOf keccak (boundaryPoint claims.inputs)
      inputTarget := targets.inputs.input
      shortFlags := targets.shortFlags
      output := outputPointOf keccak fun i => claims.output.point (Fin.cast rfl i) }

/-- **One corner's step on a pre-state endpoint.** The value gains the corner's padding
constants (`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:84-96`), then the weights
gain the corner's input port weights
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:97-110`). -/
def addInput (tables : Fin keccak.partitions.length → RecordTable) (o : OpeningPoint keccak)
    (flags : Fin keccak.partitions.length → Fin 2 → F128) (e : Endpoint)
    (c : Fin keccak.partitions.length) : Endpoint :=
  { e with
    value := e.value + inputConstants keccak o flags c
    weights := e.weights ++ inputWeights keccak tables o c }

/-- **The pre-state endpoint of one boundary opening**, as Rust builds it: it starts at the
virtual input target with no weight
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:433-437`) and takes one `addInput` step
per corner in corner order (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:438-459`). -/
def inputPass (tables : Fin keccak.partitions.length → RecordTable) (o : OpeningPoint keccak)
    (target : F128) (flags : Fin keccak.partitions.length → Fin 2 → F128) : Endpoint :=
  (List.finRange keccak.partitions.length).foldl (addInput keccak tables o flags)
    ⟨.pre, target, []⟩

/-- **The endpoints of the pass**, in Rust's order: the middle opening's pre-state endpoint,
whose input flags are the output flags, then the input opening's, whose flags are the short
flags on a short corner and zero elsewhere
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:450-458`, pushed at `:473`), then one
post-state endpoint per corner (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:475-491`).
It is `none` exactly when Rust fails for want of a middle opening. -/
def routingEndpoints (tables : Fin keccak.partitions.length → RecordTable)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak)
    (claims : Piop.Keccak.Claims (gkrShape keccak) F128) (targets : SplitTargets keccak) :
    Option (List Endpoint) :=
  (routingOpenings keccak claims targets).map fun r =>
    [inputPass keccak tables r.middle r.middleTarget outputs.flags,
      inputPass keccak tables r.inputs r.inputTarget fun c =>
        if cornerPartition keccak c = .short then r.shortFlags else 0] ++
      (List.finRange keccak.partitions.length).map
        (outputEndpoint keccak tables low outputs r.output)

omit keccak in
/-- A walk that adds to the value and appends to the weights adds the sum and appends the
concatenation. -/
theorem foldl_addInput {ι : Type} (f : ι → F128) (g : ι → List OffsetWeight) :
    ∀ (l : List ι) (e : Endpoint),
      l.foldl (fun e c => { e with value := e.value + f c, weights := e.weights ++ g c }) e =
        { e with value := e.value + (l.map f).sum, weights := e.weights ++ l.flatMap g }
  | [], e => by simp
  | c :: l, e => by
    rw [List.foldl_cons, foldl_addInput f g l]
    simp only [List.map_cons, List.sum_cons, add_assoc]
    exact congrArg _ (List.append_assoc _ _ _)

/-- **The walk over the corners is `inputEndpoint`.** -/
theorem inputPass_eq (tables : Fin keccak.partitions.length → RecordTable)
    (o : OpeningPoint keccak) (target : F128)
    (flags : Fin keccak.partitions.length → Fin 2 → F128) :
    inputPass keccak tables o target flags = inputEndpoint keccak tables o target flags := by
  unfold inputPass addInput
  rw [foldl_addInput, inputEndpoint, Fin.sum_univ_def]
  rfl

/-- **The pass gives `ramEndpoints`** at the openings it reads. -/
theorem routingEndpoints_eq (tables : Fin keccak.partitions.length → RecordTable)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak)
    (claims : Piop.Keccak.Claims (gkrShape keccak) F128) (targets : SplitTargets keccak) :
    routingEndpoints keccak tables low outputs claims targets =
      (routingOpenings keccak claims targets).map (ramEndpoints keccak tables low outputs) := by
  simp only [routingEndpoints, inputPass_eq]
  rfl

/-- **The pass gives two endpoints plus one per partition.** -/
theorem routingEndpoints_length (tables : Fin keccak.partitions.length → RecordTable)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak)
    (claims : Piop.Keccak.Claims (gkrShape keccak) F128) (targets : SplitTargets keccak)
    {endpoints : List Endpoint}
    (h : routingEndpoints keccak tables low outputs claims targets = some endpoints) :
    endpoints.length = 2 + keccak.partitions.length := by
  rw [routingEndpoints_eq, Option.map_eq_some_iff] at h
  obtain ⟨r, -, rfl⟩ := h
  exact ramEndpoints_length keccak tables low outputs r

/-- **At a checked split, the pass reads `checkedOpenings`.** A checked split carries the middle
opening, so the pass does not fail. -/
theorem routingOpenings_checked {claims : Piop.Keccak.Claims (gkrShape keccak) F128}
    (split : CheckedSplit keccak claims) :
    routingOpenings keccak claims split.targets = some (checkedOpenings keccak claims split) := by
  rw [routingOpenings, split.middle_eq]
  rfl

end BinaryJoltQed.Piop.Keccak.Link
