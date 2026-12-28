import BinaryJoltQed.Piop.Composition.Full.Spine.Gated
import BinaryJoltQed.Piop.Integer.Exponent.Defs.Layer
import BinaryJoltQed.Piop.Integer.Records.Defs.Bridge
import BinaryJoltQed.Piop.Keccak.Defs.Claim

/-!
# What the shared exponent and Keccak ticks leave for later stages

Before `spartan.outer`, the integer front runs its exponent forest. When Keccak is on and the
plan has shared ticks, Rust runs the forest and the Keccak GKR as one chain of ticks. This file
gives the type of what that run leaves for later stages.

The run ends each stream at a point with claimed values: the forest at its leaf, the Keccak GKR
at its last layer. The front then binds the leaves to native endpoints. The Keccak tail and the
routing finish give the Keccak RAM endpoints, which `KeccakRamDraw` holds with their
coefficients.

How to read the dimensions: the points are lists, as in Rust. The full shape does not give the
forest's leaf sources, its exponent schedule or the Keccak shape, so the lengths are not in the
types. The joint oracles `Integer.jointOracles s a shape` name the schedule `a` and the Keccak
shape. Given those two, each stream end has a fixed length: `JointTickOutput.SizedBy` states it,
and `sizedBy_ofEnds` proves it for the ends of the typed streams. The count of native endpoints
has no source in the shape or in the joint oracles.

## Main definitions

* `StreamEnd`: a point and the values claimed there.
* `JointTickOutput`: the two stream ends and the native endpoints.
* `jointTickLive`: Xkeccak or Xbigint is on.
* `exponentEnd`, `keccakEnd`: the stream ends of the typed BitZ and Keccak streams.
* `JointTickOutput.SizedBy`: the lengths of the stream ends, given the schedule and the Keccak
  shape.

## Main statements

* `sizedBy_ofEnds`: an output built from typed stream ends has those lengths.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)
open Verifier.Transcript (F128)

/-- **The end of one stream of ticks**: the point that the last tick draws, and the values
claimed at that point.
`crates/binary-jolt-verifier/src/bitz/front.rs:547` (`verify_chains`) -/
structure StreamEnd : Type where
  /-- The point of the last tick, least significant coordinate first. -/
  point : List F128
  /-- The values claimed at the point. -/
  values : List F128

/-- **What the exponent forest and the Keccak GKR leave before `spartan.outer`.**

* `exponent`: the forest's leaf point and claim, when the front has a forest.
* `keccak`: the Keccak GKR's last layer point and claim, when Keccak runs.
* `native`: the front's native endpoints, bound from the leaves and normalized.

The Keccak RAM endpoints of the routing finish are Xkeccak's own: `KeccakRamDraw` holds them.

How to read the run: with shared ticks, one chain returns both stream ends. Without shared
ticks, each stream ends on its own, and the same fields hold its end.
`crates/binary-jolt-verifier/src/bitz/front.rs:547` (`verify_chains`, the two ends),
`crates/binary-jolt-verifier/src/bitz/front.rs:522` (`normalize_endpoints`) -/
structure JointTickOutput : Type where
  /-- The forest's leaf point and claim. -/
  exponent : Option StreamEnd
  /-- The Keccak GKR's last layer point and claim. -/
  keccak : Option StreamEnd
  /-- The front's native endpoints. -/
  native : List Integer.Records.NativeEndpoint

/-- **Whether the joint tick output is exposed**: Xkeccak or Xbigint is on. The M front alone
stays inside the host's own stages.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:123`
(`has_shared_ticks`) and `:126` (`xbigint`) -/
def jointTickLive (s : Shape) : Bool :=
  Addon.xkeccak.enabled s.configuration || Addon.xbigint.enabled s.configuration

/-! ## The lengths of the stream ends -/

/-- **The end of the exponent forest**, from the BitZ state after the last layer. The point is
the child point of the last layer, and the one value is the leaf claim.

How to read the Lean: `Integer.LayerState a l` is the claim before BitZ layer `l`. The stream has
`a.layerCount` layers, so its end is the state tagged `a.layerCount`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::ForestClaim` -/
def exponentEnd {n : ℕ} {a : Integer.ExponentSchedule n}
    (leaf : Integer.LayerState a a.layerCount) : StreamEnd :=
  ⟨List.ofFn leaf.point, [leaf.claim]⟩

/-- **The end of the Keccak GKR**, from the claim after its last layer: the pack and segment
point, and the claimed weighted sum.

How to read the Lean: the claim's instance weights and position weights are functions of the
layer challenges. The end does not repeat them.
`crates/binary-jolt-keccak-gkr/src/verify.rs::VerificationClaim` -/
def keccakEnd {shape : Keccak.Shape} (claim : Keccak.Claim shape F128) : StreamEnd :=
  ⟨List.ofFn claim.point, [claim.value]⟩

/-- **The lengths of the stream ends**, given the exponent schedule `a` and the Keccak shape. The
forest's end has `a.parentVars a.layerCount` coordinates and one value. The Keccak end has one
coordinate per pack and segment variable, and one value.

Why these two parameters: they are the second and third index of the joint oracles
`Integer.jointOracles s a shape`. The full shape alone does not give them. -/
def JointTickOutput.SizedBy {n : ℕ} (a : Integer.ExponentSchedule n) (shape : Keccak.Shape)
    (t : JointTickOutput) : Prop :=
  (∀ e ∈ t.exponent, e.point.length = a.parentVars a.layerCount ∧ e.values.length = 1) ∧
    ∀ k ∈ t.keccak, k.point.length = shape.yVars ∧ k.values.length = 1

/-- **An output built from typed stream ends has the stated lengths.** Each end is optional,
and the native endpoints are any list. -/
theorem sizedBy_ofEnds {n : ℕ} (a : Integer.ExponentSchedule n) (shape : Keccak.Shape)
    (leaf : Option (Integer.LayerState a a.layerCount)) (claim : Option (Keccak.Claim shape F128))
    (native : List Integer.Records.NativeEndpoint) :
    (⟨leaf.map exponentEnd, claim.map keccakEnd, native⟩ : JointTickOutput).SizedBy a shape := by
  refine ⟨fun e he => ?_, fun k hk => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Option.mem_map.mp he
    simp [exponentEnd]
  · obtain ⟨x, -, rfl⟩ := Option.mem_map.mp hk
    simp [keccakEnd]

end BinaryJoltQed.Piop.Composition.Full.Spine
