import BinaryJoltQed.Piop.Reduce.Cycles.Defs.Members
import BinaryJoltQed.Spec.Full.Epoch1.Shape

/-!
# The values that add-ons hand to the full host

Add-ons hand three kinds of typed value to the host. This file fixes their types for a full shape.

* The closing draw. The add-on that closes the gather of `router.slots` reserves four scalars:
  the native lane pair and the two slot multipliers.
* The cycle exports. After `router.cycles` the host reads advice counts, column claims of the
  bits reduction and the Xbigint lane claims.
* The port addresses. The shared port preparation reads early port addresses as field elements.

## Main definitions

* `ClosingDraw`: the four scalars of the closing gather.
* `traceWidth`: the number of trace columns of a full shape, from its native sheets.
* `BigintLaneClaims`: the Xbigint lane value and its optional tag.
* `CycleExport`: one value the host reads after `router.cycles`.
* `PortAddress`: an early port address.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Verifier.Transcript (F128)

/-- **The four scalars that the closing gather of `router.slots` reserves.** The last gather's
squeeze has two scalars beyond its coefficients: the native lane pair. A second group follows
with the two slot multipliers. The first multiplier scales the registered gather against the
native claim. The second scales every gather, so one draw serves them all.

Why one record for every shape: the count is four whatever add-on closes the gather.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather`,
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::gather_lambdas`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` -/
structure ClosingDraw : Type where
  /-- The native lane pair, squeezed with the last gather's coefficients. -/
  lanePair : Fin 2 → F128
  /-- The multiplier of the registered gather against the native claim. -/
  coefficient : F128
  /-- The multiplier of the gathers. Rust draws it once and repeats it per gather. -/
  alpha : F128

/-- **The number of trace columns of a full shape**: 256 per trace sheet. The trace sheets are
the native sheets, which the native read addresses fix. A growing table commits more sheets.

Why trace and not committed columns: a column claim weights the bits reduction's columns. Rust
sizes that vector by the layout's sheets, which are the hosted member's trace sheets.
`crates/binary-jolt-verifier/src/claims/bits_reduction.rs::BitsColumnClaim`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/bits_reduction.rs::BitsReduction::dimensions`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/bits_reduction.rs:311` (the column vector),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:314` (`layout().log_sheets()`),
`crates/binary-jolt-arith/src/layout.rs::Layout::columns` -/
abbrev traceWidth (s : Shape) : ℕ :=
  256 * 2 ^ s.core.placement.nativeLogSheets s.core.logKBytecode s.core.logKRam.toNat

/-- **The Xbigint lane claims that `memory.bytecode` reads**: the lane value at the router's
cycle point, and the tag when Xbigint owns the wire.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::BigintLaneClaims` -/
structure BigintLaneClaims : Type where
  /-- The lane value at the router's cycle point. -/
  lane : F128
  /-- The tag, present when Xbigint owns the wire. -/
  ownedTag : Option F128

/-- **One value that the host reads from an add-on after `router.cycles`.**

* `adviceCount c`: a product's count $c$. The host binds it into the advice residual.
* `columnClaim c`: a column claim of the bits reduction. Products and the Xbigint increment add
  one each. Rust merges them by adding values and joining supports.
* `bigintLanes c`: the Xbigint lane claims, read by `memory.bytecode`.

How to read the column claim: Rust stores a sparse support of column weights. The Lean claim
stores the weight of every trace column, zero off the support.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:747`, `:764`,
`:776` (`merge_columns` calls), `crates/binary-jolt-verifier/src/verifier/bigint.rs::merge_columns`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`lane_claims`) -/
inductive CycleExport (s : Shape) : Type
  /-- A product's count, bound into the advice residual. -/
  | adviceCount (c : F128)
  /-- A column claim of the bits reduction. -/
  | columnClaim (c : Reduce.Cycles.AddedColumnClaim (traceWidth s))
  /-- The Xbigint lane claims. -/
  | bigintLanes (c : BigintLaneClaims)

/-- **An early port address**: a field element, such as a Keccak call's address. The port
families fix the order of the list.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs:36` (`keccak_addresses`) -/
abbrev PortAddress (_s : Shape) : Type :=
  F128

end BinaryJoltQed.Piop.Composition.Full.Spine
