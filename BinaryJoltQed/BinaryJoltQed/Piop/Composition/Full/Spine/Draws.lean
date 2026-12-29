import BinaryJoltQed.Piop.Composition.Full.Spine.BigintDraws
import BinaryJoltQed.Piop.Composition.Full.Spine.CarrylessSlots
import BinaryJoltQed.Piop.Composition.Full.Spine.JointTick
import BinaryJoltQed.Piop.Composition.Full.Spine.KeccakDraws
import BinaryJoltQed.Spec.Full.Defs.Header

/-!
# The host values exposed at each position

At each `HostPosition` the full host exposes the values it has drawn or received so far. Add-ons
read them there. This file gives one record per position. Each record holds the shared host
fields, then one component per add-on that draws there. An add-on's component is gated on the
add-on.

* `outer`: the point $\tau$ of `spartan.outer`, then one point per product.
* `beforeSlots`: the outer endpoint and lane values, then each product's outer report.
* `afterCycles`: the word-bit point $r_{\mathrm{bit}}$, the cycle point $r_3$, then Xbigint's cycle
  values.
* `bytecode`: $r_{\mathrm{bit}}$, $r_3$, the write point $r_5$, each product's record input, then
  each Keccak partition's link draw and address.
* `reduce`: the cycle point $r_3$, then Xbigint's record endpoints of `memory.bytecode`.
* `beforeOuter`: the output of the exponent and Keccak ticks, when Xkeccak or Xbigint is on, and
  the Keccak RAM endpoints with their coefficients, when Xkeccak is on.

A product's component is `none` when the shape has no capacity for its family. `AddonDraws`
extends four of these records with the values that the add-on stages read, and defines
`HostDraws`, the record at each position.

## Main definitions

* `productLogRecords`: the record exponent of a product family.
* `FrontDraws`, `OuterDraws`, `SlotsDraws`, `CycleDraws`, `BytecodeDraws`, `ReduceDraws`: the
  records.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)
open BinaryJoltQed.Piop.Binary (RecordInput)
open Schedule (Addon)
open Router.Cycles.Join.Registered (BigintCycle)

/-- **The record exponent of a product family**: the bit width of its capacity minus one. It is
the number of rounds of the product's zero-check in `spartan.outer`.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
abbrev productLogRecords (s : Shape) (kind : _root_.BinaryJoltQed.Full.FamilyKind) : ℕ :=
  _root_.BinaryJoltQed.Full.clog2 (_root_.BinaryJoltQed.Full.Epoch1.familyCapacity s.records kind)

/-- **The host values before `spartan.outer`**: the joint tick output, then Xkeccak's RAM
endpoints with their coefficients.

Why the Keccak part is an `Option` inside its gate: Rust runs the Keccak chain only when the
shape has Keccak partitions. With Xkeccak on and no partition, the part is `none`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:115-119` (the chain
exists) and `:173-181` (`verify_native_stream`, `register_ram`) -/
structure FrontDraws (s : Shape) : Type where
  /-- The output of the exponent and Keccak ticks. -/
  tick : Gate (jointTickLive s) JointTickOutput
  /-- The Keccak RAM endpoints and their coefficients. -/
  keccakRam : Gate (Addon.xkeccak.enabled s.configuration) (Option KeccakRamDraw)

/-- **The draws of `spartan.outer`**: the lane point $\tau$, then each product's point.

Why $6 + \log T$ coordinates: the lane has 64 rows, six row variables, then the cycle variables.
Rust draws the Xgf128 point before the carry-less point.
`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer` -/
structure OuterDraws (s : Shape) : Type where
  /-- The lane point $\tau$: six row coordinates, then the cycle coordinates. -/
  tau : Fin (6 + s.core.logT) → F128
  /-- The Xgf128 product's point, if the shape has Xgf128 records. -/
  gfTau : Option (Fin (productLogRecords s .gfMultiply) → F128)
  /-- The carry-less product's point, if the shape has carry-less records. -/
  carrylessTau : Option (Fin (productLogRecords s .carrylessMultiply) → F128)

/-- **The host values before `router.slots`**: the outer endpoint $\rho_1 \mathbin{+\!\!+} r_1$,
the lane values $a_z, b_z, c_z$, then each product's outer report.
`crates/binary-jolt-verifier/src/verifier/outer.rs::Outer::outputs` (the lane values),
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::ProductEndpoint` -/
structure SlotsDraws (s : Shape) : Type where
  /-- The outer endpoint $\rho_1 \mathbin{+\!\!+} r_1$. -/
  point : Fin (6 + s.core.logT) → F128
  /-- The lane values $a_z, b_z, c_z$. -/
  laneValues : Fin 3 → F128
  /-- The Xgf128 product's outer report. -/
  gf : Option (OuterReport (productLogRecords s .gfMultiply))
  /-- The carry-less product's outer report. -/
  carryless : Option (OuterReport (productLogRecords s .carrylessMultiply))

/-- **The host values after `router.cycles`**: the word-bit point $r_{\mathrm{bit}}$, the first
six coordinates of the slot point, the cycle point $r_3$, then Xbigint's cycle values.

Why Xbigint's values are an `Option` inside its gate: Rust decodes them only when the shape has
Xbigint records.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:732-733`
(`r_bit`, `r_3`) and `:729-731` (`bigint_values`) -/
structure CycleDraws (s : Shape) : Type where
  /-- The word-bit point $r_{\mathrm{bit}}$. -/
  bitPoint : Fin wordBits → F128
  /-- The cycle point $r_3$. -/
  cyclePoint : Fin s.core.logT → F128
  /-- Xbigint's decoded cycle values. -/
  bigint : Gate (Addon.xbigint.enabled s.configuration) (Option BigintCycle)

/-- **The host values at `memory.bytecode`**: $r_{\mathrm{bit}}$, $r_3$, the write point $r_5$,
each product's record input, then each Keccak partition's link. A record input is the pushed
weights, the count and the high increment: five weights for the carry-less product, nine for
Xgf128. A Keccak link is the partition's record link draw and the address the prover sends.
The Keccak list follows the partitions, so it is empty when the shape has none.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:112` (`upstream_cells`)
and `:129` (`draw_records`) -/
structure BytecodeDraws (s : Shape) : Type where
  /-- The word-bit point $r_{\mathrm{bit}}$. -/
  bitPoint : Fin wordBits → F128
  /-- The cycle point $r_3$. -/
  cyclePoint : Fin s.core.logT → F128
  /-- The write point $r_5$. -/
  writePoint : Fin s.core.logT → F128
  /-- The Xgf128 product's record input. -/
  gf : Option (RecordInput 9)
  /-- The carry-less product's record input. -/
  carryless : Option (RecordInput 5)
  /-- Each Keccak partition's link draw and address, in partition order. -/
  keccakLinks : Gate (Addon.xkeccak.enabled s.configuration) (List (KeccakPartitionLink s))

/-- **The host values at `reduce.cycles`**: the cycle point $r_3$ of the cycle output, then
Xbigint's record endpoints of `memory.bytecode`, one per record reduction.
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream`
(the read of `router.bigint_claims`) -/
structure ReduceDraws (s : Shape) : Type where
  /-- The cycle point $r_3$. -/
  cyclePoint : Fin s.core.logT → F128
  /-- Xbigint's record endpoints, one per record reduction. -/
  bigintEndpoints : Gate (Addon.xbigint.enabled s.configuration) (List BigintBytecodeEndpoint)

end BinaryJoltQed.Piop.Composition.Full.Spine
