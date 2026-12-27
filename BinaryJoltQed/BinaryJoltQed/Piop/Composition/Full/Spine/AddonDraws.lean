import BinaryJoltQed.Piop.Composition.Full.Spine.EndCounts
import BinaryJoltQed.Piop.Composition.Full.Spine.StageInputs

/-!
# The host records with the add-on values, and the record at each position

`FrontDraws`, `CycleDraws`, `BytecodeDraws` and `ReduceDraws` miss some values that the add-on
stages read (`AfterCycles.lean`, `StageInputs.lean`). This file writes out the four records with
those values as fields. `HostDraws` takes them at those four positions.

* Before `spartan.outer`: the shared values, then the Xbigint registration draws.
* After `router.cycles`: the shared values, then the Xgf128 product's values, the carry-less
  product's values, each Keccak partition's flag link and the Xbigint record draws.
* At `memory.bytecode`: the shared values, then the record draw of each product.
* At `reduce.cycles`: the cycle point, then the endpoints of Xgf128, the carry-less product,
  Xkeccak and Xbigint.

Each `Option` add-on field is `none` when the shape has no records of that family. The Keccak
list is empty when the shape has no Keccak partition.

## Main definitions

* `AddonFrontDraws`: `FrontDraws` with the Xbigint registration draws.
* `AddonCycleDraws`: `CycleDraws` with the products' cycle values, the Keccak flag links and
  the Xbigint record draws.
* `AddonBytecodeDraws`: `BytecodeDraws` with the products' record draws.
* `AddonReduceDraws`: `ReduceDraws` with the four add-ons' endpoints.
* `AddonReduceDraws.WellFormed`: every present endpoint has the counts of the shape.
* `HostDraws`: the record at each position.
* `hostBigintLanes`: the Xbigint lane claims that `memory.bytecode` reads.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Binary (BinaryKind)
open Schedule (Addon)

/-- **The host values before `spartan.outer`, with the Xbigint registration draws.**

Why an `Option`: Rust registers Xbigint only when the shape places Xbigint classes.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`:164-167` (`register`) -/
structure AddonFrontDraws (s : Shape) : Type extends FrontDraws s where
  /-- The Xbigint registration draws, if the shape has Xbigint classes. -/
  bigintRegistration : Option BigintRegistrationDraws

/-- **The Xbigint registration draws, or empty lists without them.** The readers take length
premises, which empty lists fail for every class. -/
def AddonFrontDraws.registration {s : Shape} (d : AddonFrontDraws s) : BigintRegistrationDraws :=
  d.bigintRegistration.getD ⟨[], [], []⟩

/-- **The host values after `router.cycles`, with the add-on values**: $r_{\mathrm{bit}}$ and
$r_3$, then each product's pushed weights, reads and count, then each Keccak partition's flag
link, then the Xbigint record draws.

Why Xgf128 comes first: the other host records list it first too (`OuterDraws`, `SlotsDraws`).
Rust draws the flag links before $r_3$ and the Xbigint record draws after it. The order of
fields does not change any claim.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:732-733`
(`r_bit`, `r_3`), `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`
(the products), `crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs:214` (the flag link
draws), `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:743` (the
Xbigint record draws) -/
structure AddonCycleDraws (s : Shape) : Type extends CycleDraws s where
  /-- The Xgf128 product's values, if the shape has Xgf128 records. -/
  gf : Option GfCycleOutput
  /-- The carry-less product's values, if the shape has carry-less records. -/
  carryless : Option CarrylessCycleOutput
  /-- Each Keccak partition's flag link, in partition order. -/
  keccakFlags : List KeccakFlagLink
  /-- The Xbigint record draws, if the shape has Xbigint classes. -/
  bigintRecords : Option BigintRecordDraws

/-- **The Xbigint record draws, or empty lists without them.** -/
def AddonCycleDraws.recordDraws {s : Shape} (d : AddonCycleDraws s) : BigintRecordDraws :=
  d.bigintRecords.getD ⟨[], []⟩

/-- **The host values at `memory.bytecode`, with each product's record draw.**

How to read a record draw: the source coefficients, $\beta$, the write coefficient for Xgf128,
the point $\tau$, then the mirror coefficients. Rust draws Xgf128's, then the carry-less
product's, after the Keccak record draws.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`prepare`),
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
structure AddonBytecodeDraws (s : Shape) : Type extends BytecodeDraws s where
  /-- The Xgf128 product's record draw, if the shape has Xgf128 records. -/
  gfRecordDraw : Option (List F128)
  /-- The carry-less product's record draw, if the shape has carry-less records. -/
  carrylessRecordDraw : Option (List F128)

/-- **A product's record draw, or the empty list without one.** -/
def AddonBytecodeDraws.recordDraw {s : Shape} (d : AddonBytecodeDraws s) :
    BinaryKind → List F128
  | .gf128 => d.gfRecordDraw.getD []
  | .carryless => d.carrylessRecordDraw.getD []

/-- **The host values at `reduce.cycles`, with the add-ons' endpoints**: the cycle point $r_3$,
then the endpoints of Xgf128, the carry-less product, Xkeccak and Xbigint.

Why this order: Rust's bytecode host lists the Keccak members, the integer member, the binary
members and the Xbigint members. The products come first here only to match the earlier
records. The order of fields does not change any claim.
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the senders of `Shape`) -/
structure AddonReduceDraws (s : Shape) : Type extends ReduceDraws s where
  /-- The Xgf128 product's endpoint, if the shape has Xgf128 records. -/
  gf : Option (ProductReduceEnd (productLogRecords s .gfMultiply))
  /-- The carry-less product's endpoint, if the shape has carry-less records. -/
  carryless : Option (ProductReduceEnd (productLogRecords s .carrylessMultiply))
  /-- Xkeccak's endpoints, if the shape has Keccak records. -/
  keccak : Option KeccakReduceEnd
  /-- Xbigint's endpoints, if the shape has Xbigint records. -/
  bigint : Option BigintReduceEnd

/-- **Every present endpoint has the counts of the shape.**

How to read the argument: `mirrors` gives the Xbigint call pointer, which the shape does not
record. -/
def AddonReduceDraws.WellFormed (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) {s : Shape}
    (d : AddonReduceDraws s) : Prop :=
  (∀ e ∈ d.gf, e.WellFormed s .gf128) ∧ (∀ e ∈ d.carryless, e.WellFormed s .carryless) ∧
    (∀ e ∈ d.keccak, e.WellFormed s) ∧ (∀ e ∈ d.bigint, e.WellFormed mirrors s)

/-- **The values that the full host exposes at each position.** Before `spartan.outer`, after
`router.cycles`, at `memory.bytecode` and at `reduce.cycles` the record carries the add-on
values. Before `spartan.outer` it also exposes the output of the exponent and Keccak ticks and
Xkeccak's RAM coefficients, each where its add-ons are on.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def HostDraws (s : Shape) : HostPosition → Type
  | .beforeOuter => AddonFrontDraws s
  | .outer => OuterDraws s
  | .beforeSlots => SlotsDraws s
  | .afterCycles => AddonCycleDraws s
  | .bytecode => AddonBytecodeDraws s
  | .reduce => AddonReduceDraws s

/-- **The Xbigint lane claims that `memory.bytecode` reads**, from the cycle values after
`router.cycles`. They are `none` where Xbigint is off or has no records, as in Rust.

How to read the Lean: `Gate.get` opens the gate where Xbigint is on.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`lane_claims`) -/
def hostBigintLanes (s : Shape) (d : HostDraws s .afterCycles) : Option BigintLaneClaims :=
  let c : CycleDraws s := (show AddonCycleDraws s from d).toCycleDraws
  if h : Addon.xbigint.enabled s.configuration = true then
    (Gate.get _ h c.bigint).map bigintLaneClaims
  else none

end BinaryJoltQed.Piop.Composition.Full.Spine
