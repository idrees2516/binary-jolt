import BinaryJoltQed.Piop.Composition.Full.Spine.Readers

/-!
# The Xgf128 product's readers of the host values

The Xgf128 product reads the same three host values as the carry-less product: its point
$\tau$ of `spartan.outer`, its outer report, and its joined report at `memory.bytecode`. This file
defines each reader as a projection of the records in `HostDraws`. It mirrors the carry-less
readers of `Spine/Readers.lean`.

Two facts set Xgf128 apart. Rust draws the Xgf128 point before the carry-less point. The Xgf128
record reduction has a write term, so it reads the high increment $I$ of `memory.value`.

A reader returns zero values where the shape has no Xgf128 records. The Xgf128 slots are then
gated off, so those values are never read.

## Main definitions

* `gfTau`, `gfReport`, `gfJoined`: the readers at the shape's exponents.
* `gfHighIncrement`: the high increment that the joined report carries.
* `gfTauAt`, `gfReportAt`, `gfJoinedAt`: the readers at a view's exponents.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Binary (RecordInput)

/-- **The Xgf128 product's point $\tau$** among the draws of `spartan.outer`. It is zero where
the shape has no Xgf128 records.

Rust draws the product points in the order of `rounds`, Xgf128 first.
`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer`,
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
def gfTau (s : Shape) (d : HostDraws s .outer) :
    Fin (productLogRecords s .gfMultiply) → F128 :=
  (show OuterDraws s from d).gfTau.getD 0

/-- **The Xgf128 product's outer report**, read before `router.slots`: its point $\tau$, its
endpoint $\rho$ and its values $a, b, v, h$. It is zero where the shape has no Xgf128 records.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`
(the product endpoints),
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::ProductEndpoint` -/
def gfReport (s : Shape) (d : HostDraws s .beforeSlots) :
    OuterReport (productLogRecords s .gfMultiply) :=
  (show SlotsDraws s from d).gf.getD ⟨0, 0, 0⟩

/-- **The host values that the Xgf128 record member reads at `memory.bytecode`**: the points
$r_{\mathrm{bit}}$, $r_3$, $r_5$ and the product's record input. The input holds the nine
pushed weights, the count and the high increment. It is zero where the shape has no Xgf128
records.

Why $r_5$: the high increment is a claim at $(r_{\mathrm{bit}}, r_5)$.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`reg.prepare`),
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def gfJoined (s : Shape) (d : HostDraws s .bytecode) : JoinedReport s.core.logT 9 :=
  let b : BytecodeDraws s := (show AddonBytecodeDraws s from d).toBytecodeDraws
  { bitPoint := b.bitPoint
    cyclePoint := b.cyclePoint
    writePoint := b.writePoint
    input := b.gf.getD ⟨0, 0, 0⟩ }

/-- **The high increment $I$ that the Xgf128 record reduction reads.** It is the claim
`inc_hi` of `memory.value` at $(r_{\mathrm{bit}}, r_5)$. Its coefficient is the write
coefficient of the record draw. It is zero where the shape has no Xgf128 records.

How to read the Rust: `inc_hi` is optional, present when the registers have pair writes. The
Xgf128 preparation rejects a missing one, so an accepting run has it.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` (`inc_hi`),
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def gfHighIncrement (s : Shape) (d : HostDraws s .bytecode) : F128 :=
  (gfJoined s d).input.highIncrement

/-- **The reader `productTau` of the Xgf128 slots**, at a view's record exponent `n`. The premise
`h` says the view has the shape's Xgf128 record exponent. -/
def gfTauAt (s : Shape) {n : ℕ} (h : n = productLogRecords s .gfMultiply)
    (d : HostDraws s .outer) : Fin n → F128 :=
  castPoint h (gfTau s d)

/-- **The reader `outerReport` of the Xgf128 slots**, at a view's record exponent `n`. The
premise `h` says the view has the shape's Xgf128 record exponent. -/
def gfReportAt (s : Shape) {n : ℕ} (h : n = productLogRecords s .gfMultiply)
    (d : HostDraws s .beforeSlots) : OuterReport n :=
  castReport h (gfReport s d)

/-- **The reader `joined` of the Xgf128 slots**, at a view's trace exponent `logT` and source
count `k`. The premises say the view has the shape's trace exponent and nine sources. -/
def gfJoinedAt (s : Shape) {logT k : ℕ} (hT : logT = s.core.logT) (hk : k = 9)
    (d : HostDraws s .bytecode) : JoinedReport logT k := by
  subst hT hk
  exact gfJoined s d

/-- With the shape's own record exponent, `gfTauAt` is `gfTau`. -/
@[simp]
theorem gfTauAt_rfl (s : Shape) (d : HostDraws s .outer) : gfTauAt s rfl d = gfTau s d :=
  rfl

/-- With the shape's own record exponent, `gfReportAt` is `gfReport`. -/
@[simp]
theorem gfReportAt_rfl (s : Shape) (d : HostDraws s .beforeSlots) :
    gfReportAt s rfl d = gfReport s d :=
  rfl

/-- With the shape's own exponents, `gfJoinedAt` is `gfJoined`. -/
@[simp]
theorem gfJoinedAt_rfl (s : Shape) (d : HostDraws s .bytecode) :
    gfJoinedAt s rfl rfl d = gfJoined s d :=
  rfl

/-- **The high increment of a present record input.** When the shape has Xgf128 records, the
high increment is the one the record input carries. -/
theorem gfHighIncrement_of_some (s : Shape) (d : HostDraws s .bytecode) (input : RecordInput 9)
    (h : (show AddonBytecodeDraws s from d).gf = some input) :
    gfHighIncrement s d = input.highIncrement := by
  simp only [gfHighIncrement, gfJoined]
  rw [h]
  rfl

end BinaryJoltQed.Piop.Composition.Full.Spine
