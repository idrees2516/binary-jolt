import BinaryJoltQed.Piop.Composition.Full.Spine.AddonDraws

/-!
# The carry-less product's readers of the host values

The carry-less slots (`CarrylessParts`) take three readers of the host's draws as parameters:
`productTau`, `outerReport` and `joined`. This file defines each one as a projection of the
records in `HostDraws`, so a later package can delete the parameters.

The slots state each reader at the record exponent of their view. The records use the shape's
record exponent `productLogRecords`. The `cast` forms move a reader across an equality of the
two exponents.

A reader returns zero values where the shape has no carry-less records. The slots are then
gated off, so those values are never read.

## Main definitions

* `carrylessTau`, `carrylessReport`, `carrylessJoined`: the readers at the shape's exponent.
* `castPoint`, `castReport`: the move across an equality of exponents.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Binary (RecordInput)

/-- **A point moved across an equality of lengths**: the same coordinates, reindexed. -/
def castPoint {m n : ℕ} (h : m = n) (p : Fin n → F128) : Fin m → F128 :=
  fun k => p (Fin.cast h k)

/-- Moving a point across `rfl` does nothing. -/
@[simp]
theorem castPoint_rfl {n : ℕ} (p : Fin n → F128) : castPoint rfl p = p :=
  rfl

/-- **An outer report moved across an equality of record exponents**: each point is reindexed,
and the values stay. -/
def castReport {m n : ℕ} (h : m = n) (r : OuterReport n) : OuterReport m where
  tau := castPoint h r.tau
  rho := castPoint h r.rho
  values := r.values

/-- Moving an outer report across `rfl` does nothing. -/
@[simp]
theorem castReport_rfl {n : ℕ} (r : OuterReport n) : castReport rfl r = r :=
  rfl

/-- **The carry-less product's point $\tau$** among the draws of `spartan.outer`. It is zero
where the shape has no carry-less records.
`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer` -/
def carrylessTau (s : Shape) (d : HostDraws s .outer) :
    Fin (productLogRecords s .carrylessMultiply) → F128 :=
  (show OuterDraws s from d).carrylessTau.getD 0

/-- **The carry-less product's outer report**, read before `router.slots`: its point $\tau$, its
endpoint $\rho$ and its values $a, b, v, h$. It is zero where the shape has no carry-less
records.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::ProductEndpoint` -/
def carrylessReport (s : Shape) (d : HostDraws s .beforeSlots) :
    OuterReport (productLogRecords s .carrylessMultiply) :=
  (show SlotsDraws s from d).carryless.getD ⟨0, 0, 0⟩

/-- **The host values that the carry-less record member reads at `memory.bytecode`**: the
points $r_{\mathrm{bit}}$, $r_3$, $r_5$ and the product's record input. The input is zero where
the shape has no carry-less records.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`from_upstream`) -/
def carrylessJoined (s : Shape) (d : HostDraws s .bytecode) : JoinedReport s.core.logT 5 :=
  let b : BytecodeDraws s := (show AddonBytecodeDraws s from d).toBytecodeDraws
  { bitPoint := b.bitPoint
    cyclePoint := b.cyclePoint
    writePoint := b.writePoint
    input := b.carryless.getD ⟨0, 0, 0⟩ }

/-- **The reader `productTau` of the carry-less slots**, at a view's record exponent `n`. The
premise `h` says the view has the shape's carry-less record exponent. -/
def carrylessTauAt (s : Shape) {n : ℕ} (h : n = productLogRecords s .carrylessMultiply)
    (d : HostDraws s .outer) : Fin n → F128 :=
  castPoint h (carrylessTau s d)

/-- **The reader `outerReport` of the carry-less slots**, at a view's record exponent `n`. The
premise `h` says the view has the shape's carry-less record exponent. -/
def carrylessReportAt (s : Shape) {n : ℕ} (h : n = productLogRecords s .carrylessMultiply)
    (d : HostDraws s .beforeSlots) : OuterReport n :=
  castReport h (carrylessReport s d)

/-- **The reader `joined` of the carry-less slots**, at a view's trace exponent `logT` and
source count `k`. The premises say the view has the shape's trace exponent and five sources. -/
def carrylessJoinedAt (s : Shape) {logT k : ℕ} (hT : logT = s.core.logT) (hk : k = 5)
    (d : HostDraws s .bytecode) : JoinedReport logT k := by
  subst hT hk
  exact carrylessJoined s d

/-- With the shape's own exponents, `carrylessJoinedAt` is `carrylessJoined`. -/
@[simp]
theorem carrylessJoinedAt_rfl (s : Shape) (d : HostDraws s .bytecode) :
    carrylessJoinedAt s rfl rfl d = carrylessJoined s d :=
  rfl

end BinaryJoltQed.Piop.Composition.Full.Spine
