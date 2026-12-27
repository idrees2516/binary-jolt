import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LayoutGeometry
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Keccak

/-!
# The pointer layouts and the geometry of a Keccak partition

A Keccak partition commits an affine cycle pointer and one affine base per port. The cycle
pointer splits the $\log T$ cycle bits into $\lceil \log T / 5 \rceil$ balanced digits. Every
base uses the RAM layout's read-address digits
(`keccak_port/shape.rs::KeccakPortShape::for_height`). This file states those layouts and the
partition's geometry through `PortedGeometry.ofLayouts`.

## Main definitions

* `keccakCycleWidths`, `keccakLayouts`: the layouts of a partition.
* `keccakRecords`: the honest pointers of the committed records.
* `keccakGeometry`: the geometry of a partition, the parameter of `keccakDescriptor`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (KeccakPortRecord)

variable {O : OracleBundle} {S : Type}

/-- **The cycle digit widths of a Keccak partition**: $\log T$ bits in
$\lceil \log T / 5 \rceil$ balanced digits, the wider digits low. Unlike the specification's
`Full.keccakCycleWidths`, which is `none` where Rust's `Pointer::balanced` rejects $\log T$, it is
a plain list with no check of $\log T$ (the two agree by `full_keccakCycleWidths_eq`).

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::for_height` -/
def keccakCycleWidths (logT : ℕ) : List ℕ :=
  Protocol.Layout.balancedWidths logT ((logT + 4) / 5)

/-- **The pointer layouts of a Keccak partition.**

How to read it. `logT` is the trace's $\log T$ and `widths` the chunk widths of the RAM layout.
Every base takes the RAM read-address widths. Port `π` has $\lceil \log_2 N_\pi \rceil$ lane
bits, $N_\pi$ covering every active word count. `protects` says the partition is a protected
writer, which depends on the other families' reads of RAM.

Why `positive` is there. The RAM layout's read-address widths are each at least one bit, since
Rust's `Layout::from_widths` rejects any other width
(`crates/binary-jolt-arith/src/layout.rs::Layout::from_widths`).

`crates/binary-jolt-verifier/src/stages/link/keccak_port/geometry.rs::port_family`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::base_widths`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::parameters`, `:114`
(`protected`) -/
def keccakLayouts (sponge : Bool) (called : Fin 2 → Bool) (logT : ℕ)
    (widths : Protocol.Layout.ChunkWidths) (positive : ∀ w ∈ widths.ram, 0 < w)
    (protects : Bool) :
    PortedLayouts (keccakPortCount sponge) where
  cycleWidths := keccakCycleWidths logT
  baseWidths _ := widths.ram
  portLaneBits π := Nat.clog 2 (Finset.univ.sup fun f => keccakWords sponge called f π)
  protects := protects
  positive _ := positive

/-- **The honest pointers of the Keccak records**: each row's cycle and port bases. Rows past
the active records hold the inactive record.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::KeccakPortShape` -/
def keccakRecords {recordBits : ℕ} (sponge : Bool) (records : O.Data → List KeccakPortRecord) :
    PortedRecords O recordBits (keccakPortCount sponge) where
  cycle data g := (keccakRow (records data) (vertexIndex g)).cycle
  base data π g := (keccakRow (records data) (vertexIndex g)).bases.toList.getD π 0

/-- **The geometry of a Keccak partition**: `PortedGeometry.ofLayouts` over the partition's
layouts, with the records' honest indicator columns.

How to read it. The arguments shared with `keccakDescriptor` mean the same here, and
`positive` is as in `keccakLayouts`. `points` holds $a_{\rm ram}$, $r_4$, $r_5$ and the
word-bit point. `plan`, `pointBits`, `claims` and `degrees` are the inputs
that `ofLayouts` does not derive.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/geometry.rs::port_family` -/
def keccakGeometry (sponge : Bool) (called : Fin 2 → Bool) (capacity logT : ℕ)
    (widths : Protocol.Layout.ChunkWidths) (positive : ∀ w ∈ widths.ram, 0 < w)
    (protects : Bool) (records : O.Data → List KeccakPortRecord) (p : Fin 6 → F128)
    (points : PortedPoints)
    (plan : PortedPlan (keccakRecordBits capacity) 2 (keccakPortCount sponge)) (pointBits : ℕ) (claims : PortedClaims S)
    (degrees : PortedDegrees (keccakLaneBits sponge called) (keccakRecordBits capacity)) :
    PortedGeometry O S (keccakLaneBits sponge called) (keccakRecordBits capacity) 2
      (keccakPortCount sponge) :=
  PortedGeometry.ofLayouts (keccakLayouts sponge called logT widths positive protects) points
    ((keccakRecords sponge records).indicator
      (keccakLayouts sponge called logT widths positive protects))
    (keccakWords sponge called) (keccakRoutes sponge called)
    (fun data => keccakSelector (records data)) (fun data => keccakIncrement sponge p (records data))
    plan pointBits claims degrees

end BinaryJoltQed.Piop.Reduce.Ports.Ported
