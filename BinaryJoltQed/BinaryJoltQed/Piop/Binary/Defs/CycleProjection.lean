import BinaryJoltQed.Piop.Composition.Defs.Reduction
import BinaryJoltQed.Piop.Memory.Bytecode.Defs.Hosted

/-!
# The cycle reduction's input built from the hosted bytecode output

The port exit ends with the hosted `memory.bytecode` batch. Its output is a host output: the host
point, the weights, the native value, the members' outputs and the residual. The cycle reduction
`reduce.cycles` reads three things from it: the bytecode address point $a_{\rm bc}$, the address
claim $z_{\rm bc}$ and the five public folds. Rust builds the cycle reduction's input in
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`.

This file builds the same input from the exit's output.
* The address point is the tail of the host point over the bytecode address rounds.
* The address claim is the host's one native value.
* The folds are the public fold tables at the address point (`Composition.bytecodeFolds`).
  Rust computes them after the batch in
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::finish`.
* The seven other native claims, the points, the added column claims and the tensor claims come
  from earlier stages, the port packet and the host members' outputs. They enter as parameters.

The epoch-1 model builds the same record in `Composition.MemoryClaims.nativeInput`.

## Main definitions

* `UpstreamCycleClaims`: the seven native cycle claims made before `memory.bytecode`.
* `hostedBytecodeOutput`: the host output read as the configured bytecode output.
* `hostedCycleRecord`: the RV64I record of the cycle reduction.
* `exitCycleInput`: the cycle reduction's input built from the exit's output.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Hosted Verifier.Transcript
open Reduce.Cycles (TableView BatchShape ConfiguredInput StageInput AddedColumnClaim TensorClaim
  familySize)
open Memory.Bytecode (NativeConfiguration Occupancy Points addedDraws bytecodeShape
  ConfiguredOutput)

variable {admitted : Verifier.Admitted}

/-- **The seven native cycle claims made before `memory.bytecode`.** These are the claims of
`router.cycles`, `memory.read` and `memory.value` that the cycle reduction reduces.

How to read it. Each field is one claimed value at the point where its stage made it. The
eighth native claim, the bytecode address claim, comes from the bytecode host output.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
structure UpstreamCycleClaims where
  /-- The RAM address claim of `memory.read` (`ram_read_checking.ram_ra`). -/
  ramRaRead : F128
  /-- The RAM address claim of `memory.value` (`ram_val_evaluation.ram_ra`). -/
  ramRaVal : F128
  /-- The `VariantBits` claim of `router.cycles`. -/
  variantBits : F128
  /-- The first position claim of `router.cycles` (`pos_ra_0`). -/
  posRa0 : F128
  /-- The second position claim of `router.cycles` (`pos_ra_1`). -/
  posRa1 : F128
  /-- The `ShouldBranch` claim of `router.cycles`. -/
  shouldBranch : F128
  /-- The register increment claim of `memory.value` (`registers_val_evaluation.inc`). -/
  inc : F128

/-- **The hosted bytecode output, read as the configured bytecode output.** The address point is
the tail of the host point over the bytecode rounds. The address claim is the host's native value.

How to read it. `out.1` is the host point and `out.2.2.1` the native values. The bytecode native
part reports one value, the address claim at the tail of the host point. `points` and
`coefficients` are the bytecode batch's points and drawn coefficients.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
def hostedBytecodeOutput (native : NativeConfiguration admitted) (occupancy : Occupancy)
    (points : Points admitted) (coefficients : Fin (17 + addedDraws native occupancy) → F128)
    {shapes : List MemberShape} (out : HostOutput (bytecodeShape admitted) shapes) :
    ConfiguredOutput admitted native occupancy where
  points := points
  coefficients := coefficients
  aBc := tailPoint (bytecodeShape admitted).rounds out.1
  addressClaim := out.2.2.1 (0 : Fin 1)

/-- **The RV64I record of the cycle reduction.** It holds the eight native claims, the five
points and the five folds, as Rust's `from_upstream` passes them.

How to read it. The address claim, the address point and the folds come from the bytecode
output. The folds are the public fold tables at the address point. The other claims and the
points come from the earlier stages.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
def hostedCycleRecord {native : NativeConfiguration admitted} {occupancy : Occupancy}
    (upstream : UpstreamCycleClaims) (output : ConfiguredOutput admitted native occupancy) :
    StageInput admitted where
  claims := ⟨output.addressClaim, upstream.ramRaRead, upstream.ramRaVal, upstream.variantBits,
    upstream.posRa0, upstream.posRa1, upstream.shouldBranch, upstream.inc⟩
  x := Vector.ofFn output.points.x
  r₃ := Vector.ofFn output.points.r₃
  r₄ := Vector.ofFn output.points.r₄
  r₅ := Vector.ofFn output.points.r₅
  aRam := Vector.ofFn output.points.aRam
  aBc := Vector.ofFn output.aBc
  folds := Composition.bytecodeFolds output

/-- **The cycle reduction's input built from the exit's output.** The exit's output is an
earlier output `x.1`, the port packet `x.2.1` and the bytecode host output `x.2.2`.

How to read it. The RV64I record reads the bytecode host output and the earlier claims. The added
column claims come from the earlier stages: the increment link, the bridge and the straddle
address. The tensor claims come from the earlier stages, the port packet and the host output.

Why each parameter is there.
* `points`, `coefficients`: the bytecode batch's points and coefficients. The same points are the
  cycle reduction's upstream points, since both stages read them from the same earlier outputs.
* `upstream`: the seven native claims made before `memory.bytecode`.
* `added`: the added column claims, from `router.cycles` and the integer bridge.
* `family`: the tensor claims, in the order of `FamilyClaims::ordered`. They read the port packet
  and the host output. Rust builds the record claims from the host members' outputs at the host
  endpoint (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`).

`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream` -/
def exitCycleInput {O : OracleBundle} {A P : Type} {shapes : List MemberShape}
    (view : TableView admitted O) (sh : BatchShape admitted) (native : NativeConfiguration admitted)
    (occupancy : Occupancy) (points : A → Points admitted)
    (coefficients : A → Fin (17 + addedDraws native occupancy) → F128)
    (upstream : A → UpstreamCycleClaims)
    (added : A → Fin sh.addedCount → AddedColumnClaim view.traceColumns)
    (family : A → P → HostOutput (bytecodeShape admitted) shapes → Fin (familySize sh) →
      TensorClaim view)
    (x : A × (P × HostOutput (bytecodeShape admitted) shapes)) : ConfiguredInput view sh where
  base := hostedCycleRecord (upstream x.1)
    (hostedBytecodeOutput native occupancy (points x.1) (coefficients x.1) x.2.2)
  added := added x.1
  family := family x.1 x.2.1 x.2.2

end BinaryJoltQed.Piop.Binary
