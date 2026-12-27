import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Residual
import BinaryJoltQed.Piop.Memory.Bytecode.Defs.Hosted
import BinaryJoltQed.Piop.Memory.Bytecode.Defs.Interface
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.LawfulDraws

/-!
# The port exit's native target from the earlier stages

The port exit's host runs the bytecode batch as its native part. Its native target is the
bytecode batch's input claim. Rust builds that claim from three earlier outputs: `router.cycles`,
`memory.read` and `memory.value`
(`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`). This file
defines the target that way. It then states the port exit with that target, where the port
reduction's input test also checks the native target.

## How the earlier output test is split

`holds_checked_of_ports` asks the cycle reduction to cover the memory segment's whole output test
`checkedOut`. Part of that test is only read by the bytecode batch: the register address claims
of `memory.read` and `memory.value`. The port reduction checks its native target. So the cycle
reduction need only cover a part `covered` of `checkedOut`, provided `covered` and a true native
target together give `checkedOut` (the premise `completes`).

## Main definitions

* `exitBytecodeInput`: the bytecode batch's input from the earlier outputs, in Rust's order.
* `exitNativeTargets`: the port exit's native target, the batched input claim.

## Main statements

* `nativeTargets_of_hostInput`: a true host input has a true native target.
* `PortInventory.holds_checked_of_ports_native`: `holds_checked_of_ports` with the native target
  read from the earlier output, and with the output test split as above.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Interaction PFunctor OracleComp Verifier.Transcript
open Router.Slots (Checked Errors bindPair pairErrors)
open BinaryJoltQed.Piop.Ports (PortId)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open Reduce.Ports.Ported (PortedFamily)
open Memory.Bytecode (NativeConfiguration Occupancy ConfiguredView ConfiguredInput addedDraws
  bytecodeShape configuredInputClaim projectConfiguredInput)

section Targets

variable {admitted : Verifier.Admitted} {native : NativeConfiguration admitted}
  {occupancy : Occupancy} {A : Type}

/-- **The bytecode batch's input from the earlier outputs.** The view `view` reads, from the
earlier output `a`, the ten `router.cycles` claims, the three `memory.read` claims and the two
`memory.value` claims, with their points. The input lists them in Rust's order.

How to read it. `projectConfiguredInput` fills the fifteen claims in the field order of
`BytecodeReadAddressInputClaims`. The `Advice` claim and the straddle value come last.

`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream` -/
def exitBytecodeInput (view : ConfiguredView admitted native occupancy A) (a : A) :
    ConfiguredInput admitted native occupancy :=
  projectConfiguredInput view a

/-- **The port exit's native target.** At the earlier output `a`, the target is the bytecode
batch's input claim. It batches the input claims of `exitBytecodeInput` with the coefficients
`coefficients a`.

How to read it. The bytecode native part has one claim (`bytecodeShape`), so the target does not
depend on its index.

`claims/bytecode_read.rs::BytecodeReadAddressSymbolic::input_expression` -/
def exitNativeTargets (view : ConfiguredView admitted native occupancy A)
    (coefficients : A → Fin (17 + addedDraws native occupancy) → F128) :
    A → Fin (bytecodeShape admitted).claimCount → F128 :=
  fun a _ => configuredInputClaim admitted native occupancy (exitBytecodeInput view a)
    (coefficients a)

end Targets

section Host

variable {O : OracleBundle} {S : Type} {contracts : PortId → PortFamilyContract O S}
  {ids : List PortId} {shape : Hosted.NativeShape} {native : Hosted.NativePart O shape}
  {preceding : List (HostedClaim O)}

/-- **A true host input has a true native target.** If the port reduction's host input holds at
every draw, each native target is the cube sum of its native summand.

Why it holds. The host input language lists the native claims first
(`Reduce.Ports.General.host_input_iff`). -/
theorem nativeTargets_of_hostInput {nativeTargets : Fin shape.claimCount → F128} {s : S}
    {data : O.Data}
    (inputs : ∀ draws, (targetsAt contracts ids preceding nativeTargets s draws, data) ∈
      Hosted.hostInputLanguage native (membersAt contracts ids preceding s draws)) :
    ∀ j, nativeTargets j = Hosted.cubeSum (native.summand j data) :=
  ((host_input_iff contracts ids native preceding nativeTargets s 0 data).1 (inputs 0)).1

end Host

namespace PortInventory

variable {O : OracleBundle} {S A : Type}
  {contracts : PortId → PortFamilyContract O S} {ids : List PortId}
  {shape : Hosted.NativeShape} {native : Hosted.NativePart O shape}
  {preceding : List (HostedClaim O)}
  {view : BinaryView O} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  {stage : CycleStage O}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}
  {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- **The second step of the native variant.** At one earlier output `a`, the port reduction is
checked from "`a` passes `checkedOut` and the increments hold" to "`a` passes `covered`, and the
port output test holds". -/
private theorem port_checked_native (inventory : PortInventory O)
    (claims : PortedClaims inventory.providerCount) (data : O.Data)
    {checkedOut covered : A → O.Data → Prop} (statement : A → S)
    (nativeTargets : A → Fin shape.claimCount → F128)
    (completes : ∀ a, covered a data →
      (∀ j, nativeTargets a j = Hosted.cubeSum (native.summand j data)) → checkedOut a data)
    (family : Fin inventory.providerCount → PortedFamily O S)
    (listed : ∀ k, inventory.providerId k ∈ ids)
    (named : ∀ k, contracts (inventory.providerId k) = (family k).contract)
    (sentResidual : ∀ a k, (family k).residual (statement a) = claims.increments k)
    (trueIncrement : ∀ a, checkedOut a data → ∀ k,
      Hosted.cubeSum ((family k).incrementSummand (statement a) data) =
        (inventory.provider claims.router k data).incrementPart claims.router.point)
    {portPost : A → PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids) → O.Data → Prop}
    {err : Errors (portProtocolSpec contracts ids shape (claimShapes preceding))}
    (port : ∀ a, Checked (portProtocol contracts ids native preceding (nativeTargets a)
      (statement a)) data
      (∀ draws, (targetsAt contracts ids preceding (nativeTargets a) (statement a) draws, data) ∈
        Hosted.hostInputLanguage native (membersAt contracts ids preceding (statement a) draws))
      (portPost a) err) (a : A) :
    Checked (portProtocol contracts ids native preceding (nativeTargets a) (statement a)) data
      (checkedOut a data ∧ inventory.IncrementsHold claims data)
      (fun b e => covered a data ∧ portPost a b e) err := by
  by_cases hCovered : covered a data
  · by_cases hOut : checkedOut a data
    · exact (incrementsChecked_of_ports inventory claims data (statement a) family listed named
        (sentResidual a) (trueIncrement a hOut) (port a)).weaken (fun h => ⟨hOut, h⟩)
        fun _ _ h => h.2
    · exact (port a).weaken
        (fun inputs => absurd (completes a hCovered (nativeTargets_of_hostInput inputs)) hOut)
        fun _ _ h => h.2
  · exact Checked.impossible fun _ h => hCovered h.1

/-- **The memory segment and the port reduction check the ported exit, with the native target
from the earlier output.** This is `holds_checked_of_ports` with two changes. The native target
`nativeTargets a` depends on the segment's output `a`. And the output test asks only that `a`
passes `covered`, not the whole `checkedOut`.

How to read it. The port reduction's input test includes "the native target is true". So when
`a` fails `checkedOut` but passes `covered`, the native target is false, and the port reduction
rejects off a bad draw. That is why the cycle reduction need only cover `covered`.

Why each premise is there. `completes` says `covered` and a true native target give `checkedOut`.
With `exitNativeTargets`, a true native target says the batched bytecode input claim is true.
The other premises are those of `holds_checked_of_ports`, with `nativeTargets a` in `port`.

`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`,
`batch/pipeline.rs::prepare_ports_stream` -/
theorem holds_checked_of_ports_native (link : host.CycleJoin stage) (inventory : PortInventory O)
    (sent : link.Pre → PortedClaims inventory.providerCount)
    (reported : host.Joined → PortedClaims inventory.providerCount)
    (reported_after : ∀ u out (data : O.Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u)
    (claims : PortedClaims inventory.providerCount) (data : O.Data)
    {s : Choreo .oracle (.base O) O Unit Unit A p} {checkedOut covered : A → O.Data → Prop}
    {readErr : Errors p}
    (memory : Checked s data (inventory.MemoryHolds claims data) checkedOut readErr)
    (keeps : ∀ tr, (s.eval data tr).2.2 = data)
    (statement : A → S) (nativeTargets : A → Fin shape.claimCount → F128)
    (completes : ∀ a, covered a data →
      (∀ j, nativeTargets a j = Hosted.cubeSum (native.summand j data)) → checkedOut a data)
    (family : Fin inventory.providerCount → PortedFamily O S)
    (listed : ∀ k, inventory.providerId k ∈ ids)
    (named : ∀ k, contracts (inventory.providerId k) = (family k).contract)
    (sentResidual : ∀ a k, (family k).residual (statement a) = claims.increments k)
    (trueIncrement : ∀ a, checkedOut a data → ∀ k,
      Hosted.cubeSum ((family k).incrementSummand (statement a) data) =
        (inventory.provider claims.router k data).incrementPart claims.router.point)
    {portPost : A → PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids) → O.Data → Prop}
    {err : Errors (portProtocolSpec contracts ids shape (claimShapes preceding))}
    (port : ∀ a, Checked (portProtocol contracts ids native preceding (nativeTargets a)
      (statement a)) data
      (∀ draws, (targetsAt contracts ids preceding (nativeTargets a) (statement a) draws, data) ∈
        Hosted.hostInputLanguage native (membersAt contracts ids preceding (statement a) draws))
      (portPost a) err) :
    Checked (bindPair s fun a => portProtocol contracts ids native preceding (nativeTargets a)
        (statement a)) data
      ((link.portedExit inventory sent reported reported_after).Holds claims data)
      (fun out e => covered out.1 data ∧ portPost out.1 out.2 e)
      (pairErrors readErr err) := by
  refine Checked.bindPair_of_keeps
    (mid := fun a d => checkedOut a d ∧ inventory.IncrementsHold claims data)
    (post := fun a b e => covered a data ∧ portPost a b e) ?_ keeps
    (port_checked_native inventory claims data statement nativeTargets completes family listed
      named sentResidual trueIncrement port)
  by_cases hIncrements : inventory.IncrementsHold claims data
  · exact memory.weaken (fun h => ⟨h, hIncrements⟩) fun _ _ h => h.1
  · exact Checked.impossible fun _ h => hIncrements h.2

end PortInventory

end BinaryJoltQed.Piop.Binary
