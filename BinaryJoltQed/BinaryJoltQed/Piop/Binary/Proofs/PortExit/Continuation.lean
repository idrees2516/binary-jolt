import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Residual

/-!
# The port reduction built from the memory segment's output

The memory segment of the port exit runs first and returns an output `a`. In Rust the bytecode
host that closes the exit is built from that output. Its native points take $r_4$ and the
register address from the read batch, and $r_5$ from the value batch. Its native targets are
the read and value batches' claims. So the host's native part and native targets depend on `a`.

This file states the exit with the second step built for each output `a`. The protocol's round
shape and the error schedule stay fixed: only the host's values change with `a`.

## Main results

* `PortInventory.holds_checked_of_continuation`: any second step that checks the increment
  claims for each output `a`, run after a data-keeping memory segment, checks the whole exit.
* `PortInventory.holds_checked_of_port_continuation`: the same with the port reduction whose
  native part and native targets are built from `a`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction PFunctor OracleComp Verifier.Transcript
open Router.Slots (Checked Errors bindPair pairErrors)
open BinaryJoltQed.Piop.Ports (PortId)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open Reduce.Ports.Ported (PortedFamily)

namespace PortInventory

variable {O : OracleBundle} {S A : Type}
  {view : BinaryView O} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  {stage : CycleStage O}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}
  {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- **A second step built from the memory output checks the whole ported exit.** Run a segment
`s` that checks the memory claim and keeps its data. Then run a second step `next a`, built from
the output `a` of `s`. If `next a` checks the increment claims whenever `a` passes the output
test of `s`, the two check the whole exit. Each challenge has the error of its own step.

How to read it. `next a` may depend on `a` in its messages and checks. Its round shape `q` and
errors `cost` do not. The output test reads the pair `(a, b)` of the two outputs.

Why each premise is there. `keeps` lets the second step run on `data`. `next_checked` is needed
only for an output `a` that passes `checkedOut` on `data`.

`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem holds_checked_of_continuation (link : host.CycleJoin stage) (inventory : PortInventory O)
    (sent : link.Pre → PortedClaims inventory.providerCount)
    (reported : host.Joined → PortedClaims inventory.providerCount)
    (reported_after : ∀ u out (data : O.Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u)
    (claims : PortedClaims inventory.providerCount) (data : O.Data)
    {s : Choreo .oracle (.base O) O Unit Unit A p} {checkedOut : A → O.Data → Prop}
    {readErr : Errors p}
    (memory : Checked s data (inventory.MemoryHolds claims data) checkedOut readErr)
    (keeps : ∀ tr, (s.eval data tr).2.2 = data)
    {B : Type} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    (next : A → Choreo .oracle (.base O) O Unit Unit B q) {post : A → B → O.Data → Prop}
    {cost : Errors q}
    (next_checked : ∀ a, checkedOut a data →
      Checked (next a) data (inventory.IncrementsHold claims data) (post a) cost) :
    Checked (bindPair s next) data
      ((link.portedExit inventory sent reported reported_after).Holds claims data)
      (fun out e => checkedOut out.1 data ∧ post out.1 out.2 e) (pairErrors readErr cost) := by
  refine Checked.bindPair_of_keeps
    (mid := fun a d => checkedOut a d ∧ inventory.IncrementsHold claims data)
    (post := fun a b e => checkedOut a data ∧ post a b e) ?_ keeps fun a => ?_
  · by_cases hIncrements : inventory.IncrementsHold claims data
    · exact memory.weaken (fun h => ⟨h, hIncrements⟩) fun _ _ h => h.1
    · exact Checked.impossible fun _ h => hIncrements h.2
  · by_cases hOut : checkedOut a data
    · exact (next_checked a hOut).weaken (fun h => ⟨hOut, h⟩) fun _ _ h => h.2
    · exact Checked.impossible fun _ h => hOut h.1

/-- **The memory segment and a port reduction built from its output check the whole ported
exit.** This is `holds_checked_of_ports` with the host built for each output `a`. The native
part `native a` and the native targets `nativeTargets a` may depend on `a`. The native shape,
the earlier claims and the families stay fixed, so the round shape and the errors do too.

How to read it. In Rust the bytecode host reads $r_4$ and the register address from the read
batch, and $r_5$ from the value batch. Its native targets are those batches' claims. The memory
output `a` carries them.

Why each premise is there. `memory` and `keeps` are the memory segment, as in
`holds_checked_of_ports`. `listed` to `trueIncrement` are the premises of
`incrementsChecked_of_ports` at the statement `statement a`. `port` is the port reduction's
soundness for a true host input, at the host built from `a`.

`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace` -/
theorem holds_checked_of_port_continuation (link : host.CycleJoin stage)
    (inventory : PortInventory O)
    (sent : link.Pre → PortedClaims inventory.providerCount)
    (reported : host.Joined → PortedClaims inventory.providerCount)
    (reported_after : ∀ u out (data : O.Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u)
    (claims : PortedClaims inventory.providerCount) (data : O.Data)
    {s : Choreo .oracle (.base O) O Unit Unit A p} {checkedOut : A → O.Data → Prop}
    {readErr : Errors p}
    (memory : Checked s data (inventory.MemoryHolds claims data) checkedOut readErr)
    (keeps : ∀ tr, (s.eval data tr).2.2 = data)
    {contracts : PortId → PortFamilyContract O S} {ids : List PortId}
    {shape : Hosted.NativeShape} (native : A → Hosted.NativePart O shape)
    (preceding : List (HostedClaim O)) (nativeTargets : A → Fin shape.claimCount → F128)
    (statement : A → S) (family : Fin inventory.providerCount → PortedFamily O S)
    (listed : ∀ k, inventory.providerId k ∈ ids)
    (named : ∀ k, contracts (inventory.providerId k) = (family k).contract)
    (sentResidual : ∀ a k, (family k).residual (statement a) = claims.increments k)
    (trueIncrement : ∀ a, checkedOut a data → ∀ k,
      Hosted.cubeSum ((family k).incrementSummand (statement a) data) =
        (inventory.provider claims.router k data).incrementPart claims.router.point)
    {portPost : A → PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids) → O.Data → Prop}
    {err : Errors (portProtocolSpec contracts ids shape (claimShapes preceding))}
    (port : ∀ a, Checked (portProtocol contracts ids (native a) preceding (nativeTargets a)
      (statement a)) data
      (∀ draws, (targetsAt contracts ids preceding (nativeTargets a) (statement a) draws, data) ∈
        Hosted.hostInputLanguage (native a) (membersAt contracts ids preceding (statement a) draws))
      (portPost a) err) :
    Checked (bindPair s fun a => portProtocol contracts ids (native a) preceding (nativeTargets a)
        (statement a)) data
      ((link.portedExit inventory sent reported reported_after).Holds claims data)
      (fun out e => checkedOut out.1 data ∧ portPost out.1 out.2 e)
      (pairErrors readErr err) :=
  holds_checked_of_continuation link inventory sent reported reported_after claims data memory
    keeps _ fun a hOut => incrementsChecked_of_ports inventory claims data (statement a) family
      listed named (sentResidual a) (trueIncrement a hOut) (port a)

end PortInventory

end BinaryJoltQed.Piop.Binary
