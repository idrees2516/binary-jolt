import BinaryJoltQed.Piop.Binary.Proofs.PortChecks
import BinaryJoltQed.Piop.Binary.Proofs.PortedExit
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Residual
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.BytecodePorts

/-!
# The scheduled port batch hosts the port families

The full configuration's `memory.bytecode` step is the scheduled port batch
(`portBytecodeBatch`): one host runs the native bytecode claim, the add-ons' claims and the port
families' claims. A true input of that batch makes every port family's claim true at every port
draw. This file reads the increment claims off those family claims, and so proves
`BinaryHost.BytecodeBatch.HostsPorts` for the scheduled batch.

## Main definitions

* `PortFamiliesCheckIncrements`: the port families' claims at every port draw make the reported
  increment claims true (a premise).

## Main results

* `portFamiliesCheckIncrements_of_ported`: the premise holds for the ported exit when each
  provider's family is a ported family whose residual is the reported increment claim and whose
  increment summand sums to the provider's true increment.
* `portBytecodeBatch_hostsPorts`: the scheduled port batch hosts the port families, with no
  claim handed to it by the step after the join.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost CycleStage)
open BinaryJoltQed.Piop.Hosted (NativeShape NativePart)
open BinaryJoltQed.Piop.Binary (PortInventory PortedClaims)
open BinaryJoltQed.Piop.Reduce.Ports.General (PortFamilyContract portClaims firstMember)
open BinaryJoltQed.Piop.Reduce.Ports.Ported (PortedFamily drawsWith familyDraws_drawsWith)
open BinaryJoltQed.Piop.Ports (PortId)

variable {O : OracleBundle} {view : BinaryView O} {outerSpec preSpec afterSpec spec :
    OracleProtocolSpec} {digits : DigitPointer O view.logT} {writes : Bool}
  {cfg : Bytecode.Configuration} {stage : CycleStage O}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec
    (stage.joinSpec preSpec afterSpec) spec}
  (A : AddonClaims (O := O) cfg (BytecodeStatement host))
  (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId)
  {shape : NativeShape} (native : BytecodeStatement host → NativePart O shape)
  (nativeTargets : BytecodeStatement host → Fin shape.claimCount → F128)

/-- **The port families check the increment claims** (a premise). At a statement of the batch,
suppose every port family's claim is true at every port draw. Then the increment claims that
the router steps report are true.

How to read it: this is a fact about the families `contracts` and the port exit `ports`, not
about the batch. Rust adds $\mu'$ times the increment claim $c_{\Delta,P}$ to the target of
family $P$'s write member, as its residual. So a write member that is true at two values of
$\mu'$ fixes $c_{\Delta,P}$ as the cube sum of the family's increment summand.
It does not hold for every port exit and every family list. With no listed family
(`ids = []`) the premise on the claims is empty, so a port exit whose `IncrementsHold` is
`False` fails it. `portFamiliesCheckIncrements_of_ported` proves it for the ported exit when
each provider's family is a ported family whose residual is the provider's reported increment
claim and whose increment summand sums to the provider's true increment.
`batch/pipeline.rs::PortBatchInputs::new`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_target` (the write
member) -/
def PortFamiliesCheckIncrements
    {link : (portHost A contracts ids native nativeTargets).CycleJoin stage}
    (ports : link.PortExit) : Prop :=
  ∀ (st : BytecodeStatement host) (data : O.Data),
    (∀ draws, ∀ c ∈ portFamilyClaims A contracts ids st draws,
      c.target = Hosted.cubeSum (c.member.summand data)) →
    ports.IncrementsHold (ports.reported st.joined) data

/-- **Ported families check the increment claims of the ported exit.** Let the port exit be the
ported exit of `inventory`. Let each provider `k` be the ported family `family k`, listed in the
batch under its name. Then the premise `PortFamiliesCheckIncrements` holds.

Why each premise is there.
* `listed`, `named`: the batch runs provider `k`'s family under the name
  `inventory.providerId k`.
* `sentResidual`: the family's residual is the provider's increment claim that the router steps
  report, as Rust takes it (`PortBatchInputs::new`).
* `trueIncrement`: on `data`, the family's increment summand sums to the provider's true
  increment. `PortInventory.trueIncrement_of_descriptors` gives it from the descriptor laws.

How to read the proof: the claims of the batch at the draws that are `slice` on the family and
zero elsewhere hold the family's claims at `slice`. So the family's claims are true at every
value of its draws, and `PortedFamily.residual_eq_of_claims` compares $\mu' = 0$ with
$\mu' = 1$.
`batch/pipeline.rs::PortBatchInputs::new`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::write`
(`PortWrite_P`) -/
theorem portFamiliesCheckIncrements_of_ported [Choreo.HasUniformChallenges preSpec]
    [Choreo.HasUniformChallenges afterSpec]
    {link : (portHost A contracts ids native nativeTargets).CycleJoin stage}
    (inventory : PortInventory O)
    {sent : link.Pre → PortedClaims inventory.providerCount}
    {reported : (portHost A contracts ids native nativeTargets).Joined →
      PortedClaims inventory.providerCount}
    {reported_after : ∀ u out (data : O.Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u}
    (family : Fin inventory.providerCount → PortedFamily O (BytecodeStatement host))
    (listed : ∀ k, inventory.providerId k ∈ ids)
    (named : ∀ k, contracts (inventory.providerId k) = (family k).contract)
    (sentResidual : ∀ st k, (family k).residual st = (reported st.joined).increments k)
    (trueIncrement : ∀ st data k, Hosted.cubeSum ((family k).incrementSummand st data) =
      (inventory.provider (reported st.joined).router k data).incrementPart
        (reported st.joined).router.point) :
    PortFamiliesCheckIncrements A contracts ids native nativeTargets
      (link.portedExit inventory sent reported reported_after) := by
  intro st data holds k
  have familyTrue : ∀ slice : Fin (contracts (inventory.providerId k)).drawCount → F128,
      ∀ c ∈ (contracts (inventory.providerId k)).claims st slice
        (firstMember contracts ids (A.preceding st).length (inventory.providerId k)),
        c.target = Hosted.cubeSum (c.member.summand data) := fun slice c listedIn =>
    holds (drawsWith contracts ids _ slice) c (List.mem_flatMap.mpr ⟨_, listed k, by
      rwa [familyDraws_drawsWith contracts ids _ (listed k)]⟩)
  rw [named k] at familyTrue
  show (reported st.joined).increments k = _
  rw [← sentResidual st k, (family k).residual_eq_of_claims st _ data familyTrue]
  exact trueIncrement st data k

/-- **The scheduled port batch hosts the port families.** A true input of the batch makes every
reported increment claim true. The step after the join hands the batch no claim of its own
here: the native bytecode claim's targets are part of the batch's statement.

How to read it: a true input makes every hosted claim true at every port draw
(`portBatchInput`), the port families' claims among them. `hFamilies` turns those into the
increment claims. -/
theorem portBytecodeBatch_hostsPorts {r : RecordSlot (O := O) cfg (BytecodeStatement host)}
    (hr : A.record = some r)
    {err : Router.Slots.Errors (portBatchSpec A contracts ids (shape := shape))}
    (laws : PortBatchLaws A contracts ids native nativeTargets err)
    {link : (portHost A contracts ids native nativeTargets).CycleJoin stage}
    (ports : link.PortExit) (hFamilies : PortFamiliesCheckIncrements A contracts ids native
      nativeTargets ports) :
    (portBytecodeBatch A contracts ids native nativeTargets hr laws).HostsPorts ports
      fun _ _ => True :=
  fun y sigma lambdas z draws data h =>
    ⟨hFamilies ⟨y, sigma, lambdas, z, draws⟩ data fun d c hc =>
      h.2 d c (List.mem_append_right _ hc), trivial⟩

end BinaryJoltQed.Piop.Composition.Full.Schedule
