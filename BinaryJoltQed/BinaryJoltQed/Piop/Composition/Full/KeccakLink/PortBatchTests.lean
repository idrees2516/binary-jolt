import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PortBatchLaws
import BinaryJoltQed.Piop.Composition.Full.KeccakLink.OneHotDraws
import BinaryJoltQed.Piop.Keccak.Stages.GroupFlagsChain

/-!
# The port batch tests each hosted claim, and the Keccak early members among them

The Keccak link checks its `OneHot` and `GroupFlags` members inside the bytecode reduction. Rust
hosts them as early inputs of the port batch, before the add-on and port claims
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:187-196`), each with target
zero. The scheduled port batch `portBatchScript` is round-by-round sound from inputs whose hosted
claims are all true (`portBatchScript_checked`). So it tests each claim it hosts: its run is sound
from the claim that the claim's target is the sum of its summand.

This file proves that test for every earlier claim of the batch, and reduces the two named
premises of the Keccak link, `PortBatchTestsOneHot` and `Stages.PortBatchTestsGroupFlags`, to
it.

## Main statements

* `AddonClaims.mem_preceding_of_xkeccak`: a claim of the Xkeccak add-on is an earlier claim of
  the batch.
* `portBatchScript_tests`: the batch is sound from the truth of any one earlier claim.
* `checked_of_hostedClaim`: a run that tests every hosted claim is sound from a zero sum when a
  hosted claim has target zero and that sum.
* `portBatchTestsOneHot_of_hosted`, `portBatchTestsGroupFlags_of_hosted`: the two premises from
  the test and a hosted member with target zero and the member's sum.

## Where they are discharged

`XkeccakClaims.lean` takes the add-on claims of the shape's parts, whose Xkeccak claims are the
partitions' early members
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:215-269`), and the run
after the block to be the address, steps that keep the data, then `portBatchScript`
(`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records`,
`:250-253`). There `afterBlock_testsOneHot` and `afterBlock_testsGroupFlags` give both premises.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost)
open BinaryJoltQed.Piop.Hosted (NativeShape NativePart)
open BinaryJoltQed.Piop.Reduce.Ports (HostedClaim)
open BinaryJoltQed.Piop.Reduce.Ports.General (PortFamilyContract membersAt BatchLawful)
open BinaryJoltQed.Piop.Router.Slots (Checked Errors)
open BinaryJoltQed.Piop.Ports (PortId)

section Batch

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool} {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}
  (A : AddonClaims (O := O) cfg (BytecodeStatement host))
  (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId)
  {shape : NativeShape} (native : BytecodeStatement host → NativePart O shape)
  (nativeTargets : BytecodeStatement host → Fin shape.claimCount → F128)

/-- **A claim of the Xkeccak add-on is an earlier claim of the batch.** -/
theorem AddonClaims.mem_preceding_of_xkeccak {st : BytecodeStatement host} {c : HostedClaim O}
    (mem : c ∈ A.memberOf st .xkeccak) : c ∈ A.preceding st :=
  List.mem_flatMap.mpr ⟨.xkeccak, List.mem_cons_self, mem⟩

/-- **The port batch tests each earlier claim.** The batch at `st` is sound from the claim that
an earlier claim's target is the sum of its summand over the Boolean cube, to its true output,
at its own errors. The premises are those of `portBatchScript_checked`. -/
theorem portBatchScript_tests
    (lawful : ∀ st d, BatchLawful contracts ids st (A.preceding st).length d)
    (agree : ∀ st draws,
      Hosted.TermsAgree (native st) (membersAt contracts ids (A.preceding st) st draws))
    (st : BytecodeStatement host) (d : O.Data) {c : HostedClaim O} (mem : c ∈ A.preceding st) :
    Checked (portBatchScript A contracts ids native nativeTargets st) d
      (c.target = Hosted.cubeSum (c.member.summand d))
      (fun b e => (b, e) ∈ portBatchOutput A contracts ids native)
      (portBatchError A contracts ids (shape := shape)) :=
  (portBatchScript_checked A contracts ids native nativeTargets lawful agree st d).weaken
    (fun input => input.2 (fun _ => 0) c (List.mem_append_left _ mem)) fun _ _ h => h

end Batch

end BinaryJoltQed.Piop.Composition.Full.Schedule

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Interaction
open Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Router.Slots (Checked Errors)
open BinaryJoltQed.Piop.Ports (KeccakPortRecord)

variable {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- **A test of a hosted claim with target zero tests its sum.** Suppose a run is sound from the
truth of each claim in `hosted`, and some claim in `hosted` has target zero and sum `x` over the
committed data `d`. Then the run is sound from `x = 0`. -/
theorem checked_of_hostedClaim {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop} {err : Errors p} {hosted : List (HostedClaim O)} {x : F128}
    (tests : ∀ c ∈ hosted, Checked s d (c.target = Hosted.cubeSum (c.member.summand d)) post err)
    (hosts : ∃ c ∈ hosted, c.target = 0 ∧ Hosted.cubeSum (c.member.summand d) = x) :
    Checked s d (x = 0) post err := by
  obtain ⟨c, mem, zero, sum⟩ := hosts
  exact (tests c mem).weaken (fun h => by rw [← sum, ← h, zero]) fun _ _ h => h

/-- **The `OneHot` test from the batch's test.** Suppose that after each link block `values`
the rest tests every claim of `hosted values`, as `portBatchScript_tests` gives for the batch,
and that one of them has target zero and the `OneHot` sum. Then `PortBatchTestsOneHot` holds. -/
theorem portBatchTestsOneHot_of_hosted {n : ℕ} {sum : (Fin n → F128) → F128}
    {rest : (Fin n → F128) → Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop} {err : Errors (OracleProtocolSpec.challenge (Fin n → F128) p)}
    (hosted : (Fin n → F128) → List (HostedClaim O))
    (tests : ∀ values, ∀ c ∈ hosted values, Checked (rest values) d
      (c.target = Hosted.cubeSum (c.member.summand d)) post (errChild oracleRoles err values))
    (hosts : ∀ values, ∃ c ∈ hosted values,
      c.target = 0 ∧ Hosted.cubeSum (c.member.summand d) = sum values) :
    PortBatchTestsOneHot sum rest d post err :=
  fun values => checked_of_hostedClaim (tests values) (hosts values)

/-- **The `GroupFlags` test from the batch's test.** As `portBatchTestsOneHot_of_hosted`, with
the group-flags sum at prefix coefficient `values i` and record point `r`. -/
theorem portBatchTestsGroupFlags_of_hosted (records : List KeccakPortRecord) (m : ℕ)
    (r : Fin m → F128) {n : ℕ} (i : Fin n)
    {rest : (Fin n → F128) → Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop} {err : Errors (OracleProtocolSpec.challenge (Fin n → F128) p)}
    (hosted : (Fin n → F128) → List (HostedClaim O))
    (tests : ∀ values, ∀ c ∈ hosted values, Checked (rest values) d
      (c.target = Hosted.cubeSum (c.member.summand d)) post (errChild oracleRoles err values))
    (hosts : ∀ values, ∃ c ∈ hosted values, c.target = 0 ∧
      Hosted.cubeSum (c.member.summand d) = keccakGroupFlagsSum records m (values i) r) :
    Keccak.Stages.PortBatchTestsGroupFlags records m r i rest d post err :=
  fun values => checked_of_hostedClaim (tests values) (hosts values)

end BinaryJoltQed.Piop.Reduce.Ports.Ported
