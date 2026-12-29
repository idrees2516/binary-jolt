import BinaryJoltQed.Piop.Composition.Full.KeccakLink.PortBatchTests
import BinaryJoltQed.Piop.Composition.Full.KeccakLink.MemberSum
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ShapeAddons

/-!
# The Xkeccak claims of the port batch, and the run after a Keccak link block

Rust registers, for each occupied Keccak partition, five early members of the bytecode
reduction: `LinkWeights`, `LinkCount`, `LinkTable`, `OneHot` and `GroupFlags`. The last two
have target zero (`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:240-269`,
in `members`;
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortLinkDraw::input_terms`,
`:65-66`). The library models that list as `earlyClaims` of the partitions. So the Xkeccak add-on's
claims of the batch are `earlyClaims` of its partitions, and this file proves that each partition's
`OneHot` and `GroupFlags` members are among them, at target zero.

After a partition's link block draw, the prover sends the address
(`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records`,
`:250-253`). The batch does not follow at once: the other partitions' draws and the steps before the
batch come between
(`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records`,
`:248`, the loop over partitions;
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:142-206`). With both
partitions occupied, the second partition's block draw lies between the first partition's address
and the batch. So `afterBlock` is the address, any steps that keep the committed data, then
`portBatchScript`. That run tests both members, with no premise on the members' sums.

## Main definitions

* `afterBlock`: the address, the steps between, then the port batch.

## Main statements

* `earlyClaims_hosts_oneHot`, `earlyClaims_hosts_groupFlags`: the two members are hosted at
  target zero, with the sums `EarlyPartition.oneHotSum` and `keccakGroupFlagsSum`.
* `AddonClaims.memberOf_xkeccak`: no record member sits among the Xkeccak claims.
* `afterBlock_testsOneHot`, `afterBlock_testsGroupFlags`: the run after the block gives
  `PortBatchTestsOneHot` and `Keccak.Stages.PortBatchTestsGroupFlags` for the add-on claims of the
  shape's parts (`addonParts`), when the Xkeccak part's partitions at each statement the run may
  reach include the one built from the block.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Interaction
open Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords)
open BinaryJoltQed.Piop.Ledger.Full (KeccakShape)

variable {O : OracleBundle}

/-- **The members of each partition are among the early claims**, at some first host index. -/
theorem exists_claims_subset_earlyClaimsFrom {P : EarlyPartition O} :
    ∀ {ps : List (EarlyPartition O)} (start : ℕ), P ∈ ps →
      ∃ k, P.claims k ⊆ earlyClaimsFrom start ps
  | [], _, mem => absurd mem List.not_mem_nil
  | Q :: rest, start, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨start, List.subset_append_left _ _⟩
    · obtain ⟨k, sub⟩ := exists_claims_subset_earlyClaimsFrom (start + 5) mem
      exact ⟨k, fun _ h => List.mem_append_right _ (sub h)⟩

/-- **A partition's `OneHot` member is hosted at target zero.** Its sum over the record cube is
`EarlyPartition.oneHotSum`.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:240-264` (`OneHot`) -/
theorem earlyClaims_hosts_oneHot {P : EarlyPartition O} {ps : List (EarlyPartition O)}
    (mem : P ∈ ps) (d : O.Data) :
    ∃ c ∈ earlyClaims ps, c.target = 0 ∧
      Hosted.cubeSum (c.member.summand d) = P.oneHotSum d := by
  obtain ⟨k, sub⟩ := exists_claims_subset_earlyClaimsFrom 0 mem
  exact ⟨_, sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))), rfl, rfl⟩

/-- **A partition's `GroupFlags` member is hosted at target zero.** When the partition's flag
columns are the flag bits of corner `c` (`Binary.FlagColumnsMatch`), its sum over the record
cube is the corner's group-flags sum.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:266-269`
(`GroupFlags`) -/
theorem earlyClaims_hosts_groupFlags {P : EarlyPartition O} {ps : List (EarlyPartition O)}
    (mem : P ∈ ps) {keccak : KeccakShape}
    {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}
    {corner : O.Data → CornerRecords keccak entries} {c : Fin keccak.partitions.length}
    (matched : Binary.FlagColumnsMatch P corner c) (d : O.Data) :
    ∃ x ∈ earlyClaims ps, x.target = 0 ∧ Hosted.cubeSum (x.member.summand d) =
      keccakGroupFlagsSum (cornerPortTable (corner d) c) P.recordBits P.prefixCoefficient
        P.linkPoint := by
  obtain ⟨k, sub⟩ := exists_claims_subset_earlyClaimsFrom 0 mem
  exact ⟨_, sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))), rfl, Binary.cubeSum_groupFlagsClaim matched d⟩

end BinaryJoltQed.Piop.Reduce.Ports.Ported

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open scoped ENNReal
open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost)
open BinaryJoltQed.Piop.Hosted (NativeShape NativePart)
open BinaryJoltQed.Piop.Reduce.Ports (HostedClaim)
open BinaryJoltQed.Piop.Reduce.Ports.General (PortFamilyContract membersAt BatchLawful)
open BinaryJoltQed.Piop.Reduce.Ports.Ported (EarlyPartition earlyClaims keccakGroupFlagsSum
  cornerPortTable PortBatchTestsOneHot checked_of_hostedClaim earlyClaims_hosts_oneHot
  earlyClaims_hosts_groupFlags)
open BinaryJoltQed.Piop.Router.Slots (Checked Errors)
open BinaryJoltQed.Piop.Ports (PortId KeccakPortRecord)

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool} {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}
  (A : AddonClaims (O := O) cfg (BytecodeStatement host))
  (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId)
  {shape : NativeShape} (native : BytecodeStatement host → NativePart O shape)
  (nativeTargets : BytecodeStatement host → Fin shape.claimCount → F128)

/-- **No record member sits among the Xkeccak claims.** The record member belongs to a binary
product add-on, Zbc or Xgf128, so the Xkeccak claims are `A.claims st .xkeccak`. Rust's
member order is
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Group::records` -/
theorem AddonClaims.memberOf_xkeccak (st : BytecodeStatement host) :
    A.memberOf st .xkeccak = A.claims st .xkeccak := by
  unfold AddonClaims.memberOf
  split
  · next r _ =>
    have ne : Addon.xkeccak ≠ r.product := by
      rcases r.binary with h | h <;> rw [h] <;> decide
    simp only [ne, ↓reduceIte]
  · rfl

/-- **A claim registered for Xkeccak is tested by the batch**, from the truth of that claim. -/
theorem portBatchScript_tests_xkeccak
    (lawful : ∀ st d, BatchLawful contracts ids st (A.preceding st).length d)
    (agree : ∀ st draws,
      Hosted.TermsAgree (native st) (membersAt contracts ids (A.preceding st) st draws))
    (st : BytecodeStatement host) (d : O.Data) {c : HostedClaim O}
    (mem : c ∈ A.claims st .xkeccak) :
    Checked (portBatchScript A contracts ids native nativeTargets st) d
      (c.target = Hosted.cubeSum (c.member.summand d))
      (fun b e => (b, e) ∈ portBatchOutput A contracts ids native)
      (portBatchError A contracts ids (shape := shape)) :=
  portBatchScript_tests A contracts ids native nativeTargets lawful agree st d
    (A.mem_preceding_of_xkeccak (by rw [A.memberOf_xkeccak]; exact mem))

/-- **The protocol after a Keccak link block**: the address, the steps between, then the batch. -/
abbrev afterBlockSpec (q : OracleProtocolSpec) : OracleProtocolSpec :=
  OracleProtocolSpec.message F128 fun _ =>
    FreeM.append q fun _ => portBatchSpec A contracts ids (shape := shape)

/-- **The run after a Keccak link block.** The prover sends the partition's address (`address`
gives the honest one), the steps `between` run, and the port batch runs at the statement
`st values x b` that the block `values`, the address `x` and the output `b` of the steps give.

How to read it: `between` stands for the other partitions' link draws and the steps before the
batch, which no module writes as one script. The theorems below need only that they keep the
committed data.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records`,
`:250-253` (the address), `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`:185-206` (the batch's inputs) -/
def afterBlock {n : ℕ} {B : Type} {q : OracleProtocolSpec}
    (address : (Fin n → F128) → Unit → O.Data → OracleComp unifSpec ((_ : F128) × Unit))
    (between : (Fin n → F128) → F128 → Choreo .oracle (.base O) O Unit Unit B q)
    (st : (Fin n → F128) → F128 → B → BytecodeStatement host) (values : Fin n → F128) :
    Choreo .oracle (.base O) O Unit Unit (PortBatchOutput A contracts ids (shape := shape))
      (afterBlockSpec A contracts ids (shape := shape) q) :=
  .send F128 (address values) fun x =>
    (between values x).bind fun b => portBatchScript A contracts ids native nativeTargets
      (st values x b)

/-- A run keeps a false state false: whatever the script, the state is its own output test. -/
theorem checked_keepsState {M : OracleBundle} {X : Type} {q : OracleProtocolSpec}
    [Choreo.HasUniformChallenges q] (s : Choreo .oracle (.base O) M Unit Unit X q) (d : O.Data)
    (state : Prop) (err : Errors q) : Checked s d state (fun _ _ => state) err := by
  by_cases hs : state
  · exact Checked.of_holds hs
  · exact Checked.impossible fun _ h => hs h

variable {n : ℕ} {B : Type} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
  {address : (Fin n → F128) → Unit → O.Data → OracleComp unifSpec ((_ : F128) × Unit)}
  {between : (Fin n → F128) → F128 → Choreo .oracle (.base O) O Unit Unit B q}
  {st : (Fin n → F128) → F128 → B → BytecodeStatement host}

/-- **The run after the block tests a sum hosted for Xkeccak.** Suppose every statement the run
may reach hosts, among its Xkeccak claims, a claim with target zero whose sum over the committed
data is `sum`. Then the run after the block is sound from `sum = 0`. The errors are those of the
steps between, then the batch's.

Why each premise is there. `keeps`: the steps between keep the committed data, so the batch reads
the data the claim is about. `split`: below the address the error is that of the steps between,
then the batch's. `hosts`: the claim may sit at another index at each statement, since the
partitions before it may differ. -/
theorem afterBlock_tests
    (lawful : ∀ st d, BatchLawful contracts ids st (A.preceding st).length d)
    (agree : ∀ st draws,
      Hosted.TermsAgree (native st) (membersAt contracts ids (A.preceding st) st draws))
    {d : O.Data} (keeps : ∀ values x tr, ((between values x).eval d tr).2.2 = d)
    {err : Errors (OracleProtocolSpec.challenge (Fin n → F128)
      (afterBlockSpec A contracts ids (shape := shape) q))}
    {betweenErr : (Fin n → F128) → F128 → Errors q}
    (split : ∀ values x, errChild oracleRoles (errChild oracleRoles err values) x =
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles q
        (fun _ => portBatchSpec A contracts ids (shape := shape)) (betweenErr values x)
        fun _ => portBatchError A contracts ids (shape := shape))
    (values : Fin n → F128) {sum : F128}
    (hosts : ∀ x b, ∃ c ∈ A.claims (st values x b) .xkeccak,
      c.target = 0 ∧ Hosted.cubeSum (c.member.summand d) = sum) :
    Checked (afterBlock A contracts ids native nativeTargets address between st values) d
      (sum = 0) (fun b e => (b, e) ∈ portBatchOutput A contracts ids native)
      (errChild oracleRoles err values) :=
  Checked.message fun x => by
    rw [split]
    exact Checked.bind_of_keeps (checked_keepsState _ d _ _) (keeps values x) fun b =>
      checked_of_hostedClaim (fun _ mem => portBatchScript_tests_xkeccak A contracts ids native
        nativeTargets lawful agree _ d mem) (hosts x b)

section Parts

variable {reserved : Option Ledger.BridgePlan} {gf cl : Option Ledger.Epoch1.ProductShape}
  {mt : MTableMember O (BytecodeStatement host) reserved}
  {pr : SecondProductMember O (BytecodeStatement host) gf cl}
  {k : XkeccakPart O (BytecodeStatement host)}
  {off : ∀ a, a.enabled cfg = false → (addonParts mt pr k a).shapes = []}
  {record : Option (RecordSlot (O := O) cfg (BytecodeStatement host))}

/-- The add-on claims of the shape's parts, with the Xkeccak part `k`. -/
local notation "Ak" => AddonClaims.ofParts (addonParts mt pr k) off record

/-- **The `OneHot` test from the run after the block.** The add-on claims are those of the
shape's parts, so the Xkeccak claims at each statement are `earlyClaims` of the Xkeccak part's
partitions there. Let every statement the run may reach list `P values`, the partition built from
the block `values`, among them (`built`). Then the run after the block tests that partition's
`OneHot` sum. This is `PortBatchTestsOneHot`, with no premise on the sum.

Why `built` is there: the statements `st` are parameters of the run, so nothing else ties their
partitions to the block.

`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::EarlyMembers::push`, `:65`
(`early_members`), `crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:240-264`
(`OneHot`) -/
theorem afterBlock_testsOneHot
    (lawful : ∀ st d, BatchLawful contracts ids st ((Ak).preceding st).length d)
    (agree : ∀ st draws,
      Hosted.TermsAgree (native st) (membersAt contracts ids ((Ak).preceding st) st draws))
    {d : O.Data} (keeps : ∀ values x tr, ((between values x).eval d tr).2.2 = d)
    {err : Errors (OracleProtocolSpec.challenge (Fin n → F128)
      (afterBlockSpec Ak contracts ids (shape := shape) q))}
    {betweenErr : (Fin n → F128) → F128 → Errors q}
    (split : ∀ values x, errChild oracleRoles (errChild oracleRoles err values) x =
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles q
        (fun _ => portBatchSpec Ak contracts ids (shape := shape)) (betweenErr values x)
        fun _ => portBatchError Ak contracts ids (shape := shape))
    (P : (Fin n → F128) → EarlyPartition O)
    (built : ∀ values x b, P values ∈ k.partitions (st values x b)) :
    PortBatchTestsOneHot (fun values => (P values).oneHotSum d)
      (afterBlock Ak contracts ids native nativeTargets address between st) d
      (fun b e => (b, e) ∈ portBatchOutput Ak contracts ids native) err := fun values =>
  afterBlock_tests Ak contracts ids native nativeTargets lawful agree keeps split values
    fun x b => earlyClaims_hosts_oneHot (built values x b) d

/-- **The `GroupFlags` test from the run after the block.** As `afterBlock_testsOneHot`, for the
`GroupFlags` member of `P values`, whose flag columns are corner `c`'s flag bits.

Why `sums` is there: the partition's prefix coefficient is the block's entry `values i`, its
record point is `r` and the records are corner `c`'s committed table, so its group-flags sum is
the one that `Keccak.Stages.PortBatchTestsGroupFlags` names.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:266-269` (`GroupFlags`)
-/
theorem afterBlock_testsGroupFlags
    (lawful : ∀ st d, BatchLawful contracts ids st ((Ak).preceding st).length d)
    (agree : ∀ st draws,
      Hosted.TermsAgree (native st) (membersAt contracts ids ((Ak).preceding st) st draws))
    {d : O.Data} (keeps : ∀ values x tr, ((between values x).eval d tr).2.2 = d)
    {err : Errors (OracleProtocolSpec.challenge (Fin n → F128)
      (afterBlockSpec Ak contracts ids (shape := shape) q))}
    {betweenErr : (Fin n → F128) → F128 → Errors q}
    (split : ∀ values x, errChild oracleRoles (errChild oracleRoles err values) x =
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles q
        (fun _ => portBatchSpec Ak contracts ids (shape := shape)) (betweenErr values x)
        fun _ => portBatchError Ak contracts ids (shape := shape))
    (P : (Fin n → F128) → EarlyPartition O)
    (built : ∀ values x b, P values ∈ k.partitions (st values x b))
    {keccak : Ledger.Full.KeccakShape} {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}
    {corner : O.Data → Keccak.Link.CornerRecords keccak entries}
    {c : Fin keccak.partitions.length}
    (matched : ∀ values, Binary.FlagColumnsMatch (P values) corner c)
    (records : List KeccakPortRecord) (m : ℕ) (r : Fin m → F128) (i : Fin n)
    (sums : ∀ values, keccakGroupFlagsSum (cornerPortTable (corner d) c) (P values).recordBits
      (P values).prefixCoefficient (P values).linkPoint =
        keccakGroupFlagsSum records m (values i) r) :
    Keccak.Stages.PortBatchTestsGroupFlags records m r i
      (afterBlock Ak contracts ids native nativeTargets address between st) d
      (fun b e => (b, e) ∈ portBatchOutput Ak contracts ids native) err := fun values =>
  afterBlock_tests Ak contracts ids native nativeTargets lawful agree keeps split values
    fun x b => by
      rw [← sums values]
      exact earlyClaims_hosts_groupFlags (built values x b) (matched values) d

end Parts

end BinaryJoltQed.Piop.Composition.Full.Schedule
