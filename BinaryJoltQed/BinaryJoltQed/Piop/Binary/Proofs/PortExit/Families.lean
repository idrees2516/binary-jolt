import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Reshaped
import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Providers
import BinaryJoltQed.Piop.Binary.Proofs.PortExit.ScopedFamilies
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.NativeTerms
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Bigint
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LinkMembers
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Address
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LinkWeights
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.ProviderLaws
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LayoutOpens
import BinaryJoltQed.Piop.Bigint.Proofs.Registration
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.CrossingTerms
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.ProviderPadding
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Readers
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.LawfulDraws
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ZicclsmPorts

/-!
# The ported exit with one Keccak family and one Xbigint family

The port reduction closes the host of `memory.bytecode`. Its batch lists the crossing families,
one Keccak partition and one Xbigint flavour, each with its link members. The two last are the
exit's providers. This file proves that this port reduction, built from one memory output,
checks the increment claims (`PortInventory.portChecked_of_keccak_bigint`).
`PortInventory.holds_checked_of_reshaped_ports` composes it with the memory segment.

## How the pieces fit

* `incrementsChecked_of_ports` turns the port reduction's soundness into the increment claims.
* `portProtocol_checked_of_lawful` gives the port reduction's soundness for a true host input.
  Its term premise comes from the bytecode host (`termsAgree_of_bytecode_host`).
* Every family is lawful: the two ported families by `withLinks_contract_lawful`, the crossing
  families by `zicclsmContract_lawful`.
* `cubeSum_keccakProvider` and `cubeSum_bigintProvider` give each provider's true increment.
* `keccakAddressLinks_readFields` and `bigintAddressLinks_readFields` show the link members read
  the honest fields.
* `liveWithin_of_valid` bounds the Xbigint live count by its capacity.

## What remains as a premise

The theorem's docstring lists each premise and what would prove it. In short: each family's
reader laws (`keccakReaders`, `bigintReaders`, which `portChecked_of_read_plans` proves for
Rust's plans), the earlier claims' split and the record claims'
own-terminal laws (`split`, `recordLaws`), the committed records and the router's endpoints
(`keccakCommitted` to `bigintRegistered`), each corner's flags (`corners`), the Xbigint table's
rows (`bigintTable`) and the host's final output check (`finish`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction PFunctor OracleComp Verifier.Transcript
open Router.Slots (Checked Errors bindPair pairErrors)
open BinaryJoltQed.Piop.Ports (PortId KeccakPortRecord BigintPortRecord)
open BinaryJoltQed.Spec.Epoch1 (PlacedHeader)
open Memory.Bytecode (bytecodeNative bytecodeShape NativeConfiguration Occupancy Points
  addedDraws)
open Memory.Bytecode.HostComposition (errors)
open Memory.Read.Epoch1 (Endpoint FamilyReads)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open Reduce.Ports.Epoch1 (Geometry Input PlacedBits Tables)
open Reduce.Ports.Ported (PortedFamily PortedDescriptor PortedGeometry keccakDescriptor
  bigintDescriptor keccakKeyCalls keccakLaneBits keccakRecordBits keccakPortCount bigintLaneBits
  bigintRecordBits bigintPortCount cubeSum_keccakProvider cubeSum_bigintProvider
  termsAgree_of_bytecode_host OwnTerminalLaw EarlyPartition earlyClaims crossingContract
  placedView LinkAddressReads ClassLinkReads keccakAddressLinks bigintAddressLinks)
open Reduce.Ports.Ported.LinkAddressReads (keccakAddressLinks_readFields
  bigintAddressLinks_readFields)
open Reduce.Ports (Vertex)
open Reduce.Ports.Ported (PortedPoints PortedLayouts PortedPlan PointerOf
  AliasesShareLinearParts keccakWords keccakRoutes keccakSelector keccakIncrement bigintWords
  bigintRoutes bigintSelector bigintIncrement pushedWeight ofLayouts_fieldsOpenColumns)
open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord)
open Reduce.Ports.Ported (cubeSum_keccakProvider_of_exclusive KeccakFlagsExclusive cornerPortTable
  cornerTableOf cornerTableOf_fits cornerCapacityOf)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords)
open Reduce.Ports.Ported (LinkedKeccak LinkedBigint)
open BinaryJoltQed.Piop.Ledger.Full (KeccakShape)

namespace PortInventory

variable {O : OracleBundle} {S A : Type}
  {contracts : PortId → PortFamilyContract O S} {ids : List PortId}
  {preceding : List (HostedClaim O)}
  {view : BinaryView O} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  {stage : CycleStage O}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}
  {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- The family of each provider slot when there are two: `first` at `firstSlot`, `second`
elsewhere. -/
private def slotFamily {n : ℕ} (firstSlot : Fin n) (first second : PortedFamily O S) (k : Fin n) :
    PortedFamily O S :=
  if k = firstSlot then first else second

/-- A fact that holds at both slots, each with its own family, holds at every slot. -/
private theorem slotFamily_cases {n : ℕ} {firstSlot secondSlot : Fin n}
    (slots : ∀ k, k = firstSlot ∨ k = secondSlot) (distinct : firstSlot ≠ secondSlot)
    (first second : PortedFamily O S) (P : Fin n → PortedFamily O S → Prop)
    (atFirst : P firstSlot first) (atSecond : P secondSlot second) (k : Fin n) :
    P k (slotFamily firstSlot first second k) := by
  rcases slots k with rfl | rfl
  · simpa [slotFamily] using atFirst
  · simpa [slotFamily, Ne.symm distinct] using atSecond

/-- Every family of the batch is lawful: the two ported families by premise, the crossing
families because each is a straddle family's contract (`zicclsmContract_lawful`). -/
private theorem batch_lawful {sponge : Bool} {flavour : Fin 10} {keccak bigint : PortedFamily O S}
    {geometry : Geometry} {tables : O.Data → Tables geometry} {input : S → Input geometry}
    (keccakNamed : contracts (.keccak sponge) = keccak.contract)
    (bigintNamed : contracts (.bigint flavour) = bigint.contract)
    (keccakLawful : keccak.contract.Lawful) (bigintLawful : bigint.contract.Lawful)
    (crossing : ∀ id ∈ ids, id ≠ .keccak sponge → id ≠ .bigint flavour →
      ∃ family, contracts id = crossingContract geometry family tables input) :
    ∀ id ∈ ids, (contracts id).Lawful := by
  intro id hid
  by_cases hk : id = .keccak sponge
  · subst hk
    rw [keccakNamed]
    exact keccakLawful
  by_cases hb : id = .bigint flavour
  · subst hb
    rw [bigintNamed]
    exact bigintLawful
  obtain ⟨family, named⟩ := crossing id hid hk hb
  rw [named]
  intro statement first data n slice affine index
  exact zicclsmContract_lawful geometry tables family (input statement) first data slice affine
    index

/-- **A port reduction whose two providers are two families checks the increment claims.** This
is `incrementsChecked_of_ports` with the two provider families named, and the port reduction's
soundness from `portProtocol_checked_of_lawful`. -/
private theorem portChecked_of_two_families (inventory : PortInventory O)
    (claims : PortedClaims inventory.providerCount) (data : O.Data) (statement : S)
    {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
    (nativeTargets : Fin shape.claimCount → F128) (first second : PortedFamily O S)
    {firstSlot secondSlot : Fin inventory.providerCount}
    (slots : ∀ k, k = firstSlot ∨ k = secondSlot) (distinct : firstSlot ≠ secondSlot)
    (firstListed : inventory.providerId firstSlot ∈ ids)
    (secondListed : inventory.providerId secondSlot ∈ ids)
    (firstNamed : contracts (inventory.providerId firstSlot) = first.contract)
    (secondNamed : contracts (inventory.providerId secondSlot) = second.contract)
    (firstSent : first.residual statement = claims.increments firstSlot)
    (secondSent : second.residual statement = claims.increments secondSlot)
    (firstTrue : Hosted.cubeSum (first.incrementSummand statement data) =
      (inventory.provider claims.router firstSlot data).incrementPart claims.router.point)
    (secondTrue : Hosted.cubeSum (second.incrementSummand statement data) =
      (inventory.provider claims.router secondSlot data).incrementPart claims.router.point)
    (lawful : ∀ id ∈ ids, (contracts id).Lawful)
    (agree : ∀ draws,
      Hosted.TermsAgree native (membersAt contracts ids preceding statement draws))
    {portPost : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids) → O.Data → Prop}
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      portPost (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement draws)) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (inventory.IncrementsHold claims data) portPost
      (portErrors contracts ids shape (claimShapes preceding)) :=
  incrementsChecked_of_ports inventory claims data statement (slotFamily firstSlot first second)
    (fun k => slotFamily_cases slots distinct first second
      (fun k _ => inventory.providerId k ∈ ids) firstListed secondListed k)
    (fun k => slotFamily_cases slots distinct first second
      (fun k f => contracts (inventory.providerId k) = f.contract) firstNamed secondNamed k)
    (fun k => slotFamily_cases slots distinct first second
      (fun k f => f.residual statement = claims.increments k) firstSent secondSent k)
    (fun k => slotFamily_cases slots distinct first second
      (fun k f => Hosted.cubeSum (f.incrementSummand statement data) =
        (inventory.provider claims.router k data).incrementPart claims.router.point)
      firstTrue secondTrue k)
    (portProtocol_checked_of_lawful contracts ids native preceding nativeTargets statement data
      lawful agree finish)

/-- **A port reduction with a Keccak and an Xbigint family checks the increment claims at one
memory output.** The port reduction closes the bytecode host. Its batch lists the crossing
families over the placed sheets, the Keccak partition `sponge` and the Xbigint flavour
`flavour`, each with its link members. The two last are the exit's providers. If an increment
claim is false, the port reduction passes its checks with its output test true only on a bad
draw.

How to read it. Every value here is the one built from one memory output `a`: the statement,
the bytecode host's points `points`, its batching coefficients `coefficients` and its native
targets `nativeTargets`, the ported points, the contracts and the earlier claims.
`holds_checked_of_reshaped_ports` composes this certificate, taken at each output, with the
memory segment into the whole exit.
Both descriptors read the bit point $r_{\mathrm{bit}}$ of the claims'
router, `claims.router.point`. The Keccak descriptor lowers the flavours of a key's port plan,
`keccakKeyCalls`. The Xbigint descriptor reads the first `live` rows of its table. Each family is
a linked family over its layouts at its scoped degrees (`LinkedKeccak.onScopedLayouts`,
`LinkedBigint.onScopedLayouts`): each member's round degrees are the ones Rust computes from the
scopes of its columns, so the degree laws hold with no premise
(`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish`).

Why each premise is there, and what would discharge each one that remains.
* `frame` to `crossing`: every family other than the two ported ones is a straddle family over
  the placed sheets. This is the shape of the batch, so it stays a premise.
* `portedPoints` to `bigintWeights`: each family's geometry is the layout geometry
  `PortedGeometry.ofLayouts` over its own layouts, indicator columns and plan. Both read the
  points `portedPoints` drawn before the port reduction. The link members keep the router's
  parts of `keccakAddress`, `bigintAddress` and `bigintWeights`.
* `keccakReaders`, `bigintReaders`: on honest fields, each family's readers give every column of
  its record members and every read of its link members. When the plans and link terms are the
  ones Rust builds, `portChecked_of_read_plans` proves both from facts about the public plan
  (`LinkedKeccak.onRouter_readerLaws`, `LinkedBigint.onRouter_readerLaws`).
* `earlyPartitions` to `recordLaws`: the earlier claims are the early Keccak link members of
  `earlyPartitions`, then `recordClaims`, in Rust's host order. Each record claim reads only
  its own outputs. `integerRecord_ownTerminalLaw`, `binaryRecord_ownTerminalLaw` and
  `bigintRecord_ownTerminalLaw` prove it per record claim. The early members need no such law:
  they read the `GroupFlags` block, which is honest in this host.
* `keccakListed` to `bigintNamed`: the batch runs each ported family's linked contract under its
  name. This is the shape of the batch.
* `occupied`: the run has class `flavour` and partition `sponge`, and no other Xbigint class
  or Keccak partition. So these two are the providers (`PortInventory.providerIds_of_two`),
  one slot each (`PortInventory.slots_of_two`). This is the shape of the run.
* `keccakMemberClaims`, `bigintMemberClaims`: the earlier stages' claims that each family's
  member targets read. The residual is not among them. Each layout geometry takes as its
  residual the increment claim that the port exit sends for the family
  (`PortInventory.layoutClaims`). Rust reads it from the port prefix's delta
  (`batch/pipeline.rs::PortBatchInputs::new`). So each residual is its slot's increment claim
  (`PortInventory.layoutClaims_residual`).
* `keccakCommitted`, `bigintCommitted`: the inventory commits each family's records. For
  Xbigint these are the first `live` rows of the table. The record check would prove them.
* `keccakRegistered`, `bigintRegistered`: each descriptor's endpoints are the router's. A lemma
  that the port statement carries the router's endpoints would prove them.
* `entries`, `corner`, `keccakTable`, `keccakCapacityOf`: the Keccak records are the table of
  partition `sponge` in the Keccak link's corners, padding rows included (`cornerTableOf`).
  The capacity is that corner's admitted capacity, so the table fits it
  (`cornerTableOf_fits`).
* `corners`: every row of each corner's table sets at most one flag. A padding row sets none
  and may hold any words, so the theorem does not ask for exactly one flag
  (`cubeSum_keccakProvider_of_exclusive`). The link's `GroupFlags` check gives this premise
  off a bad draw (`keccakCorner_flagsExclusive_of_groupFlags`). That check runs in an earlier
  stage, so its acceptance is not in this theorem.
* `bigintCounts`, `entriesValid`, `bigintTable`: the capacity and the live count are those of
  valid record entries, so the capacity holds the live records (`liveWithin_of_valid`). The
  table has a row for each live record. Missing for `bigintTable`: the committed table has
  `bigintCapacity` rows. With `liveWithin_of_valid` that would prove it. No definition on this
  head fixes a class table's row count: `PortedTables.ofCorners` takes the class tables as
  parameters.
* `finish`: the host's final output check, as in `portProtocol_checked_of_lawful`. It says:
  when no port terminal defers and `portPost` accepts, the host output is true. That is, the
  native values are the bytecode native part's values at the native point, each member's
  outputs are its true outputs at its point, and the residual is the deferred member's term
  (`Hosted.hostOutputLanguage`). It holds trivially when `portPost` is that language. In Rust
  the host's output claims pass to `reduce.cycles` and then to the opening
  (`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream`). Their
  soundness would give it. No theorem on this head composes the bytecode host's output with
  those stages; `Reduce.Cycles.output_iff` covers only the cycle reduction's own host.

`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem portChecked_of_keccak_bigint (inventory : PortInventory O)
    (claims : PortedClaims inventory.providerCount) (data : O.Data) (statement : S)
    {admitted : Verifier.Admitted} (trace : O.Data → BitTable admitted)
    (nativeConfig : NativeConfiguration admitted) (occupancy : Occupancy)
    (points : Points admitted)
    (coefficients : Fin (17 + addedDraws nativeConfig occupancy) → F128)
    (nativeTargets : Fin (bytecodeShape admitted).claimCount → F128)
    (frame : PlacedHeader) (bits : O.Data → PlacedBits frame)
    (input : S → Input (Geometry.ofPlaced frame))
    (sponge : Bool) (keccakCapacity : ℕ)
    (keccakRecords : O.Data → List KeccakPortRecord) (keccakEndpoints : S → List Endpoint)
    (flavour : Fin 10) (bigintCapacity live : ℕ)
    (bigintRecords : O.Data → List (BigintPortRecord flavour))
    (bigintEndpoints : S → List Endpoint)
    (crossing : ∀ id ∈ ids, id ≠ .keccak sponge → id ≠ .bigint flavour →
      ∃ family, contracts id = crossingContract _ family (placedView frame bits) input)
    (portedPoints : PortedPoints)
    (keccakLayouts : PortedLayouts (keccakPortCount sponge))
    (keccakIndicator :
      O.Data → PointerOf → ℕ → Vertex (keccakRecordBits keccakCapacity) → ℕ → F128)
    (keccakPlan : PortedPlan (keccakRecordBits keccakCapacity) 2 (keccakPortCount sponge))
    (keccakPointBits : ℕ) (keccakMemberClaims : Reduce.Ports.Ported.PortedClaims S)
    (keccakAddress : LinkAddressReads O S (keccakRecordBits keccakCapacity))
    (keccakReaders : (LinkedKeccak.onScopedLayouts keccakKeyCalls keccakCapacity keccakRecords
      claims.router.point keccakEndpoints keccakLayouts portedPoints keccakIndicator keccakPlan
      keccakPointBits (inventory.layoutClaims claims (.keccak sponge) keccakMemberClaims)
      keccakAddress).ReaderLaws)
    (bigintLayouts : PortedLayouts (bigintPortCount flavour))
    (bigintIndicator :
      O.Data → PointerOf → ℕ → Vertex (bigintRecordBits bigintCapacity) → ℕ → F128)
    (bigintPlan : PortedPlan (bigintRecordBits bigintCapacity) 1 (bigintPortCount flavour))
    (bigintPointBits : ℕ) (bigintMemberClaims : Reduce.Ports.Ported.PortedClaims S)
    (bigintAddress : LinkAddressReads O S (bigintRecordBits bigintCapacity))
    (bigintWeights : ClassLinkReads O S (bigintRecordBits bigintCapacity))
    (bigintReaders : (LinkedBigint.onScopedLayouts bigintCapacity live bigintRecords
      claims.router.point bigintEndpoints bigintLayouts portedPoints bigintIndicator bigintPlan
      bigintPointBits (inventory.layoutClaims claims (.bigint flavour) bigintMemberClaims)
      bigintAddress bigintWeights).ReaderLaws)
    (earlyPartitions : List (EarlyPartition O)) (recordClaims : List (HostedClaim O))
    (split : preceding = earlyClaims earlyPartitions ++ recordClaims)
    (recordLaws : ∀ c ∈ recordClaims, OwnTerminalLaw c)
    (keccakListed : PortId.keccak sponge ∈ ids) (bigintListed : PortId.bigint flavour ∈ ids)
    (keccakNamed : contracts (.keccak sponge) = (LinkedKeccak.onScopedLayouts keccakKeyCalls
      keccakCapacity keccakRecords claims.router.point keccakEndpoints keccakLayouts portedPoints
      keccakIndicator keccakPlan keccakPointBits
      (inventory.layoutClaims claims (.keccak sponge) keccakMemberClaims) keccakAddress).contract)
    (bigintNamed : contracts (.bigint flavour) = (LinkedBigint.onScopedLayouts bigintCapacity
      live bigintRecords claims.router.point bigintEndpoints bigintLayouts portedPoints
      bigintIndicator bigintPlan bigintPointBits
      (inventory.layoutClaims claims (.bigint flavour) bigintMemberClaims) bigintAddress
      bigintWeights).contract)
    (occupied : ∀ id : PortId, id.straddle? = none →
      (inventory.present id = true ↔ id = .bigint flavour ∨ id = .keccak sponge))
    (keccakCommitted : inventory.records (.keccak sponge) data =
      (keccakRecords data).map fun record => CommittedRecord.ofPort (.keccak sponge record))
    (bigintCommitted : inventory.records (.bigint flavour) data =
      ((bigintRecords data).take live).map fun record =>
        CommittedRecord.ofPort (.bigint flavour record))
    (keccakRegistered :
      keccakEndpoints statement = claims.router.endpoints (.keccak sponge))
    (bigintRegistered :
      bigintEndpoints statement = claims.router.endpoints (.bigint flavour))
    (entries : Full.Epoch1.RecordEntries) {keccakShape : KeccakShape}
    (corner : O.Data → CornerRecords keccakShape entries)
    (keccakTable : keccakRecords = fun data => cornerTableOf (corner data) sponge)
    (keccakCapacityOf : keccakCapacity = cornerCapacityOf keccakShape entries sponge)
    (corners : ∀ c, ∀ record ∈ cornerPortTable (corner data) c, KeccakFlagsExclusive record)
    (bigintCounts : bigintCapacity = Bigint.capacitiesOf entries flavour ∧
      live = Bigint.livesOf entries flavour)
    (entriesValid : entries.valid = true) (bigintTable : live ≤ (bigintRecords data).length)
    {portPost : PortOutput contracts ids ×
      Hosted.HostOutput (bytecodeShape admitted)
        (claimShapes preceding ++ portShapes contracts ids) → O.Data → Prop}
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      portPost (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage
        (bytecodeNative (bundle := O) trace nativeConfig occupancy points coefficients)
        (membersAt contracts ids preceding statement draws)) :
    Checked (portProtocol contracts ids
        (bytecodeNative (bundle := O) trace nativeConfig occupancy points coefficients)
        preceding nativeTargets statement) data (inventory.IncrementsHold claims data) portPost
      (portErrors contracts ids (bytecodeShape admitted) (claimShapes preceding)) := by
  let keccakPort := LinkedKeccak.onScopedLayouts keccakKeyCalls keccakCapacity keccakRecords
    claims.router.point keccakEndpoints keccakLayouts portedPoints keccakIndicator keccakPlan
    keccakPointBits (inventory.layoutClaims claims (.keccak sponge) keccakMemberClaims)
    keccakAddress
  let bigintPort := LinkedBigint.onScopedLayouts bigintCapacity live bigintRecords
    claims.router.point bigintEndpoints bigintLayouts portedPoints bigintIndicator bigintPlan
    bigintPointBits (inventory.layoutClaims claims (.bigint flavour) bigintMemberClaims)
    bigintAddress bigintWeights
  obtain ⟨keccakSlot, bigintSlot, slots, keccakId, bigintId⟩ :=
    inventory.slots_of_two (inventory.providerIds_of_two sponge flavour occupied)
  have distinct : keccakSlot ≠ bigintSlot := by
    intro same
    subst same
    have clash := keccakId.symm.trans bigintId
    cases clash
  refine portChecked_of_two_families inventory claims data statement
    (bytecodeNative (bundle := O) trace nativeConfig occupancy points coefficients)
    nativeTargets
    ((PortedFamily.ofDescriptor _ keccakPort.laws).withLinks
      (keccakAddressLinks keccakPort.address))
    ((PortedFamily.ofDescriptor _ bigintPort.laws).withLinks
      (bigintAddressLinks bigintPort.address bigintPort.weights))
    slots distinct (by rw [keccakId]; exact keccakListed) (by rw [bigintId]; exact bigintListed)
    (by rw [keccakId]; exact keccakNamed)
    (by rw [bigintId]; exact bigintNamed)
    (inventory.layoutClaims_residual claims keccakId keccakMemberClaims statement)
    (inventory.layoutClaims_residual claims bigintId bigintMemberClaims statement) ?_ ?_
    (batch_lawful keccakNamed bigintNamed
      (PortedDescriptor.withLinks_contract_lawful keccakPort.laws _)
      (PortedDescriptor.withLinks_contract_lawful bigintPort.laws _) crossing)
    (fun draws => termsAgree_of_bytecode_host contracts ids trace nativeConfig occupancy
      points coefficients preceding statement keccakPort keccakReaders keccakNamed
      bigintPort bigintReaders bigintNamed frame bits input crossing earlyPartitions recordClaims
      split recordLaws draws) finish
  · have keccakFits : (keccakRecords data).length ≤ keccakCapacity := by
      subst keccakTable keccakCapacityOf
      exact cornerTableOf_fits (corner data) sponge
    have keccakExclusive : ∀ record ∈ keccakRecords data, KeccakFlagsExclusive record := by
      subst keccakTable
      exact Reduce.Ports.Ported.PortedTables.ofCorners_exclusive (O := O) corner (fun _ _ => [])
        (fun _ => 0) data corners sponge
    exact cubeSum_keccakProvider_of_exclusive inventory claims.router keccakSlot sponge
      keccakCapacity keccakRecords keccakEndpoints _ data statement keccakPort.laws keccakId
      keccakCommitted keccakRegistered keccakFits keccakExclusive
  · have bigintFits : live ≤ bigintCapacity := by
      rw [bigintCounts.1, bigintCounts.2]
      exact Bigint.liveWithin_of_valid entriesValid flavour
    exact cubeSum_bigintProvider inventory claims.router bigintSlot flavour bigintCapacity live
      bigintRecords bigintEndpoints _ data statement bigintPort.laws bigintId
      bigintCommitted bigintRegistered bigintFits bigintTable

end PortInventory

end BinaryJoltQed.Piop.Binary
