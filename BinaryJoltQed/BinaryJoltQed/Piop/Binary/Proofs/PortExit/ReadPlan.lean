import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Families
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.PlannedReaders

/-!
# The two-family port exit with plans built from read plans

Rust builds each family's endpoint plan from one read plan (`ReadPlan::new`). Lean mirrors that
construction as `PortedPlan.ofReadPlan`. The router fixes each family's link terms: a Keccak
partition's are its lowering's active pairs under their flags (`flagLinkTerms`), an Xbigint
class's are its used registers under the live tile (`classLinkTerms`). This file states the
two-family port exit for plans and link members of that form. It proves the reader laws of both
families from facts about the public plan.

## Main statements

* `keccakRoutes_words_pos`, `bigintRoutes_words_pos`: a routed port has words.
* `keccakKey_lowersWrites`: a Keccak partition with both flavours called writes.
* `PortInventory.portChecked_of_read_plans`: the exit of `portChecked_of_keccak_bigint`,
  with the Keccak plan built from flag selectors and the Xbigint plan from the live tile.

## What the read plans and the router discharge

* `keccakReaders`: `LinkedKeccak.onRouter_readerLaws`.
* `bigintReaders`: `LinkedBigint.onRouter_readerLaws`.

The alias laws and the two families' straddle flags stay premises. Every base digit has positive width (`PortedLayouts.positive`).
Two inputs that only the whole batch's router links carry also stay: the class-link flag
`bigintLinked` and the Xbigint register count `bigintRegisters`.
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
open Memory.Read.Epoch1 (Endpoint)
open Reduce.Ports (HostedClaim claimShapes Vertex)
open Reduce.Ports.General
open Reduce.Ports.Epoch1 (Geometry Input PlacedBits)
open Reduce.Ports.Ported (PortedFamily PortedGeometry keccakDescriptor bigintDescriptor
  keccakKeyCalls keccakLaneBits keccakRecordBits keccakPortCount bigintLaneBits bigintRecordBits
  bigintPortCount OwnTerminalLaw EarlyPartition earlyClaims crossingContract placedView
  LinkAddressReads ClassLinkReads keccakAddressLinks bigintAddressLinks PortedPoints
  PortedLayouts PortedPlan PointerOf AliasesShareLinearParts keccakWords
  keccakRoutes keccakSelector keccakIncrement bigintWords bigintRoutes bigintSelector
  bigintIncrement KeccakFlagsExclusive cornerPortTable cornerTableOf cornerCapacityOf
  FamilyReadPlan FamilySelector EndpointKey LinkSelector sentFlags LinkedKeccak LinkedBigint
  flagLinkTerms)
open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords)
open BinaryJoltQed.Piop.Ledger.Full (KeccakShape)

/-- **A routed port of a Keccak partition has words.** A port has an output view only when it
is written, and every written Keccak port holds at least one word.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new` -/
theorem keccakRoutes_words_pos (sponge : Bool) :
    ∀ f π, keccakRoutes sponge keccakKeyCalls f π = true →
      0 < keccakWords sponge keccakKeyCalls f π := by
  cases sponge <;> decide

/-- **A routed port of an Xbigint class has words.** Only the result port is written, and it
holds four words.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new` -/
theorem bigintRoutes_words_pos (flavour : Fin 10) :
    ∀ f π, bigintRoutes flavour f π = true → 0 < bigintWords flavour f π := by
  revert flavour
  decide

/-- **A Keccak partition whose key calls both flavours writes.** Some called flavour has a
written port with words, so the plan lists the value endpoint. It holds by computation.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::writes` -/
theorem keccakKey_lowersWrites (sponge : Bool) :
    Reduce.Ports.Ported.lowersWrites (keccakWords sponge keccakKeyCalls)
      (keccakRoutes sponge keccakKeyCalls) = true := by
  revert sponge
  decide

namespace PortInventory

variable {O : OracleBundle} {S A : Type}
  {contracts : PortId → PortFamilyContract O S} {ids : List PortId}
  {preceding : List (HostedClaim O)}
  {view : BinaryView O} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  {stage : CycleStage O}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}
  {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- **The two-family port exit with plans built from read plans.** It is
`portChecked_of_keccak_bigint`, where each family's endpoint plan and `LinkAddr` address plans
come from one read plan, and the link terms are the ones the router fixes, as in Rust.

How to read it. The Keccak plan is `PortedPlan.ofReadPlan` with flag selectors, since a Keccak
partition commits its flags. The Xbigint plan takes the live tile `bigintSelector live`, since a
class commits no flags. The Keccak `LinkAddr` member keeps its router's parts and takes the
flag-link terms over the lowering's active pairs. The Xbigint `LinkAddr` and `LinkWeights` members
take the class-link terms over the first `bigintRegisters` ports, the router's link point and the
live tile (`LinkAddressReads.forBigintClass`, `ClassLinkReads.forBigintClass`). When
`bigintRegisters` is at most the class's port count, these members follow the router's class link
(`LinkedBigint.onRouter_followsLink`).

Why each new premise is there:
* `keccakReads`, `bigintReads` to `bigintAliasClass`: the read plans and the plans' constant
  reads and alias classes, which Rust computes from the batch.
* `keccakRouter`, `bigintRouter`: each `LinkAddr` member's router parts: link point,
  coefficients, bit point, columns, readers and target.
* `bigintRegisters`, `bigintWeight`: the class's used register count and its sent weight $w_c$.
  Both come from the batch's router links.
* `keccakAliases`, `bigintAliases`: keys in one group share their linear part.
* `keccakUnstraddled`, `bigintUnstraddled`: neither family is a straddle family.
* `bigintLinked`: the batch has a class link, since the class has one.

The other premises read as in `portChecked_of_keccak_bigint`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape` -/
theorem portChecked_of_read_plans (inventory : PortInventory O)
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
    (keccakReads : FamilyReadPlan (keccakPortCount sponge))
    (keccakConstant : EndpointKey → Bool) (keccakAliasClass : EndpointKey → Option ℕ)
    (keccakRouter : LinkAddressReads O S (keccakRecordBits keccakCapacity))
    (keccakPointBits : ℕ) (keccakMemberClaims : Reduce.Ports.Ported.PortedClaims S)
    (keccakAliases : ∀ data draws, AliasesShareLinearParts keccakConstant keccakAliasClass
      ((PortedPlan.ofReadPlan keccakReads keccakLayouts (keccakWords sponge keccakKeyCalls)
        (keccakRoutes sponge keccakKeyCalls) keccakConstant keccakAliasClass
        (.flags : FamilySelector (keccakRecordBits keccakCapacity) 2)).candidateReads
          keccakLayouts (keccakWords sponge keccakKeyCalls) (keccakRoutes sponge keccakKeyCalls))
      (PortedLayouts.keyLinear (laneBits := keccakLaneBits sponge keccakKeyCalls) keccakLayouts
        portedPoints (keccakReads.lowest / 8) (keccakWords sponge keccakKeyCalls)
        (keccakRoutes sponge keccakKeyCalls) (keccakSelector (keccakRecords data))
        (keccakIncrement sponge claims.router.point (keccakRecords data)) (keccakIndicator data)
        draws))
    (keccakUnstraddled : keccakReads.straddle = false)
    (bigintLayouts : PortedLayouts (bigintPortCount flavour))
    (bigintIndicator :
      O.Data → PointerOf → ℕ → Vertex (bigintRecordBits bigintCapacity) → ℕ → F128)
    (bigintReads : FamilyReadPlan (bigintPortCount flavour))
    (bigintConstant : EndpointKey → Bool) (bigintAliasClass : EndpointKey → Option ℕ)
    (bigintRouter : LinkAddressReads O S (bigintRecordBits bigintCapacity))
    (bigintRegisters : ℕ) (bigintWeight : S → F128)
    (bigintPointBits : ℕ) (bigintMemberClaims : Reduce.Ports.Ported.PortedClaims S)
    (bigintAliases : ∀ data draws, AliasesShareLinearParts bigintConstant bigintAliasClass
      ((PortedPlan.ofReadPlan bigintReads bigintLayouts (bigintWords flavour)
        (bigintRoutes flavour) bigintConstant bigintAliasClass
        (.tiles (bigintSelector (recordBits := bigintRecordBits bigintCapacity) live))).candidateReads
          bigintLayouts (bigintWords flavour) (bigintRoutes flavour))
      (PortedLayouts.keyLinear (laneBits := bigintLaneBits flavour) bigintLayouts portedPoints
        (bigintReads.lowest / 8) (bigintWords flavour) (bigintRoutes flavour)
        (bigintSelector live)
        (bigintIncrement flavour claims.router.point (bigintRecords data)) (bigintIndicator data)
        draws))
    (bigintUnstraddled : bigintReads.straddle = false)
    (bigintLinked : bigintReads.linked = true)
    (earlyPartitions : List (EarlyPartition O)) (recordClaims : List (HostedClaim O))
    (split : preceding = earlyClaims earlyPartitions ++ recordClaims)
    (recordLaws : ∀ c ∈ recordClaims, OwnTerminalLaw c)
    (keccakListed : PortId.keccak sponge ∈ ids) (bigintListed : PortId.bigint flavour ∈ ids)
    (keccakNamed : contracts (.keccak sponge) = (LinkedKeccak.onScopedLayouts keccakKeyCalls
      keccakCapacity keccakRecords claims.router.point keccakEndpoints keccakLayouts portedPoints
      keccakIndicator (PortedPlan.ofReadPlan keccakReads keccakLayouts
        (keccakWords sponge keccakKeyCalls) (keccakRoutes sponge keccakKeyCalls) keccakConstant
        keccakAliasClass .flags) keccakPointBits
      (inventory.layoutClaims claims (.keccak sponge) keccakMemberClaims)
      (keccakRouter.withReadPlan (flagLinkTerms (keccakWords sponge keccakKeyCalls)) keccakReads
        keccakLayouts (keccakWords sponge keccakKeyCalls) keccakConstant)).contract)
    (bigintNamed : contracts (.bigint flavour) = (LinkedBigint.onScopedLayouts bigintCapacity
      live bigintRecords claims.router.point bigintEndpoints bigintLayouts portedPoints
      bigintIndicator (PortedPlan.ofReadPlan bigintReads bigintLayouts (bigintWords flavour)
        (bigintRoutes flavour) bigintConstant bigintAliasClass (.tiles (bigintSelector live)))
      bigintPointBits (inventory.layoutClaims claims (.bigint flavour) bigintMemberClaims)
      (LinkAddressReads.forBigintClass bigintCapacity live bigintLayouts bigintReads bigintConstant
        bigintRouter bigintRegisters)
      (ClassLinkReads.forBigintClass bigintCapacity live bigintLayouts portedPoints bigintIndicator
        bigintReads bigintConstant bigintAliasClass bigintRouter bigintWeight)).contract)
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
      (portErrors contracts ids (bytecodeShape admitted) (claimShapes preceding)) :=
  portChecked_of_keccak_bigint inventory claims data statement trace nativeConfig occupancy
    points coefficients nativeTargets frame bits input sponge keccakCapacity keccakRecords
    keccakEndpoints flavour bigintCapacity live bigintRecords bigintEndpoints crossing
    portedPoints keccakLayouts keccakIndicator _ keccakPointBits keccakMemberClaims _
    (LinkedKeccak.onRouter_readerLaws keccakKeyCalls keccakCapacity keccakRecords
      claims.router.point keccakEndpoints keccakLayouts portedPoints keccakIndicator keccakReads
      keccakConstant keccakAliasClass keccakPointBits _ _ keccakRouter _
      keccakAliases keccakUnstraddled)
    bigintLayouts bigintIndicator _ bigintPointBits bigintMemberClaims _ _
    (LinkedBigint.onRouter_readerLaws bigintCapacity live bigintRecords claims.router.point
      bigintEndpoints bigintLayouts portedPoints bigintIndicator bigintReads bigintConstant
      bigintAliasClass bigintPointBits _ _ bigintRouter bigintRegisters bigintWeight
      _ bigintAliases bigintUnstraddled bigintLinked)
    earlyPartitions recordClaims split recordLaws keccakListed bigintListed keccakNamed
    bigintNamed occupied keccakCommitted bigintCommitted keccakRegistered bigintRegistered entries
    corner keccakTable keccakCapacityOf corners bigintCounts entriesValid bigintTable finish

end PortInventory

end BinaryJoltQed.Piop.Binary
