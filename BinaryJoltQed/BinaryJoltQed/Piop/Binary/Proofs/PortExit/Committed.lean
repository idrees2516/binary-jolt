import BinaryJoltQed.Piop.Binary.Proofs.PortExit.ReadPlan
import BinaryJoltQed.Piop.Composition.Full.Defs.PortExit
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.GroupFlags
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.PlannedReaders

/-!
# The two-family port exit over the run's committed tables

The full verifier reads every Keccak and Xbigint record from the committed trace sheets. Lean
gathers those tables in `committedTables` and the run's port inventory in `committedInventory`.
This file states the two-family port exit at that inventory. The table premises of
`portChecked_of_read_plans` then hold by definition.

## Main statements

* `classLive_le_committedClassTables`: a class with cells has a row for each live record.
* `GroupFlagsAccepted`: the Keccak link's `GroupFlags` check accepts every corner at a good
  draw. It is the certificate that the Keccak link stage would give.
* `corners_of_groupFlagsAccepted`: that acceptance gives at most one flag per corner row.
* `PortInventory.portChecked_of_committed_tables`: the exit at the run's inventory, at one
  memory output. `PortInventory.holds_checked_of_reshaped_ports` composes it with the memory
  segment.

## What the committed tables discharge

* `keccakCommitted`, `bigintCommitted`: `committedBy_committedInventory`.
* `entries`, `corner`, `keccakTable`, `keccakCapacityOf`: the corners and capacities of the
  run's record entries, by definition.
* `bigintCounts`: the class's header capacity and live count, by definition.
* `entriesValid`: the shape's admission checks the record entries.
* `bigintTable`: the class table reads one row per live rank, given the class's cells.
* `corners`: the `GroupFlags` acceptance (`corners_of_groupFlagsAccepted`).

## What stays from the read plans

`portChecked_of_read_plans` proves the reader laws. It still asks for the alias laws, the
straddle flags, the class-link flag and the register count. The layouts give positive digit
widths (`PortedLayouts.positive`).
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
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedBundle committedInventory committedCorners committedKeccakRecords
  committedClassTables committedTables classLive classCells sheetClassTable
  committedBy_committedInventory)
open BinaryJoltQed.Piop.Keccak.Link (LocalLogsOf cornerLog)
open Reduce.Ports.Ported (keccakGroupFlagsSum KeccakGroupFlagsMiss
  keccakCorner_flagsExclusive_of_groupFlags)

variable {shape : Shape} (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)

/-- **A class with cells has a row for each live record.** The committed table of Xbigint class
`flavour` reads one record per rank below the class's live count.

Why `bigintCells`: a class without cells in the placement has an empty table.

`crates/binary-jolt-prover/src/prover/bigint.rs::collect_jobs` -/
theorem classLive_le_committedClassTables {flavour : Fin 10}
    (bigintCells : (classCells shape mirrors flavour).isSome = true)
    (data : (committedBundle shape).Data) :
    classLive shape flavour ≤ (committedClassTables mirrors flavour data).length := by
  obtain ⟨cells, hcells⟩ := Option.isSome_iff_exists.mp bigintCells
  simp only [committedClassTables, sheetClassTable, hcells, List.length_map, List.length_range,
    classLive, le_refl]

/-- **The Keccak link's `GroupFlags` check accepts every corner at a good draw.** For each
corner `c` there is a draw $(\rho, r)$ at which the member's sum over the corner's committed
table is zero, and the draw is not bad.

How to read it. `keccakGroupFlagsSum` is $\sum_x \rho \, \mathrm{eq}(r, x) \, Fl_1(x) \, Fl_0(x)$
over the corner's record cube. `KeccakGroupFlagsMiss` is a bad draw: some row sets both flags
and the sum is still zero.

Why it is a named statement. Only the member's two draws come before the exit: the point $r$ at
the router's link phase, and the prefix $\rho$ at the Keccak record phase
(`Reduce.Ports.Ported.groupFlagsDraws_checked` prices both). Its Sum-check is not a separate
stage. It is one of the preceding claims of the exit's own `memory.bytecode` batch, next to the
port families (`earlyClaims` in `preceding`). So its Sum-check error is part of the exit's batch
error, not a separate stage's. No Lean statement yet certifies the member inside that batch.
Such a certificate would give this statement, except on a bad draw.
`card_keccakGroupFlagsMiss_le` bounds the bad draws of one corner by a fraction $(m + 1)/|F|$,
with $m$ the corner's record bits.

`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs::draw_flag`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::draw_link`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`hosts.extend(early.inputs())`,
before the port hosts),
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members` -/
def GroupFlagsAccepted {O : OracleBundle} {keccak : KeccakShape}
    {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}
    (corner : O.Data → CornerRecords keccak entries) (data : O.Data) : Prop :=
  ∀ c, ∃ (rho : F128) (r : Fin (cornerLog keccak c) → F128),
    keccakGroupFlagsSum (cornerPortTable (corner data) c) (cornerLog keccak c) rho r = 0 ∧
      ¬KeccakGroupFlagsMiss (cornerPortTable (corner data) c) (cornerLog keccak c) rho r

/-- **An accepted `GroupFlags` check gives at most one flag per corner row.** This is the
premise `corners` of the port exit. -/
theorem corners_of_groupFlagsAccepted {O : OracleBundle} {keccak : KeccakShape}
    {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}
    {corner : O.Data → CornerRecords keccak entries} {data : O.Data}
    (accepted : GroupFlagsAccepted corner data) :
    ∀ c, ∀ record ∈ cornerPortTable (corner data) c, KeccakFlagsExclusive record := fun c =>
  let ⟨rho, r, sum, hit⟩ := accepted c
  keccakCorner_flagsExclusive_of_groupFlags (corner data) c rho r sum hit

namespace PortInventory

variable {S A : Type}
  {contracts : PortId → PortFamilyContract (committedBundle shape) S} {ids : List PortId}
  {preceding : List (HostedClaim (committedBundle shape))}
  {view : BinaryView (committedBundle shape)} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  {stage : CycleStage (committedBundle shape)}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}
  {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
  (compatible : shape.IndexCompatible) {keccakShape : KeccakShape}
  (hlogs : LocalLogsOf keccakShape shape.records) (config : Memory.Read.ReadConfig)
  (sameT : config.logT = shape.logT)

/-- **The two-family port exit over the run's committed tables, at one memory output.** It is
`portChecked_of_read_plans` at the run's inventory `committedInventory`. The Keccak records
are partition `sponge`'s padded table in the run's corners. The Xbigint records are class
`flavour`'s table, with the header's capacity and live count.

How to read it. `compatible`, `hlogs`, `mirrors`, `config` and `sameT` are the inputs of
`committedInventory`. `compatible` is the shape's admission.

Why each new premise is there:
* `bigintCells`: the placement gives class `flavour` its cells, so the class table has a row for
  each live record (`classLive_le_committedClassTables`).
* `groupFlags`: the Keccak link's `GroupFlags` check accepts every corner at a good draw. It
  replaces `corners`, which follows from it (`corners_of_groupFlagsAccepted`).
* `occupied`: among the families that are not crossings, the run occupies exactly the two
  families of the exit. The inventory's occupied families are `Composition.Full.occupied shape`.

The other premises read as in `portChecked_of_read_plans`.

`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
theorem portChecked_of_committed_tables
    (claims : PortedClaims (committedInventory compatible hlogs mirrors config
      sameT).providerCount) (data : (committedBundle shape).Data) (statement : S)
    {admitted : Verifier.Admitted} (trace : (committedBundle shape).Data → BitTable admitted)
    (nativeConfig : NativeConfiguration admitted) (occupancy : Occupancy)
    (points : Points admitted)
    (coefficients : Fin (17 + addedDraws nativeConfig occupancy) → F128)
    (nativeTargets : Fin (bytecodeShape admitted).claimCount → F128)
    (frame : PlacedHeader) (bits : (committedBundle shape).Data → PlacedBits frame)
    (input : S → Input (Geometry.ofPlaced frame))
    (sponge : Bool) (keccakEndpoints : S → List Endpoint)
    (flavour : Fin 10) (bigintEndpoints : S → List Endpoint)
    (crossing : ∀ id ∈ ids, id ≠ .keccak sponge → id ≠ .bigint flavour →
      ∃ family, contracts id = crossingContract _ family (placedView frame bits) input)
    (portedPoints : PortedPoints)
    (keccakLayouts : PortedLayouts (keccakPortCount sponge))
    (keccakIndicator :
      (committedBundle shape).Data → PointerOf → ℕ → Vertex (keccakRecordBits (cornerCapacityOf
        keccakShape shape.records sponge)) → ℕ → F128)
    (keccakReads : FamilyReadPlan (keccakPortCount sponge))
    (keccakConstant : EndpointKey → Bool) (keccakAliasClass : EndpointKey → Option ℕ)
    (keccakRouter : LinkAddressReads (committedBundle shape) S (keccakRecordBits (cornerCapacityOf
      keccakShape shape.records sponge)))
    (keccakPointBits : ℕ) (keccakMemberClaims : Reduce.Ports.Ported.PortedClaims S)
    (keccakAliases : ∀ data draws, AliasesShareLinearParts keccakConstant keccakAliasClass
      ((PortedPlan.ofReadPlan keccakReads keccakLayouts (keccakWords sponge keccakKeyCalls)
        (keccakRoutes sponge keccakKeyCalls) keccakConstant keccakAliasClass
        (.flags : FamilySelector (keccakRecordBits (cornerCapacityOf keccakShape shape.records
          sponge)) 2)).candidateReads
          keccakLayouts (keccakWords sponge keccakKeyCalls) (keccakRoutes sponge keccakKeyCalls))
      (PortedLayouts.keyLinear (laneBits := keccakLaneBits sponge keccakKeyCalls) keccakLayouts
        portedPoints (keccakReads.lowest / 8) (keccakWords sponge keccakKeyCalls)
        (keccakRoutes sponge keccakKeyCalls) (keccakSelector ((committedTables compatible hlogs
          mirrors).keccak sponge data))
        (keccakIncrement sponge claims.router.point ((committedTables compatible hlogs
          mirrors).keccak sponge data)) (keccakIndicator data)
        draws))
    (keccakUnstraddled : keccakReads.straddle = false)
    (bigintLayouts : PortedLayouts (bigintPortCount flavour))
    (bigintIndicator :
      (committedBundle shape).Data → PointerOf → ℕ → Vertex (bigintRecordBits (Bigint.capacitiesOf
        shape.records flavour)) → ℕ → F128)
    (bigintReads : FamilyReadPlan (bigintPortCount flavour))
    (bigintConstant : EndpointKey → Bool) (bigintAliasClass : EndpointKey → Option ℕ)
    (bigintRouter : LinkAddressReads (committedBundle shape) S (bigintRecordBits
      (Bigint.capacitiesOf shape.records flavour)))
    (bigintRegisters : ℕ) (bigintWeight : S → F128)
    (bigintPointBits : ℕ) (bigintMemberClaims : Reduce.Ports.Ported.PortedClaims S)
    (bigintAliases : ∀ data draws, AliasesShareLinearParts bigintConstant bigintAliasClass
      ((PortedPlan.ofReadPlan bigintReads bigintLayouts (bigintWords flavour)
        (bigintRoutes flavour) bigintConstant bigintAliasClass
        (.tiles (bigintSelector (recordBits := bigintRecordBits (Bigint.capacitiesOf
          shape.records flavour)) (classLive shape flavour)))).candidateReads bigintLayouts
          (bigintWords flavour)
          (bigintRoutes flavour))
      (PortedLayouts.keyLinear (laneBits := bigintLaneBits flavour) bigintLayouts portedPoints
        (bigintReads.lowest / 8) (bigintWords flavour) (bigintRoutes flavour)
        (bigintSelector (classLive shape flavour))
        (bigintIncrement flavour claims.router.point (committedClassTables mirrors flavour data))
          (bigintIndicator data)
        draws))
    (bigintUnstraddled : bigintReads.straddle = false)
    (bigintLinked : bigintReads.linked = true)
    (earlyPartitions : List (EarlyPartition (committedBundle shape))) (recordClaims : List
      (HostedClaim (committedBundle shape)))
    (split : preceding = earlyClaims earlyPartitions ++ recordClaims)
    (recordLaws : ∀ c ∈ recordClaims, OwnTerminalLaw c)
    (keccakListed : PortId.keccak sponge ∈ ids) (bigintListed : PortId.bigint flavour ∈ ids)
    (keccakNamed : contracts (.keccak sponge) = (LinkedKeccak.onScopedLayouts keccakKeyCalls _
      ((committedTables compatible hlogs mirrors).keccak sponge) claims.router.point
      keccakEndpoints keccakLayouts portedPoints keccakIndicator
      (PortedPlan.ofReadPlan keccakReads keccakLayouts (keccakWords sponge keccakKeyCalls)
        (keccakRoutes sponge keccakKeyCalls) keccakConstant keccakAliasClass .flags)
      keccakPointBits ((committedInventory compatible hlogs mirrors config sameT).layoutClaims
        claims (.keccak sponge) keccakMemberClaims)
      (keccakRouter.withReadPlan (flagLinkTerms (keccakWords sponge keccakKeyCalls)) keccakReads
        keccakLayouts (keccakWords sponge keccakKeyCalls) keccakConstant)).contract)
    (bigintNamed : contracts (.bigint flavour) = (LinkedBigint.onScopedLayouts _
      (classLive shape flavour) (committedClassTables mirrors flavour) claims.router.point
      bigintEndpoints bigintLayouts portedPoints bigintIndicator
      (PortedPlan.ofReadPlan bigintReads bigintLayouts (bigintWords flavour)
        (bigintRoutes flavour) bigintConstant bigintAliasClass
        (.tiles (bigintSelector (classLive shape flavour))))
      bigintPointBits ((committedInventory compatible hlogs mirrors config sameT).layoutClaims
        claims (.bigint flavour) bigintMemberClaims)
      (LinkAddressReads.forBigintClass _ (classLive shape flavour) bigintLayouts bigintReads
        bigintConstant bigintRouter bigintRegisters)
      (ClassLinkReads.forBigintClass _ (classLive shape flavour) bigintLayouts portedPoints
        bigintIndicator bigintReads bigintConstant bigintAliasClass bigintRouter
        bigintWeight)).contract)
    (occupied : ∀ id : PortId, id.straddle? = none →
      (Composition.Full.occupied shape id = true ↔ id = .bigint flavour ∨ id = .keccak sponge))
    (keccakRegistered :
      keccakEndpoints statement = claims.router.endpoints (.keccak sponge))
    (bigintRegistered :
      bigintEndpoints statement = claims.router.endpoints (.bigint flavour))
    (groupFlags : GroupFlagsAccepted (committedCorners compatible hlogs committedKeccakRecords)
      data)
    (bigintCells : (classCells shape mirrors flavour).isSome = true)
    {portPost : PortOutput contracts ids ×
      Hosted.HostOutput (bytecodeShape admitted)
        (claimShapes preceding ++ portShapes contracts ids) → (committedBundle shape).Data → Prop}
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      portPost (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage
        (bytecodeNative (bundle := (committedBundle shape)) trace nativeConfig occupancy points
          coefficients)
        (membersAt contracts ids preceding statement draws)) :
    Checked (portProtocol contracts ids
        (bytecodeNative (bundle := (committedBundle shape)) trace nativeConfig occupancy points
          coefficients)
        preceding nativeTargets statement) data
      ((committedInventory compatible hlogs mirrors config sameT).IncrementsHold
        claims data) portPost
      (portErrors contracts ids (bytecodeShape admitted) (claimShapes preceding)) :=
  portChecked_of_read_plans
    (committedInventory compatible hlogs mirrors config sameT) claims data
    statement trace nativeConfig occupancy points coefficients nativeTargets frame bits input
    sponge _ _ keccakEndpoints flavour _ _ _ bigintEndpoints crossing portedPoints keccakLayouts
    keccakIndicator keccakReads keccakConstant keccakAliasClass keccakRouter keccakPointBits
    keccakMemberClaims keccakAliases
    keccakUnstraddled bigintLayouts bigintIndicator bigintReads bigintConstant bigintAliasClass
    bigintRouter bigintRegisters bigintWeight bigintPointBits bigintMemberClaims
    bigintAliases bigintUnstraddled bigintLinked
    earlyPartitions recordClaims split recordLaws keccakListed bigintListed keccakNamed
    bigintNamed occupied
    (committedBy_committedInventory compatible hlogs mirrors config sameT
      (.keccak sponge) rfl data)
    (committedBy_committedInventory compatible hlogs mirrors config sameT
      (.bigint flavour) rfl data)
    keccakRegistered bigintRegistered shape.records
    (committedCorners compatible hlogs committedKeccakRecords) rfl rfl
    (corners_of_groupFlagsAccepted groupFlags) ⟨rfl, rfl⟩
    compatible.records.1 (classLive_le_committedClassTables mirrors bigintCells data) finish

end PortInventory

end BinaryJoltQed.Piop.Binary
