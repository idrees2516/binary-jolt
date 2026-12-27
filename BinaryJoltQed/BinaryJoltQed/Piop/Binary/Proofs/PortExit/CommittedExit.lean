import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Committed

/-!
# The whole ported exit over the run's committed tables

The memory segment comes first. Its output `a` fixes the points $a_{\rm ram}$, $r_4$, $r_5$, the
bytecode host's draws and the earlier claims. The port reduction then runs on families built from
`a`. This file states that whole exit once, over the run's committed tables. It is
`PortInventory.holds_checked_of_reshaped_ports` with the per-output certificate
`PortInventory.portChecked_of_committed_tables`.

## Main statements

* `PortInventory.holds_checked_of_committed_tables`: the memory segment and the port reduction
  built for each memory output check the whole ported exit, at one error schedule.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction PFunctor OracleComp Verifier.Transcript
open Router.Slots (Checked Errors bindPairMap pairErrors)
open BinaryJoltQed.Piop.Ports (PortId)
open BinaryJoltQed.Spec.Epoch1 (PlacedHeader)
open Memory.Bytecode (bytecodeNative bytecodeShape NativeConfiguration Occupancy Points
  addedDraws)
open Memory.Read.Epoch1 (Endpoint)
open Reduce.Ports (HostedClaim claimShapes Vertex)
open Reduce.Ports.General
open Reduce.Ports.Epoch1 (Geometry Input PlacedBits)
open Reduce.Ports.Ported (PortedGeometry keccakDescriptor bigintDescriptor keccakKeyCalls
  keccakLaneBits keccakRecordBits keccakPortCount bigintLaneBits bigintRecordBits
  bigintPortCount OwnTerminalLaw EarlyPartition earlyClaims crossingContract placedView
  LinkAddressReads ClassLinkReads PortedPoints PortedLayouts PortedPlan PointerOf
  AliasesShareLinearParts keccakWords keccakRoutes keccakSelector keccakIncrement bigintWords
  bigintRoutes bigintSelector bigintIncrement cornerCapacityOf FamilyReadPlan FamilySelector
  EndpointKey LinkedKeccak LinkedBigint flagLinkTerms)
open BinaryJoltQed.Piop.Ledger.Full (KeccakShape)
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedBundle committedInventory committedCorners committedKeccakRecords
  committedClassTables committedTables classLive classCells)
open BinaryJoltQed.Piop.Keccak.Link (LocalLogsOf)

namespace PortInventory

variable {shape : Shape} (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  {S A : Type} {ids : List PortId}
  {view : BinaryView (committedBundle shape)} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  {stage : CycleStage (committedBundle shape)}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}
  {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
  (compatible : shape.IndexCompatible) {keccakShape : KeccakShape}
  (hlogs : LocalLogsOf keccakShape shape.records) (config : Memory.Read.ReadConfig)
  (sameT : config.logT = shape.logT)

/-- **The whole ported exit over the run's committed tables.** The memory segment runs first.
For each of its outputs `a`, the port reduction runs the families `contracts a`: the crossing
families, Keccak partition `sponge` and Xbigint class `flavour`, over the run's committed
tables. If a claim of the exit is false, the composed protocol passes its checks with its output
test true only on a bad draw. The errors are the memory segment's, then the port reduction's at
the reference shape.

How to read it. Every input that Rust computes after the memory segment is a function of the
output `a`. These are the statement, the bytecode host's points, coefficients and targets, the
ported points, the link routers, the member claims, the contracts and the earlier claims. The
public plan is fixed: the layouts, indicator columns, read plans, constant reads, alias classes,
register count and weight. Each premise of the per-output exit holds at every output. Each
family runs at the round degrees that Rust computes from its columns' scopes
(`LinkedKeccak.onScopedLayouts`, `LinkedBigint.onScopedLayouts`), so its degree laws are proved
and not a premise.

Why each premise is there.
* `link` to `keeps`: the memory segment and its claims, as in `holds_checked_of_reshaped_ports`.
* `ref`, `same`, `earlier`, `precedingShapes`: the round shape does not move with `a`.
* `crossing` to `bigintCells`: the premises of `portChecked_of_committed_tables` at each output,
  in its order and with its reasons.
* `finish`: the host's final output check at each output, read on the reference's types.

`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix`,
`batch/pipeline.rs::PortBatchInputs::new` -/
theorem holds_checked_of_committed_tables (link : host.CycleJoin stage)
    (sent : link.Pre → PortedClaims
      (PortInventory.providerCount
        (committedInventory compatible hlogs mirrors config sameT)))
    (reported : host.Joined → PortedClaims
      (PortInventory.providerCount
        (committedInventory compatible hlogs mirrors config sameT)))
    (reported_after : ∀ u out (data : (committedBundle shape).Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u)
    (claims : PortedClaims
      (PortInventory.providerCount
        (committedInventory compatible hlogs mirrors config sameT)))
    (data : (committedBundle shape).Data)
    {s : Choreo .oracle (.base (committedBundle shape)) (committedBundle shape) Unit Unit A p}
    {checkedOut : A → (committedBundle shape).Data → Prop} {readErr : Errors p}
    (memory : Checked s data (PortInventory.MemoryHolds
      (committedInventory compatible hlogs mirrors config sameT) claims data)
      checkedOut readErr)
    (keeps : ∀ tr, (s.eval data tr).2.2 = data)
    {earlier : List Hosted.MemberShape}
    (ref : PortId → PortFamilyContract (committedBundle shape) S)
    (contracts : A → PortId → PortFamilyContract (committedBundle shape) S)
    (same : ∀ a id, (contracts a id).SameShape (ref id))
    (preceding : A → List (HostedClaim (committedBundle shape)))
    (precedingShapes : ∀ a, claimShapes (preceding a) = earlier)
    (statement : A → S)
    {admitted : Verifier.Admitted} (trace : (committedBundle shape).Data → BitTable admitted)
    (nativeConfig : NativeConfiguration admitted) (occupancy : Occupancy)
    (points : A → Points admitted)
    (coefficients : A → Fin (17 + addedDraws nativeConfig occupancy) → F128)
    (nativeTargets : A → Fin (bytecodeShape admitted).claimCount → F128)
    (frame : PlacedHeader) (bits : (committedBundle shape).Data → PlacedBits frame)
    (input : S → Input (Geometry.ofPlaced frame))
    (sponge : Bool) (keccakEndpoints : S → List Endpoint)
    (flavour : Fin 10) (bigintEndpoints : S → List Endpoint)
    (crossing : ∀ a, ∀ id ∈ ids, id ≠ .keccak sponge → id ≠ .bigint flavour →
      ∃ family, contracts a id = crossingContract _ family (placedView frame bits) input)
    (portedPoints : A → PortedPoints)
    (keccakLayouts : PortedLayouts (keccakPortCount sponge))
    (keccakIndicator :
      (committedBundle shape).Data → PointerOf → ℕ →
        Vertex (keccakRecordBits (cornerCapacityOf keccakShape shape.records sponge)) → ℕ →
          F128)
    (keccakReads : FamilyReadPlan (keccakPortCount sponge))
    (keccakConstant : EndpointKey → Bool) (keccakAliasClass : EndpointKey → Option ℕ)
    (keccakRouter : A → LinkAddressReads (committedBundle shape) S (keccakRecordBits
      (cornerCapacityOf keccakShape shape.records sponge)))
    (keccakPointBits : ℕ) (keccakMemberClaims : A → Reduce.Ports.Ported.PortedClaims S)
    (keccakAliases : ∀ a data draws, AliasesShareLinearParts keccakConstant keccakAliasClass
      ((PortedPlan.ofReadPlan keccakReads keccakLayouts (keccakWords sponge keccakKeyCalls)
        (keccakRoutes sponge keccakKeyCalls) keccakConstant keccakAliasClass
        (.flags : FamilySelector (keccakRecordBits (cornerCapacityOf keccakShape shape.records
          sponge)) 2)).candidateReads
          keccakLayouts (keccakWords sponge keccakKeyCalls) (keccakRoutes sponge keccakKeyCalls))
      (PortedLayouts.keyLinear (laneBits := keccakLaneBits sponge keccakKeyCalls) keccakLayouts
        (portedPoints a) (keccakReads.lowest / 8) (keccakWords sponge keccakKeyCalls)
        (keccakRoutes sponge keccakKeyCalls) (keccakSelector ((committedTables compatible hlogs
          mirrors).keccak sponge data))
        (keccakIncrement sponge claims.router.point ((committedTables compatible hlogs
          mirrors).keccak sponge data)) (keccakIndicator data)
        draws))
    (keccakUnstraddled : keccakReads.straddle = false)
    (bigintLayouts : PortedLayouts (bigintPortCount flavour))
    (bigintIndicator :
      (committedBundle shape).Data → PointerOf → ℕ →
        Vertex (bigintRecordBits (Bigint.capacitiesOf shape.records flavour)) → ℕ → F128)
    (bigintReads : FamilyReadPlan (bigintPortCount flavour))
    (bigintConstant : EndpointKey → Bool) (bigintAliasClass : EndpointKey → Option ℕ)
    (bigintRouter : A → LinkAddressReads (committedBundle shape) S (bigintRecordBits
      (Bigint.capacitiesOf shape.records flavour)))
    (bigintRegisters : ℕ) (bigintWeight : S → F128)
    (bigintPointBits : ℕ) (bigintMemberClaims : A → Reduce.Ports.Ported.PortedClaims S)
    (bigintAliases : ∀ a data draws, AliasesShareLinearParts bigintConstant bigintAliasClass
      ((PortedPlan.ofReadPlan bigintReads bigintLayouts (bigintWords flavour)
        (bigintRoutes flavour) bigintConstant bigintAliasClass
        (.tiles (bigintSelector (recordBits := bigintRecordBits (Bigint.capacitiesOf
          shape.records flavour)) (classLive shape flavour)))).candidateReads bigintLayouts
          (bigintWords flavour)
          (bigintRoutes flavour))
      (PortedLayouts.keyLinear (laneBits := bigintLaneBits flavour) bigintLayouts (portedPoints a)
        (bigintReads.lowest / 8) (bigintWords flavour) (bigintRoutes flavour)
        (bigintSelector (classLive shape flavour))
        (bigintIncrement flavour claims.router.point (committedClassTables mirrors flavour data))
          (bigintIndicator data)
        draws))
    (bigintUnstraddled : bigintReads.straddle = false)
    (bigintLinked : bigintReads.linked = true)
    (earlyPartitions : A → List (EarlyPartition (committedBundle shape)))
    (recordClaims : A → List (HostedClaim (committedBundle shape)))
    (split : ∀ a, preceding a = earlyClaims (earlyPartitions a) ++ recordClaims a)
    (recordLaws : ∀ a, ∀ c ∈ recordClaims a, OwnTerminalLaw c)
    (keccakListed : PortId.keccak sponge ∈ ids) (bigintListed : PortId.bigint flavour ∈ ids)
    (keccakNamed : ∀ a, contracts a (.keccak sponge) = (LinkedKeccak.onScopedLayouts
      keccakKeyCalls _ ((committedTables compatible hlogs mirrors).keccak sponge)
      claims.router.point keccakEndpoints keccakLayouts (portedPoints a) keccakIndicator
      (PortedPlan.ofReadPlan keccakReads keccakLayouts (keccakWords sponge keccakKeyCalls)
        (keccakRoutes sponge keccakKeyCalls) keccakConstant keccakAliasClass .flags)
      keccakPointBits (PortInventory.layoutClaims
        (committedInventory compatible hlogs mirrors config sameT) claims (.keccak sponge)
        (keccakMemberClaims a))
      ((keccakRouter a).withReadPlan (flagLinkTerms (keccakWords sponge keccakKeyCalls))
        keccakReads keccakLayouts (keccakWords sponge keccakKeyCalls) keccakConstant)).contract)
    (bigintNamed : ∀ a, contracts a (.bigint flavour) = (LinkedBigint.onScopedLayouts _
      (classLive shape flavour) (committedClassTables mirrors flavour) claims.router.point
      bigintEndpoints bigintLayouts (portedPoints a) bigintIndicator
      (PortedPlan.ofReadPlan bigintReads bigintLayouts (bigintWords flavour)
        (bigintRoutes flavour) bigintConstant bigintAliasClass
        (.tiles (bigintSelector (classLive shape flavour))))
      bigintPointBits (PortInventory.layoutClaims
        (committedInventory compatible hlogs mirrors config sameT) claims (.bigint flavour)
        (bigintMemberClaims a))
      (LinkAddressReads.forBigintClass _ (classLive shape flavour) bigintLayouts bigintReads
        bigintConstant (bigintRouter a) bigintRegisters)
      (ClassLinkReads.forBigintClass _ (classLive shape flavour) bigintLayouts (portedPoints a)
        bigintIndicator bigintReads bigintConstant bigintAliasClass (bigintRouter a)
        bigintWeight)).contract)
    (occupied : ∀ id : PortId, id.straddle? = none →
      (Composition.Full.occupied shape id = true ↔ id = .bigint flavour ∨ id = .keccak sponge))
    (keccakRegistered :
      ∀ a, keccakEndpoints (statement a) = claims.router.endpoints (.keccak sponge))
    (bigintRegistered :
      ∀ a, bigintEndpoints (statement a) = claims.router.endpoints (.bigint flavour))
    (groupFlags : GroupFlagsAccepted (committedCorners compatible hlogs committedKeccakRecords)
      data)
    (bigintCells : (classCells shape mirrors flavour).isSome = true)
    {portPost : A → PortOutput ref ids ×
      Hosted.HostOutput (bytecodeShape admitted) (earlier ++ portShapes ref ids) →
        (committedBundle shape).Data → Prop}
    (finish : ∀ a draws result e, result.2.2.2.2.isNone = true →
      portPost a (toReference (same a) (precedingShapes a)
        (portOutput (contracts a) ids draws (preceding a) result, result)) e →
      (result, e) ∈ Hosted.hostOutputLanguage
        (bytecodeNative (bundle := committedBundle shape) trace nativeConfig occupancy (points a)
          (coefficients a))
        (membersAt (contracts a) ids (preceding a) (statement a) draws)) :
    Checked (bindPairMap s
        (fun a => portProtocolOn ref ids (contracts a) (same a)
          (bytecodeNative (bundle := committedBundle shape) trace nativeConfig occupancy (points a)
            (coefficients a))
          (preceding a) (precedingShapes a) (nativeTargets a) (statement a))
        fun a out => (portOutputEquiv (reshapedContracts_sameShape ref (contracts a) (same a))
          out.1, out.2)) data
      ((link.portedExit
        (committedInventory compatible hlogs mirrors config sameT) sent reported
        reported_after).Holds claims data)
      (fun out e => checkedOut out.1 data ∧ portPost out.1 out.2 e)
      (pairErrors readErr (portErrors ref ids (bytecodeShape admitted) earlier)) :=
  holds_checked_of_reshaped_ports link
    (committedInventory compatible hlogs mirrors config sameT) sent
    reported reported_after claims data memory
    keeps ref contracts same _ preceding precedingShapes nativeTargets statement fun a _ =>
      portChecked_of_committed_tables mirrors compatible hlogs config sameT claims
        data (statement a) trace nativeConfig occupancy (points a) (coefficients a)
        (nativeTargets a) frame bits input sponge keccakEndpoints flavour bigintEndpoints
        (crossing a) (portedPoints a) keccakLayouts keccakIndicator keccakReads keccakConstant
        keccakAliasClass (keccakRouter a) keccakPointBits (keccakMemberClaims a)
        (keccakAliases a) keccakUnstraddled
        bigintLayouts bigintIndicator bigintReads bigintConstant bigintAliasClass (bigintRouter a)
        bigintRegisters bigintWeight bigintPointBits (bigintMemberClaims a)
        (bigintAliases a) bigintUnstraddled
        bigintLinked (earlyPartitions a) (recordClaims a) (split a) (recordLaws a) keccakListed
        bigintListed (keccakNamed a) (bigintNamed a) occupied (keccakRegistered a)
        (bigintRegistered a) groupFlags bigintCells (finish a)

end PortInventory

end BinaryJoltQed.Piop.Binary
