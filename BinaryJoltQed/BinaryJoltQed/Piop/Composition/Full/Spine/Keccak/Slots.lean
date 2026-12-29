import BinaryJoltQed.Piop.Composition.Full.Spine.Gated
import BinaryJoltQed.Piop.Composition.Full.Spine.Keccak.Chain
import BinaryJoltQed.Piop.Keccak.Concrete.ProductSampler

/-!
# Xkeccak in the add-on slots

Xkeccak has two exchanges, and the slots place its parts around them.

* Before `spartan.outer` (stages `keccakNative` and `keccakRam`): the native chain, with the
  Keccak GKR, then the draw of one coefficient per RAM endpoint
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:173-181`,
  `verify_native_stream` and `register_ram`). Its result is the `NativeRouted`: the RAM draw and
  the claims that the routing pass hands to the cycle reduction.
* `spartan.outer`: no member. Rust passes no Keccak claim to the outer batch
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:186-193`,
  `read_body`, in its call of `outer_stream`).
* `router.slots`: the two RAM gathers of the draw, pre-state first, which no provider of
  `router.cycles` reads
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:181,234-236`,
  `register_ram`). So Xkeccak has no provider, and source agreement holds with no premise.
* Before `memory.bytecode` (stage `keccakRecords`): each occupied partition's record link draw
  and the address the prover sends after it
  (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:129`, `draw_records`).
* `memory.bytecode` and `reduce.cycles`: the partitions' early members and their tensor claims.
  The tensor claims of `reduce.cycles` are the record endpoint claims, then the routed claims of
  the native chain (`KeccakChain::finish`,
  `crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::finish`).
* Nothing runs at the other two positions, and Xkeccak exports no value after `router.cycles`.

`gatedContents` empties all of it where the Xkeccak flag is off or the Keccak family has no
records: Rust builds the Keccak chain only when the header has Keccak port tables
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:114-119`).

## What the slots cannot compute

The host objects leave the transcript, the draws and the committed data abstract. So
`KeccakParts` takes as fields the parts that no module defines over them: the data of the native
chain and the transcript after it, the record link exchange as a script, the early members, the
record endpoint claims, the host's form of a routed claim, the advice term, the port ids, the
record link rows and the component's relation. The native exchange is the native chain on those
data (`KeccakParts.native`).

## Shared ticks

The rows `KeccakParts.nativeEvents` are the ledger's only where the native chain shares no tick
with the exponent forest. Let `full` be the ledger's shape, with `full.keccak = some (C.keccak s)`.
Where `full.sharedTicks = true` (Rust `Chains::has_shared_ticks`,
`crates/binary-jolt-verifier/src/chains.rs:79`), the ledger keeps only the RAM row before
`spartan.outer`: `full.keccakEvents = (C.keccak s).ramEvents`
(`Piop/Ledger/Defs/Full/Schedule.lean:349`). So `C.nativeEvents s = full.keccakEvents` fails
there: its left side also holds `(C.keccak s).nativeEvents`, which is not empty. Rust then runs
the native chain inside the forest's ticks. No statement here covers that case.

## Main definitions

* `ramRegistrations`: the RAM gathers of a draw, each read by no provider.
* `KeccakParts`: what the slots read from the host and the parts no module defines.
* `KeccakParts.native`, `KeccakParts.nativeEvents`: the exchange before `spartan.outer` as the
  native chain, and its ledger rows.
* `KeccakParts.contents`, `KeccakParts.semantics`, `KeccakParts.slots`: the Xkeccak contents,
  its identities, and Xkeccak as an `ExtensionSlots` value.

## Main statements

* `KeccakParts.slots_cycleProviders`: Xkeccak gives `router.cycles` no provider.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction PFunctor
open Spec.Full.Epoch1 (Shape)
open Schedule (Addon familyOccupied)
open Verifier.Transcript (F128)
open Router.Slots.Virtual (RamSources)
open Reduce.Ports (HostedClaim)
open Piop.Keccak (Claims keccakTables)
open Piop.Keccak.Link (gkrShape NativeOutputs SplitTargets RoutedClaim)
open Piop.Keccak.Concrete (ghashParams)
open Ledger.Full (KeccakShape)
open VirtualOperands (RecordTable)

/-- **The Keccak RAM gathers of `router.slots`**, pre-state first, each read by no provider.
Without RAM endpoints there is no gather.

`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:181,234-236` (`register_ram`) -/
def ramRegistrations {O : OracleBundle} {logT : ℕ} (sources : RamSources O) :
    Option KeccakRamDraw → GatherRegistrations O logT
  | none => .nil
  | some d => ⟨(d.gathers sources).map (⟨·, false⟩), [], by simp [List.filter_map]⟩

/-- **No provider reads a Keccak RAM gather.** -/
theorem ramRegistrations_providers {O : OracleBundle} {logT : ℕ} (sources : RamSources O)
    (d : Option KeccakRamDraw) : (ramRegistrations (logT := logT) sources d).providers = [] := by
  cases d <;> rfl

/-- **What the Xkeccak slots read from the host, and the parts no module defines.**

Read the fields in four groups.
* The committed RAM sources that the RAM gathers read: `ramSources`.
* The data of the exchange before `spartan.outer`: the Keccak shape `keccak`, the table view
  `view`, the record tables `tables`, the honest outputs and split values, and the transcript
  after the exchange `afterNative`. The exchange itself is `KeccakParts.native`, the native
  chain `nativeChain` on these data.
* The exchange before `memory.bytecode`: `links`, with its spec and its result `Recorded`. It
  draws each partition's record link and receives the address. `portAddresses` reads the
  addresses from it, `earlyMembers` the members of `memory.bytecode` and `recordClaims` the
  record endpoint claims. `routedClaim` writes a routed claim of the native chain as a tensor
  claim; `KeccakParts.cycleClaims` puts the two lists together.
* The advice term, the port ids, the ledger rows of the record link draws and the component's
  relation `Relation`. -/
structure KeccakParts (H : HostObjects) where
  /-- The RAM sources of the committed data that the RAM gathers read. -/
  ramSources : (s : Shape) → RamSources (H.Bundle s)
  /-- The Keccak shape: its partitions and the counts of low and top instance coordinates. -/
  keccak : Shape → KeccakShape
  /-- The view of the GKR's tables on the committed data. -/
  view : (s : Shape) → OracleMap (H.Bundle s) (keccakTables (gkrShape (keccak s)) F128)
  /-- The partitions' record tables, which give the RAM endpoints of the routing pass. -/
  tables : (s : Shape) → Fin (keccak s).partitions.length → RecordTable
  /-- The honest prover's partition outputs at the low coordinates.
  `crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:282-291` -/
  honestOutputs : (s : Shape) → (Fin (keccak s).low → F128) → (H.Bundle s).Data →
    NativeOutputs (keccak s)
  /-- The honest prover's split values after the GKR.
  `crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:320-345` -/
  honestSplit : (s : Shape) → Claims (gkrShape (keccak s)) F128 →
    ((H.Bundle s).sum (keccakTables (gkrShape (keccak s)) F128)).Data → SplitTargets (keccak s)
  /-- The host's transcript after the native chain and the RAM draw. The host's transcript type
  is abstract, so the slot cannot compute it. -/
  afterNative : (s : Shape) → H.Transcript s → Option (NativeRouted (keccak s)) → H.Transcript s
  /-- The result of the record link exchange. -/
  Recorded : Shape → Type
  /-- The protocol spec of the record link exchange. -/
  linkSpec : Shape → OracleProtocolSpec
  /-- Every challenge of the record link exchange is a uniform draw. -/
  linkUniform : ∀ s, Choreo.HasUniformChallenges (linkSpec s)
  /-- **The exchange before `memory.bytecode`**: each partition's record link draw, then its
  address.
  `crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records` -/
  links : (s : Shape) → H.Instance s → H.Transcript s → H.Draws s .bytecode →
    StageExchange (H.Bundle s) (H.Route s) (Recorded s × H.Transcript s) (linkSpec s)
  /-- The early port addresses, one per partition, from the record link exchange. -/
  portAddresses : (s : Shape) → Recorded s → List (H.PortAddress s)
  /-- **The partitions' early members of `memory.bytecode`.**
  `crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::early_members` -/
  earlyMembers : (s : Shape) → H.Instance s → Option (NativeRouted (keccak s)) → Recorded s →
    H.Draws s .bytecode → List (HostedClaim (H.Bundle s))
  /-- The partitions' record endpoint claims over the table of `reduce.cycles`.
  `crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::finish`, `:293-298` -/
  recordClaims : (s : Shape) → H.Instance s → Recorded s → H.Draws s .reduce →
    List (Reduce.Cycles.TensorClaim (H.table s))
  /-- **A routed claim of the native chain as a tensor claim** over the table of `reduce.cycles`:
  the reads of the corner's committed checkpoint or flag columns at the claim's point.
  `crates/binary-jolt-verifier/src/stages/link/keccak.rs:258` (`flag_claims`), `:334`
  (`checkpoint_claim`) -/
  routedClaim : (s : Shape) → RoutedClaim (keccak s) → Reduce.Cycles.TensorClaim (H.table s)
  /-- **The Keccak term of the advice coverage equation** at a cycle point: the partitions'
  flag link counts.
  `crates/binary-jolt-verifier/src/stages/router/cycles/ports/coverage.rs:20`
  (`check_port_advice_coverage`) -/
  adviceCount : (s : Shape) → H.Instance s → (H.Bundle s).Data → (Fin s.core.logT → F128) →
    F128
  /-- The Keccak port families. -/
  portIds : Shape → List Ports.PortId
  /-- The ledger rows of the record link draws. -/
  linkEvents : Shape → List Ledger.Full.Event
  /-- The relation of the Keccak component on the committed data: each record's post-state is
  the Keccak-f permutation of its pre-state, and the RAM reads and writes are the records'. -/
  Relation : (s : Shape) → H.Instance s → (H.Bundle s).Data → Prop

namespace KeccakParts

variable {H : HostObjects} (C : KeccakParts H)

/-- **The Keccak tensor claims of `reduce.cycles`**: the record endpoint claims, then the routed
claims of the native chain in Rust's order. Without a draw Rust has failed already, and there is
no routed claim.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::finish`, `:302`
(`prepend_record_claims`),
`stages/reduce/cycles/family/claims.rs::FamilyClaims::extend_keccak` -/
def cycleClaims (s : Shape) (i : H.Instance s) (e : Option (NativeRouted (C.keccak s)))
    (r : C.Recorded s) (v : H.Draws s .reduce) : List (Reduce.Cycles.TensorClaim (H.table s)) :=
  C.recordClaims s i r v ++ ((e.map NativeRouted.routed).getD []).map (C.routedClaim s)

/-- **The protocol of the exchange before `spartan.outer`**: the native chain, then the empty
step that returns the host's transcript. Rust fixes the GKR's packing and product points
(`crates/binary-jolt-keccak-gkr/src/transcript.rs:130`, `product_point`). -/
abbrev nativeSpec (s : Shape) : OracleProtocolSpec :=
  FreeM.append (nativeChainSpec (C.keccak s) ghashParams) fun _ => OracleProtocolSpec.done

/-- Every challenge of the exchange before `spartan.outer` is a uniform draw. -/
instance nativeSpec_uniform (s : Shape) : Choreo.HasUniformChallenges (C.nativeSpec s) :=
  @Choreo.HasUniformChallenges.append _ _ (nativeChainSpec_uniform _ _) fun _ => inferInstance

/-- **The exchange before `spartan.outer`**: the native chain on the host's data
(`nativeChain`), whose result is the RAM draw with the routed claims, then the host's transcript
after it. The route plays no part.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:173-181` -/
def native (s : Shape) (t : H.Transcript s) :
    StageExchange (H.Bundle s) (H.Route s) (Option (NativeRouted (C.keccak s)) × H.Transcript s)
      (C.nativeSpec s) where
  uniform := C.nativeSpec_uniform s
  protocol _ :=
    (nativeChain (C.keccak s) ghashParams (C.view s) (C.tables s) (C.honestOutputs s)
      (C.honestSplit s)).bind fun r => Choreo.done (r, C.afterNative s t r) (OracleMap.id _)
  public_eq _ _ := rfl

/-- **The ledger rows of the exchange before `spartan.outer`**: the native chain's rows, then
the RAM row. These are the ledger's rows where the chain shares no tick with the exponent forest
(`Ledger.Full.FullShape.keccakEvents`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:173-181` (`read_body`) -/
def nativeEvents (s : Shape) : List Ledger.Full.Event :=
  (C.keccak s).nativeEvents ++ (C.keccak s).ramEvents

/-- **The rows price the exchange before `spartan.outer` exactly.** The native chain is priced by
`nativeChain_exactlyPricedBy`, and the empty step after it draws nothing. Rust draws the product
point from a set of $2^{128} - 2^{64}$ elements, so the GKR's product draws are priced.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:130` (`product_point`) -/
theorem native_exactlyPricedBy (s : Shape) :
    ExactlyPricedBy (C.nativeEvents s) (C.nativeSpec s) := by
  have run := ExactlyPricedBy.append
    (nativeChain_exactlyPricedBy (C.keccak s) ghashParams
      (lt_of_lt_of_le (by norm_num) Piop.Keccak.Concrete.productPoints_card))
    fun _ => exactlyPricedBy_done
  rw [List.append_nil] at run
  exact run

/-- **The Xkeccak slot contents where its flag is on and the Keccak family has records.** -/
def contents : SlotContents H where
  spec s
    | .beforeOuter => C.nativeSpec s
    | .beforeSlots => OracleProtocolSpec.done
    | .afterCycles => OracleProtocolSpec.done
    | .beforeBytecode => C.linkSpec s
  specUniform s
    | .beforeOuter => C.nativeSpec_uniform s
    | .beforeSlots => inferInstance
    | .afterCycles => inferInstance
    | .beforeBytecode => C.linkUniform s
  Early s := Option (NativeRouted (C.keccak s))
  beforeOuter s _ t _ := C.native s t
  outerMembers _ _ _ _ := []
  Registered _ := Unit
  beforeSlots _ _ _ t _ := .skip ((), t)
  closingDraw _ _ := none
  registrations s _ e _ := ramRegistrations (C.ramSources s) (e.map NativeRouted.draw)
  adviceCount := C.adviceCount
  portIds := C.portIds
  Certified _ := Unit
  afterCycles _ _ _ _ t _ := .skip ((), t)
  cycleExports _ _ := []
  Recorded := C.Recorded
  beforeBytecode s i _ _ _ t v := C.links s i t v
  portAddresses := C.portAddresses
  bytecodeMembers s i e _ _ r v := C.earlyMembers s i e r v
  cycleClaims s i e _ _ r v := C.cycleClaims s i e r v
  events s
    | .beforeOuter => C.nativeEvents s
    | .beforeSlots => []
    | .afterCycles => []
    | .beforeBytecode => C.linkEvents s

/-- **Replay of Xkeccak (unproved).** Where Xkeccak is on, the core identities and the relation of
the Keccak component make the Keccak steps valid on the decoded run. No module proves it, as for
the other add-ons (`CarrylessParts.semantics`). -/
def Replay : Prop :=
  ∀ s, Addon.xkeccak.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    C.Relation s i d → AddonStepValid H.sup .xkeccak (H.semantic s i d) (H.decodeRun s i d)

/-- **The identities of Xkeccak**: where Xkeccak is on, the relation of the Keccak component
holds on the committed data. `replay` is the unproved `Replay`. -/
def semantics
    (replay : C.Replay) :
    ExtensionSemantics H where
  addon := .xkeccak
  Identities s i d := Addon.xkeccak.enabled s.configuration = true → C.Relation s i d
  identities_of_disabled _ _ _ off on := absurd (off.symm.trans on) Bool.false_ne_true
  replay s on i d core ids := replay s on i d core (ids on)

/-- **Where the Xkeccak slots run**: Xkeccak is on and the Keccak family has records. The stages
`keccakNative`, `keccakRam` and `keccakRecords` run only there.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:114-119` -/
def runs (s : Shape) : Bool :=
  Addon.xkeccak.enabled s.configuration && familyOccupied s .keccak

/-- **Xkeccak as add-on slots.** Its contents are `contents` where the slots run (`runs`) and
nothing elsewhere. -/
def slots
    (replay : C.Replay) :
    ExtensionSlots H where
  semantics := C.semantics replay
  contents := gatedContents runs C.contents
  disabled_empty s off := gatedContents_empty _ C.contents s <| by
    rw [runs, show Addon.xkeccak.enabled s.configuration = false from off, Bool.false_and]

/-- **Xkeccak gives `router.cycles` no provider.** Its RAM gathers are read by `router.slots`
only, so the cycle join reads nothing of Xkeccak. -/
theorem slots_cycleProviders
    (replay : C.Replay)
    (s : Shape) (i : H.Instance s) (e : (C.slots replay).contents.Early s)
    (r : (C.slots replay).contents.Registered s) :
    (C.slots replay).contents.cycleProviders s i e r = [] := by
  simp only [slots, SlotContents.cycleProviders, registeredProviders, gatedContents]
  split
  · exact ramRegistrations_providers _ _
  · rfl

end KeccakParts

end BinaryJoltQed.Piop.Composition.Full.Spine
