import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Terms
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.LayoutCycle
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.LayoutAddress

/-!
# The reader laws of a linked family over its layouts

A linked Keccak partition and a linked Xbigint class take their reader laws as one premise,
`ReaderLaws`. This file builds both linked families over `PortedGeometry.ofLayouts` and proves
their reader laws from the plan's laws. So their terms agree with no reader premise.

The plan's laws stay premises. `PortedPlan.LayoutLaws` collects those of the record members:
the plan lists the members' reads, aliased keys share their linear part, a direct head carries
nothing, a tile selector is its tile, and a routed port has words. The link members add one law
each: the plan lists `LinkAddr`'s reads, and an Xbigint class reads the link cycle.

## Main definitions

* `PortedPlan.LayoutLaws`: the plan's laws that the record members need.
* `LinkedKeccak.onLayouts`, `LinkedBigint.onLayouts`: the linked families over the layouts.

## Main statements

* `LinkedKeccak.onLayouts_readerLaws`, `LinkedBigint.onLayouts_readerLaws`: their reader laws.
* `LinkedKeccak.onLayouts_familyTermsAgree`, `LinkedBigint.onLayouts_familyTermsAgree`: their
  claims agree in the batch, with no reader premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId KeccakPortRecord BigintPortRecord)
open Memory.Read.Epoch1 (Endpoint)
open General

/-- **The plan's laws that the record members need**, the premises of
`ofLayouts_fieldsOpenColumns`.

How to read it. `lists`: the plan lists every read the members use. `aliases`: keys in one
group share their linear part, and a skipped key has none. `heads`: a head entry that is a
direct read carries nothing. `tiles`: a tile selector is its tile. `routed`: a routed port has
words.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
structure PortedPlan.LayoutLaws {O : OracleBundle} {laneBits recordBits flavours ports : ℕ}
    (plan : PortedPlan recordBits flavours ports) (layouts : PortedLayouts ports)
    (points : PortedPoints) (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
    (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
    (selector : O.Data → Fin flavours → Vertex recordBits → F128)
    (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128) : Prop where
  /-- The plan lists every read the members use. -/
  lists : plan.ListsReads layouts words routes
  /-- Keys in one group share their linear part, and a skipped key has none. -/
  aliases : ∀ data draws, AliasesShareLinearParts plan.constantRead plan.aliasClass
    (plan.candidateReads layouts words routes)
    (layouts.keyLinear points plan.origin words routes (selector data) (increment data)
      (indicator data) draws)
  /-- A head entry that is a direct read carries nothing. -/
  heads : plan.DirectHeadsLaneFree layouts
  /-- A tile selector is its tile. -/
  tiles : ∀ f table, plan.source f = .tile table → ∀ data, selector data f = table
  /-- A routed port has words. -/
  routed : ∀ f π, routes f π = true → 0 < words f π

variable {O : OracleBundle} {S : Type}

/-! ### A linked Keccak partition -/

section Keccak

variable {sponge : Bool} (called : Fin 2 → Bool) (capacity : ℕ)
  (records : O.Data → List KeccakPortRecord) (bitPoint : Fin 6 → F128)
  (endpoints : S → List Endpoint) (layouts : PortedLayouts (keccakPortCount sponge))
  (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex (keccakRecordBits capacity) → ℕ → F128)
  (plan : PortedPlan (keccakRecordBits capacity) 2 (keccakPortCount sponge)) (pointBits : ℕ)
  (claims : PortedClaims S)
  (degrees : PortedDegrees (keccakLaneBits sponge called) (keccakRecordBits capacity))

/-- The layout geometry of a Keccak partition, on general indicator columns. -/
local notation "keccakLayoutGeometry" => PortedGeometry.ofLayouts (S := S) layouts points
  indicator (keccakWords sponge called) (keccakRoutes sponge called)
  (fun data => keccakSelector (records data)) (fun data => keccakIncrement sponge bitPoint
    (records data)) plan pointBits claims degrees

/-- **A linked Keccak partition over its layouts.** Its geometry is `ofLayouts` on the committed
indicator columns. Its `LinkAddr` member keeps the router's part of `address` and reads its
columns and readers from the layouts.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
def LinkedKeccak.onLayouts
    (laws : (keccakDescriptor sponge called capacity records bitPoint endpoints
      keccakLayoutGeometry).DegreeLaws)
    (address : LinkAddressReads O S (keccakRecordBits capacity)) : LinkedKeccak O S sponge where
  called := called
  capacity := capacity
  records := records
  bitPoint := bitPoint
  endpoints := endpoints
  geometry := keccakLayoutGeometry
  laws := laws
  address := address.onLayouts (laneBits := keccakLaneBits sponge called) layouts points
    indicator (keccakWords sponge called) (keccakRoutes sponge called)
    (fun data => keccakSelector (records data)) plan

/-- **The reader laws of a linked Keccak partition over its layouts.**

Why each premise is there:
* `planLaws`: the plan's laws that the record members need.
* `addressLists`: the plan lists every read of `LinkAddr`. -/
theorem LinkedKeccak.onLayouts_readerLaws
    (laws : (keccakDescriptor sponge called capacity records bitPoint endpoints
      keccakLayoutGeometry).DegreeLaws)
    (address : LinkAddressReads O S (keccakRecordBits capacity))
    (planLaws : plan.LayoutLaws (laneBits := keccakLaneBits sponge called) layouts points indicator
      (keccakWords sponge called) (keccakRoutes sponge called) (fun data => keccakSelector (records data))
      (fun data => keccakIncrement sponge bitPoint (records data)))
    (addressLists : plan.ListsLinkAddress layouts (keccakWords sponge called)
      (keccakRoutes sponge called) address) :
    (LinkedKeccak.onLayouts called capacity records bitPoint endpoints layouts points indicator
      plan pointBits claims degrees laws address).ReaderLaws where
  opens := ofLayouts_fieldsOpenColumns _ _ pointBits claims degrees planLaws.lists
    planLaws.aliases planLaws.heads planLaws.tiles planLaws.routed
  address := address.onLayouts_opensLinkAddress layouts points indicator _ _ _ _ _ _ plan
    pointBits claims degrees addressLists planLaws.aliases

variable (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)

/-- **A linked Keccak partition over its layouts agrees on terms**, with no reader premise.

Why each premise is there:
* `planLaws`, `addressLists`: the plan's laws, as in `onLayouts_readerLaws`.
* `listed`, `named`: the batch runs the partition's linked contract under its name. -/
theorem LinkedKeccak.onLayouts_familyTermsAgree
    (laws : (keccakDescriptor sponge called capacity records bitPoint endpoints
      keccakLayoutGeometry).DegreeLaws)
    (address : LinkAddressReads O S (keccakRecordBits capacity))
    (planLaws : plan.LayoutLaws (laneBits := keccakLaneBits sponge called) layouts points indicator
      (keccakWords sponge called) (keccakRoutes sponge called) (fun data => keccakSelector (records data))
      (fun data => keccakIncrement sponge bitPoint (records data)))
    (addressLists : plan.ListsLinkAddress layouts (keccakWords sponge called)
      (keccakRoutes sponge called) address)
    (listed : PortId.keccak sponge ∈ ids)
    (named : contracts (.keccak sponge) = (LinkedKeccak.onLayouts called capacity records
      bitPoint endpoints layouts points indicator plan pointBits claims degrees laws
      address).contract) :
    FamilyTermsAgree contracts ids native preceding statement (.keccak sponge) :=
  (LinkedKeccak.onLayouts called capacity records bitPoint endpoints layouts points indicator
    plan pointBits claims degrees laws address).familyTermsAgree contracts ids native preceding
    statement (LinkedKeccak.onLayouts_readerLaws called capacity records bitPoint endpoints
      layouts points indicator plan pointBits claims degrees laws address planLaws addressLists)
    listed named

end Keccak

/-! ### A linked Xbigint class -/

section Bigint

variable {flavour : Fin 10} (capacity live : ℕ)
  (records : O.Data → List (BigintPortRecord flavour)) (bitPoint : Fin 6 → F128)
  (endpoints : S → List Endpoint) (layouts : PortedLayouts (bigintPortCount flavour))
  (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex (bigintRecordBits capacity) → ℕ → F128)
  (plan : PortedPlan (bigintRecordBits capacity) 1 (bigintPortCount flavour)) (pointBits : ℕ)
  (claims : PortedClaims S)
  (degrees : PortedDegrees (bigintLaneBits flavour) (bigintRecordBits capacity))

/-- The layout geometry of an Xbigint class, on general indicator columns. -/
local notation "bigintLayoutGeometry" => PortedGeometry.ofLayouts (S := S) layouts points
  indicator (bigintWords flavour) (bigintRoutes flavour) (fun _ => bigintSelector live)
  (fun data => bigintIncrement flavour bitPoint (records data)) plan pointBits claims degrees

/-- **A linked Xbigint class over its layouts.** Its geometry is `ofLayouts` on the committed
indicator columns. Its `LinkAddr` member keeps the router's part of `address`, and its
`LinkWeights` member the router's part of `weights`. Both read their columns and readers from
the layouts.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
def LinkedBigint.onLayouts
    (laws : (bigintDescriptor flavour capacity live records bitPoint endpoints
      bigintLayoutGeometry).DegreeLaws)
    (address : LinkAddressReads O S (bigintRecordBits capacity))
    (weights : ClassLinkReads O S (bigintRecordBits capacity)) : LinkedBigint O S flavour where
  capacity := capacity
  live := live
  records := records
  bitPoint := bitPoint
  endpoints := endpoints
  geometry := bigintLayoutGeometry
  laws := laws
  address := address.onLayouts (laneBits := bigintLaneBits flavour) layouts points indicator
    (bigintWords flavour) (bigintRoutes flavour) (fun _ => bigintSelector live) plan
  weights := layouts.classLinkReads (laneBits := bigintLaneBits flavour) points indicator
    (bigintWords flavour) (bigintRoutes flavour) plan weights.linkPoint weights.tile
    weights.weight

/-- **The reader laws of a linked Xbigint class over its layouts.**

Why each premise is there:
* `planLaws`: the plan's laws that the record members need.
* `addressLists`: the plan lists every read of `LinkAddr`.
* `linkable`: the plan reads the link cycle. The batch has a class link, since this class has
  one; the class's selector is its live tile; it is not a straddle family. -/
theorem LinkedBigint.onLayouts_readerLaws
    (laws : (bigintDescriptor flavour capacity live records bitPoint endpoints
      bigintLayoutGeometry).DegreeLaws)
    (address : LinkAddressReads O S (bigintRecordBits capacity))
    (weights : ClassLinkReads O S (bigintRecordBits capacity))
    (planLaws : plan.LayoutLaws (laneBits := bigintLaneBits flavour) layouts points indicator
      (bigintWords flavour) (bigintRoutes flavour) (fun _ => bigintSelector live)
      (fun data => bigintIncrement flavour bitPoint (records data)))
    (addressLists : plan.ListsLinkAddress layouts (bigintWords flavour) (bigintRoutes flavour)
      address)
    (linkable : (plan.linked && plan.tiled && !plan.shape.straddle) = true) :
    (LinkedBigint.onLayouts capacity live records bitPoint endpoints layouts points indicator
      plan pointBits claims degrees laws address weights).ReaderLaws where
  opens := ofLayouts_fieldsOpenColumns _ _ pointBits claims degrees planLaws.lists
    planLaws.aliases planLaws.heads planLaws.tiles planLaws.routed
  address := address.onLayouts_opensLinkAddress layouts points indicator _ _ _ _ _ _ plan
    pointBits claims degrees addressLists planLaws.aliases
  cycle := classLinkReads_opensLinkCycle layouts points indicator _ _ _ _ _ _ plan pointBits
    claims degrees linkable planLaws.aliases _ _ _

variable (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)

/-- **A linked Xbigint class over its layouts agrees on terms**, with no reader premise.

Why each premise is there:
* `planLaws`, `addressLists`, `linkable`: the plan's laws, as in `onLayouts_readerLaws`.
* `listed`, `named`: the batch runs the class's linked contract under its name. -/
theorem LinkedBigint.onLayouts_familyTermsAgree
    (laws : (bigintDescriptor flavour capacity live records bitPoint endpoints
      bigintLayoutGeometry).DegreeLaws)
    (address : LinkAddressReads O S (bigintRecordBits capacity))
    (weights : ClassLinkReads O S (bigintRecordBits capacity))
    (planLaws : plan.LayoutLaws (laneBits := bigintLaneBits flavour) layouts points indicator
      (bigintWords flavour) (bigintRoutes flavour) (fun _ => bigintSelector live)
      (fun data => bigintIncrement flavour bitPoint (records data)))
    (addressLists : plan.ListsLinkAddress layouts (bigintWords flavour) (bigintRoutes flavour)
      address)
    (linkable : (plan.linked && plan.tiled && !plan.shape.straddle) = true)
    (listed : PortId.bigint flavour ∈ ids)
    (named : contracts (.bigint flavour) = (LinkedBigint.onLayouts capacity live records
      bitPoint endpoints layouts points indicator plan pointBits claims degrees laws address
      weights).contract) :
    FamilyTermsAgree contracts ids native preceding statement (.bigint flavour) :=
  (LinkedBigint.onLayouts capacity live records bitPoint endpoints layouts points indicator plan
    pointBits claims degrees laws address weights).familyTermsAgree contracts ids native
    preceding statement (LinkedBigint.onLayouts_readerLaws capacity live records bitPoint
      endpoints layouts points indicator plan pointBits claims degrees laws address weights
      planLaws addressLists linkable) listed named

end Bigint

end BinaryJoltQed.Piop.Reduce.Ports.Ported
