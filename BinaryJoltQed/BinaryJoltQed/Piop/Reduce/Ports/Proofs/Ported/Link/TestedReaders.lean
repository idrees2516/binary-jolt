import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.ReadPlanAliases
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.HeadClasses
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.PlannedReaders
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.LayoutCycle

/-!
# The reader laws of a family whose plan runs Rust's support and alias tests

`Link/PlannedReaders.lean` and `Link/LayoutCycle.lean` prove the reader laws of a linked family
from the plan's alias law, which they take as a premise. This file builds the plan with Rust's
tests: the support test `PortedLayouts.supportEmpty` and the alias test
`PortedLayouts.aliasIndex`, with Rust's head tests `PortedLayouts.headConstant` and
`PortedLayouts.headClass`. For that plan the alias law holds, so each result loses that premise.

## Main statements

* `PortedLayouts.aliasesShareLinearParts_tested`: the alias law of a read plan's shape under
  Rust's tests, with no premise.
* `LinkedKeccak.onTestedPlan_readerLaws`, `LinkedKeccak.onTestedPlan_familyTermsAgree`,
  `LinkedKeccak.onTestedRouter_readerLaws`: a linked Keccak partition.
* `LinkedBigint.onTestedPlan_readerLaws`, `LinkedBigint.onTestedPlan_familyTermsAgree`,
  `LinkedBigint.onTestedRouter_readerLaws`: a linked Xbigint class.
* `classLinkReads_opensLinkCycle_tested`: the link cycle readers of a layout geometry.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId KeccakPortRecord BigintPortRecord keccakFlavour)
open Memory.Read.Epoch1 (Endpoint)
open General

namespace PortedLayouts

variable {laneBits recordBits flavours ports : ℕ} (layouts : PortedLayouts ports)
  (points : PortedPoints) (origin : ℕ)
  (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
  (selector : Fin flavours → Vertex recordBits → F128)
  (increment : Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (draws : Fin layouts.mirrorDraws → F128)

/-- **The alias law of a read plan's shape under Rust's tests.** A skipped digit read has the
zero linear part, and the reads of one group share theirs. No premise remains: the head tests
are Rust's (`headClassesRight`), and every listed carry has a digit addend.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
theorem aliasesShareLinearParts_tested (reads : FamilyReadPlan ports)
    {places : List CyclePlace} {forms : ℕ} {flags : List ℕ} {cycleChunks : ℕ} :
    AliasesShareLinearParts (layouts.supportEmpty layouts.headConstant)
      (layouts.aliasIndex layouts.headClass)
      ((reads.shape layouts words routes).candidates places forms flags cycleChunks)
      (layouts.keyLinear points origin words routes selector increment indicator draws) :=
  layouts.aliasesShareLinearParts_of_readPlan points origin layouts.headConstant
    layouts.headClass words routes selector increment indicator draws reads
    (layouts.headClassesRight points origin)

end PortedLayouts

variable {O : OracleBundle} {S : Type}

/-! ### A linked Keccak partition -/

section Keccak

variable {sponge : Bool} (called : Fin 2 → Bool) (capacity : ℕ)
  (records : O.Data → List KeccakPortRecord) (bitPoint : Fin 6 → F128)
  (endpoints : S → List Endpoint) (layouts : PortedLayouts (keccakPortCount sponge))
  (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex (keccakRecordBits capacity) → ℕ → F128)
  (reads : FamilyReadPlan (keccakPortCount sponge)) (pointBits : ℕ) (claims : PortedClaims S)
  (degrees : PortedDegrees (keccakLaneBits sponge called) (keccakRecordBits capacity))
  (router : LinkAddressReads O S (keccakRecordBits capacity))
  (terms : List (Fin (keccakPortCount sponge) × LinkSelector))

/-- The plan of a Keccak partition from its read plan, with Rust's tests and flag selectors. -/
local notation "keccakTestedPlan" => PortedPlan.ofReadPlan
  (recordBits := keccakRecordBits capacity) reads layouts (keccakWords sponge called)
  (keccakRoutes sponge called) (layouts.supportEmpty layouts.headConstant)
  (layouts.aliasIndex layouts.headClass) FamilySelector.flags

/-- The layout geometry of a Keccak partition on that plan. -/
local notation "keccakTestedGeometry" => PortedGeometry.ofLayouts (S := S) layouts points
  indicator (keccakWords sponge called) (keccakRoutes sponge called)
  (fun data => keccakSelector (records data)) (fun data => keccakIncrement sponge bitPoint
    (records data)) keccakTestedPlan pointBits claims degrees

/-- **The reader laws of a linked Keccak partition whose plan runs Rust's tests.** This is
`LinkedKeccak.onReadPlan_readerLaws` with the alias law proved.

Why each premise is there:
* `unstraddled`: a Keccak partition reads its byte addresses, so it is not a straddle family.
* `flags`: a flag selector of the link names a flag that the endpoint sends.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
theorem LinkedKeccak.onTestedPlan_readerLaws
    (laws : (keccakDescriptor sponge called capacity records bitPoint endpoints
      keccakTestedGeometry).DegreeLaws)
    (unstraddled : reads.straddle = false)
    (flags : ∀ term ∈ terms, ∀ f, term.2 = .flag f →
      f ∈ sentFlags (FamilySelector.flags (recordBits := keccakRecordBits capacity)).source
        (keccakWords sponge called)) :
    (LinkedKeccak.onLayouts called capacity records bitPoint endpoints layouts points indicator
      keccakTestedPlan pointBits claims degrees laws
      (router.withReadPlan terms reads layouts (keccakWords sponge called)
        (layouts.supportEmpty layouts.headConstant))).ReaderLaws :=
  LinkedKeccak.onReadPlan_readerLaws called capacity records bitPoint endpoints layouts points
    indicator reads _ _ pointBits claims degrees router terms laws
    (fun _ draws => layouts.aliasesShareLinearParts_tested points _ _ _ _ _ _ draws reads)
    unstraddled flags

variable (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)

/-- **A linked Keccak partition whose plan runs Rust's tests agrees on terms.**

Why each premise is there:
* `unstraddled`, `flags`: as in `onTestedPlan_readerLaws`.
* `listed`, `named`: the batch runs the partition's linked contract under its name. -/
theorem LinkedKeccak.onTestedPlan_familyTermsAgree
    (laws : (keccakDescriptor sponge called capacity records bitPoint endpoints
      keccakTestedGeometry).DegreeLaws)
    (unstraddled : reads.straddle = false)
    (flags : ∀ term ∈ terms, ∀ f, term.2 = .flag f →
      f ∈ sentFlags (FamilySelector.flags (recordBits := keccakRecordBits capacity)).source
        (keccakWords sponge called))
    (listed : PortId.keccak sponge ∈ ids)
    (named : contracts (.keccak sponge) = (LinkedKeccak.onLayouts called capacity records
      bitPoint endpoints layouts points indicator keccakTestedPlan pointBits claims degrees laws
      (router.withReadPlan terms reads layouts (keccakWords sponge called)
        (layouts.supportEmpty layouts.headConstant))).contract) :
    FamilyTermsAgree contracts ids native preceding statement (.keccak sponge) :=
  (LinkedKeccak.onLayouts called capacity records bitPoint endpoints layouts points indicator
    keccakTestedPlan pointBits claims degrees laws
    (router.withReadPlan terms reads layouts (keccakWords sponge called)
      (layouts.supportEmpty layouts.headConstant))).familyTermsAgree contracts ids native
    preceding statement
    (LinkedKeccak.onTestedPlan_readerLaws called capacity records bitPoint endpoints layouts
      points indicator reads pointBits claims degrees router terms laws unstraddled flags)
    listed named

/-- **The reader laws of a linked Keccak partition on the router's terms, under Rust's tests.**
No alias or flag premise remains.

Why `unstraddled` is there: a Keccak partition is not a straddle family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape` -/
theorem LinkedKeccak.onTestedRouter_readerLaws
    (laws : (keccakDescriptor sponge called capacity records bitPoint endpoints
      keccakTestedGeometry).DegreeLaws)
    (unstraddled : reads.straddle = false) :
    (LinkedKeccak.onLayouts called capacity records bitPoint endpoints layouts points indicator
      keccakTestedPlan pointBits claims degrees laws
      (router.withReadPlan (flagLinkTerms (keccakWords sponge called)) reads layouts
        (keccakWords sponge called) (layouts.supportEmpty layouts.headConstant))).ReaderLaws :=
  LinkedKeccak.onTestedPlan_readerLaws called capacity records bitPoint endpoints layouts points
    indicator reads pointBits claims degrees router _ laws unstraddled (flagLinkTerms_sent _)

end Keccak

/-! ### A linked Xbigint class -/

section Bigint

variable {flavour : Fin 10} (capacity live : ℕ)
  (records : O.Data → List (BigintPortRecord flavour)) (bitPoint : Fin 6 → F128)
  (endpoints : S → List Endpoint) (layouts : PortedLayouts (bigintPortCount flavour))
  (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex (bigintRecordBits capacity) → ℕ → F128)
  (reads : FamilyReadPlan (bigintPortCount flavour)) (pointBits : ℕ) (claims : PortedClaims S)
  (degrees : PortedDegrees (bigintLaneBits flavour) (bigintRecordBits capacity))
  (router : LinkAddressReads O S (bigintRecordBits capacity))
  (terms : List (Fin (bigintPortCount flavour) × LinkSelector))
  (weights : ClassLinkReads O S (bigintRecordBits capacity))

/-- The plan of an Xbigint class from its read plan, with Rust's tests and the live tile. -/
local notation "bigintTestedPlan" => PortedPlan.ofReadPlan
  (recordBits := bigintRecordBits capacity) reads layouts (bigintWords flavour)
  (bigintRoutes flavour) (layouts.supportEmpty layouts.headConstant)
  (layouts.aliasIndex layouts.headClass) (FamilySelector.tiles (bigintSelector live))

/-- The layout geometry of an Xbigint class on that plan. -/
local notation "bigintTestedGeometry" => PortedGeometry.ofLayouts (S := S) layouts points
  indicator (bigintWords flavour) (bigintRoutes flavour) (fun _ => bigintSelector live)
  (fun data => bigintIncrement flavour bitPoint (records data)) bigintTestedPlan pointBits
  claims degrees

/-- **The reader laws of a linked Xbigint class whose plan runs Rust's tests.** This is
`LinkedBigint.onReadPlan_readerLaws` with the alias law proved.

Why each premise is there:
* `unstraddled`: an Xbigint class reads its byte addresses, so it is not a straddle family.
* `hlinked`: the batch has a class link, so the class reads the link cycle.
* `flags`: a flag selector of the link names a sent flag.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
theorem LinkedBigint.onTestedPlan_readerLaws
    (laws : (bigintDescriptor flavour capacity live records bitPoint endpoints
      bigintTestedGeometry).DegreeLaws)
    (unstraddled : reads.straddle = false) (hlinked : reads.linked = true)
    (flags : ∀ term ∈ terms, ∀ f, term.2 = .flag f →
      f ∈ sentFlags (FamilySelector.tiles
        (bigintSelector (recordBits := bigintRecordBits capacity) live)).source
        (bigintWords flavour)) :
    (LinkedBigint.onLayouts capacity live records bitPoint endpoints layouts points indicator
      bigintTestedPlan pointBits claims degrees laws
      (router.withReadPlan terms reads layouts (bigintWords flavour)
        (layouts.supportEmpty layouts.headConstant))
      weights).ReaderLaws :=
  LinkedBigint.onReadPlan_readerLaws capacity live records bitPoint endpoints layouts points
    indicator reads _ _ pointBits claims degrees router terms weights laws
    (fun _ draws => layouts.aliasesShareLinearParts_tested points _ _ _ _ _ _ draws reads)
    unstraddled hlinked flags

variable (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)

/-- **A linked Xbigint class whose plan runs Rust's tests agrees on terms.**

Why each premise is there:
* `unstraddled`, `hlinked`, `flags`: as in `onTestedPlan_readerLaws`.
* `listed`, `named`: the batch runs the class's linked contract under its name. -/
theorem LinkedBigint.onTestedPlan_familyTermsAgree
    (laws : (bigintDescriptor flavour capacity live records bitPoint endpoints
      bigintTestedGeometry).DegreeLaws)
    (unstraddled : reads.straddle = false) (hlinked : reads.linked = true)
    (flags : ∀ term ∈ terms, ∀ f, term.2 = .flag f →
      f ∈ sentFlags (FamilySelector.tiles
        (bigintSelector (recordBits := bigintRecordBits capacity) live)).source
        (bigintWords flavour))
    (listed : PortId.bigint flavour ∈ ids)
    (named : contracts (.bigint flavour) = (LinkedBigint.onLayouts capacity live records
      bitPoint endpoints layouts points indicator bigintTestedPlan pointBits claims degrees laws
      (router.withReadPlan terms reads layouts (bigintWords flavour)
        (layouts.supportEmpty layouts.headConstant))
      weights).contract) :
    FamilyTermsAgree contracts ids native preceding statement (.bigint flavour) :=
  (LinkedBigint.onLayouts capacity live records bitPoint endpoints layouts points indicator
    bigintTestedPlan pointBits claims degrees laws
    (router.withReadPlan terms reads layouts (bigintWords flavour)
      (layouts.supportEmpty layouts.headConstant))
    weights).familyTermsAgree contracts ids native preceding statement
    (LinkedBigint.onTestedPlan_readerLaws capacity live records bitPoint endpoints layouts points
      indicator reads pointBits claims degrees router terms weights laws unstraddled hlinked
      flags) listed named

/-- **The reader laws of a linked Xbigint class whose link members are the router's, under
Rust's tests.** No alias or flag premise remains.

Why each premise is there: as in `onTestedPlan_readerLaws`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
theorem LinkedBigint.onTestedRouter_readerLaws (registers : ℕ) (weight : S → F128)
    (laws : (bigintDescriptor flavour capacity live records bitPoint endpoints
      bigintTestedGeometry).DegreeLaws)
    (unstraddled : reads.straddle = false) (hlinked : reads.linked = true) :
    (LinkedBigint.onLayouts capacity live records bitPoint endpoints layouts points indicator
      bigintTestedPlan pointBits claims degrees laws
      (LinkAddressReads.forBigintClass capacity live layouts reads
        (layouts.supportEmpty layouts.headConstant) router registers)
      (ClassLinkReads.forBigintClass capacity live layouts points indicator reads
        (layouts.supportEmpty layouts.headConstant) (layouts.aliasIndex layouts.headClass)
        router weight)).ReaderLaws :=
  LinkedBigint.onTestedPlan_readerLaws capacity live records bitPoint endpoints layouts points
    indicator reads pointBits claims degrees _ _ _ laws unstraddled hlinked
    (classLinkTerms_sent registers _ _)

end Bigint

/-! ### The link cycle readers of a layout geometry -/

section Opens

variable {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports) (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool)
  (selector : O.Data → Fin flavours → Vertex recordBits → F128)
  (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (inWeight outWeight : S → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (reads : FamilyReadPlan ports) (familySelector : FamilySelector recordBits flavours)
  (pointBits : ℕ) (claims : PortedClaims S) (degrees : PortedDegrees laneBits recordBits)

/-- The plan from a read plan with Rust's tests. -/
local notation "testedPlan" => PortedPlan.ofReadPlan reads layouts words routes
  (layouts.supportEmpty layouts.headConstant) (layouts.aliasIndex layouts.headClass)
  familySelector

/-- **The link cycle readers of a layout geometry whose plan runs Rust's tests.** This is
`classLinkReads_opensLinkCycle` with the alias law proved.

Why `linkable` is there: the plan reads the link cycle only when the batch has a class link,
the selector is a live tile and the family is not a straddle family.

`ports/endpoint.rs::endpoint_values_for_verifier` -/
theorem classLinkReads_opensLinkCycle_tested
    (linkable : ((testedPlan).linked && (testedPlan).tiled &&
      !(testedPlan).shape.straddle) = true)
    (linkPoint : S → Fin recordBits → F128) (tile : Vertex recordBits → F128)
    (weight : S → F128) :
    (layouts.classLinkReads (laneBits := laneBits) points indicator words routes testedPlan
      linkPoint tile weight).OpensLinkCycle
      (PortedDescriptor.ofGeometry laneBits recordBits flavours ports words routes selector
        increment inWeight outWeight (PortedGeometry.ofLayouts layouts points indicator words
          routes selector increment testedPlan pointBits claims degrees)) :=
  classLinkReads_opensLinkCycle layouts points indicator words routes selector increment
    inWeight outWeight testedPlan pointBits claims degrees linkable
    (fun data draws => layouts.aliasesShareLinearParts_tested points _ words routes
      (selector data) (increment data) (indicator data) draws reads)
    linkPoint tile weight

end Opens

end BinaryJoltQed.Piop.Reduce.Ports.Ported
