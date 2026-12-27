import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Readers
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.PlannedLists

/-!
# The reader laws of a linked family whose plan comes from one read plan

`Link/Readers.lean` proves the reader laws of a linked Keccak partition and a linked Xbigint
class from the plan's laws. This file builds the plan from one read plan (`PortedPlan.ofReadPlan`)
and the `LinkAddr` member from the same read plan (`LinkAddressReads.withReadPlan`). Then most of
those laws hold by the lemmas of `Link/ReadPlan.lean` and `Link/PlannedLists.lean`.

What stays a premise: aliased keys share their linear part, the family is not a straddle family,
and each flag selector of the link names a sent flag. The plan lists the members' reads with
no premise. An Xbigint class also needs the batch's class-link flag.

The router fixes each family's link terms: a Keccak partition's are its lowering's active pairs
under their flags, and an Xbigint class's are its used registers under the live tile. The last
statements build the `LinkAddr` and `LinkWeights` members on those terms, with one link point and
the live tile, and drop the flag premise. The batch's class-link flag and the register count
stay inputs: both come from the whole batch's router links, which no family here carries.

## Main definitions

* `activePairs`, `flagLinkTerms`, `classLinkTerms`: the link terms that the router fixes.
* `LinkAddressReads.forBigintClass`, `ClassLinkReads.forBigintClass`: an Xbigint class's link
  members on them.

## Main statements

* `keccakRoutes_words`, `bigintRoutes_words`: a routed port has words.
* `bigint_lowersWrites`: an Xbigint class writes.
* `LinkedKeccak.onReadPlan_readerLaws`, `LinkedBigint.onReadPlan_readerLaws`: the reader laws.
* `LinkedKeccak.onReadPlan_familyTermsAgree`, `LinkedBigint.onReadPlan_familyTermsAgree`: their
  claims agree in the batch.
* `flagLinkTerms_followsLink`, `classLinkTerms_followsLink`: the terms follow the router link.
* `LinkedKeccak.onRouter_readerLaws`, `LinkedBigint.onRouter_readerLaws`: the reader laws on the
  router's terms, with no flag premise.
* `LinkedBigint.onRouter_followsLink`: an Xbigint class's two link members share the router's
  link point and the live tile.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId KeccakPortRecord BigintPortRecord keccakFlavour)
open Memory.Read.Epoch1 (Endpoint)
open General

/-- **A written port of a Keccak flavour has words.** It holds for each flavour's port list, by
computation.

`crates/binary-jolt-isa/src/ports.rs::PortCall::ports` -/
theorem keccakPorts_words : ∀ (sponge : Bool) (f : Fin 2) (π : Fin (keccakPortCount sponge)),
    ((((keccakFlavour sponge f).ports[(π : ℕ)]?).map fun port => port.direction.writes).getD
      false) = true →
    0 < (((keccakFlavour sponge f).ports[(π : ℕ)]?).map fun port => port.words).getD 0 := by
  decide

/-- **A routed Keccak port has words.** A port with an output view is a port of an active
flavour, and every port of a Keccak flavour has words.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new` -/
theorem keccakRoutes_words (sponge : Bool) (called : Fin 2 → Bool) (f : Fin 2)
    (π : Fin (keccakPortCount sponge)) (h : keccakRoutes sponge called f π = true) :
    0 < keccakWords sponge called f π := by
  unfold keccakRoutes at h
  unfold keccakWords
  cases hc : called f
  · simp [hc] at h
  · simp only [hc, Bool.true_and, ite_true] at h ⊢
    exact keccakPorts_words sponge f π h

/-- **A routed Xbigint port has words.** Every port of an Xbigint call holds one 256-bit integer.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new` -/
theorem bigintRoutes_words (flavour : Fin 10) (f : Fin 1) (π : Fin (bigintPortCount flavour))
    (_h : bigintRoutes flavour f π = true) : 0 < bigintWords flavour f π := by
  revert f π
  revert flavour
  decide

/-- **An Xbigint class writes**: its result port has an output view and words.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::writes` -/
theorem bigint_lowersWrites (flavour : Fin 10) :
    lowersWrites (bigintWords flavour) (bigintRoutes flavour) = true := by
  revert flavour
  decide

variable {O : OracleBundle} {S : Type}

/-! ### The link terms that the router fixes -/

section RouterTerms

variable {flavours ports : ℕ}

/-- **The active pairs of a lowering**: each `(flavour, port)` whose port has words. Flavours
come in flag order, then each flavour's ports in order. A flavour that is not called has no
words, so it adds no pair.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::active` -/
def activePairs (words : Fin flavours → Fin ports → ℕ) : List (ℕ × ℕ) :=
  (List.finRange flavours).flatMap fun f =>
    ((List.finRange ports).filter fun π => 0 < words f π).map
      fun (π : Fin ports) => ((f : ℕ), (π : ℕ))

/-- **The terms of a flag link**: each active pair's port under its flavour's flag, in Rust's
order.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape` -/
def flagLinkTerms (words : Fin flavours → Fin ports → ℕ) : List (Fin ports × LinkSelector) :=
  (List.finRange flavours).flatMap fun f =>
    ((List.finRange ports).filter fun π => 0 < words f π).map fun π => (π, LinkSelector.flag f)

/-- **The terms of a class link**: the first `registers` ports, each under the live tile.
`registers` is the number of the class's used registers, which come first in port order.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape`,
`crates/binary-jolt-verifier/src/claims/router_cycle/ports.rs::ClassLink` (its field `registers`) -/
def classLinkTerms (registers : ℕ) : List (Fin ports × LinkSelector) :=
  ((List.finRange ports).take registers).map fun π => (π, LinkSelector.live)

/-- **A `LinkAddr` member on the flag-link terms follows the router's flag link** over the
lowering's active pairs.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape` -/
theorem flagLinkTerms_followsLink {recordBits : ℕ} (router : LinkAddressReads O S recordBits)
    (reads : FamilyReadPlan ports) (layouts : PortedLayouts ports)
    (words : Fin flavours → Fin ports → ℕ) (constantRead : EndpointKey → Bool) :
    (router.withReadPlan (flagLinkTerms words) reads layouts words constantRead).FollowsLink
      (.flag (activePairs words)) := by
  simp only [LinkAddressReads.FollowsLink, LinkAddressReads.withReadPlan, RouterLink.terms,
    flagLinkTerms, activePairs, List.map_flatMap, List.map_map]
  rfl

/-- **Every flag of a flag link is sent**: a term's flavour has a port with words.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::active` -/
theorem flagLinkTerms_sent {recordBits : ℕ} (words : Fin flavours → Fin ports → ℕ) :
    ∀ term ∈ flagLinkTerms words, ∀ f, term.2 = .flag f →
      f ∈ sentFlags (FamilySelector.flags (recordBits := recordBits)).source words := by
  intro term hterm f hf
  simp only [flagLinkTerms, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq] at hterm
  obtain ⟨g, π, hπ, rfl⟩ := hterm
  cases hf
  unfold sentFlags
  refine List.mem_map.2 ⟨g, List.mem_filter.2 ⟨List.mem_finRange g, ?_⟩, rfl⟩
  simp only [FamilySelector.source, Bool.true_and, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨π, hπ⟩

/-- **A class link names no flag**: each of its terms is under the live tile. -/
theorem classLinkTerms_sent {recordBits : ℕ} (registers : ℕ)
    (source : Fin flavours → SelectorSource recordBits) (words : Fin flavours → Fin ports → ℕ) :
    ∀ term ∈ (classLinkTerms (ports := ports) registers), ∀ f, term.2 = .flag f →
      f ∈ sentFlags source words := by
  intro term hterm f hf
  simp only [classLinkTerms, List.mem_map] at hterm
  obtain ⟨π, -, rfl⟩ := hterm
  cases hf

/-- **A `LinkAddr` member on the class-link terms follows the router's class link**, when the
class has at most as many used registers as ports.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape` -/
theorem classLinkTerms_followsLink {recordBits : ℕ} (router : LinkAddressReads O S recordBits)
    (reads : FamilyReadPlan ports) (layouts : PortedLayouts ports)
    (words : Fin flavours → Fin ports → ℕ) (constantRead : EndpointKey → Bool) {registers : ℕ}
    (fits : registers ≤ ports) :
    (router.withReadPlan (classLinkTerms registers) reads layouts words constantRead).FollowsLink
      (.classLink registers) := by
  have vals : ((List.finRange ports).take registers).map (fun π : Fin ports => (π : ℕ)) =
      List.range registers := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left fits]
    · intro i _ _
      simp
  simp only [LinkAddressReads.FollowsLink, LinkAddressReads.withReadPlan, RouterLink.terms,
    classLinkTerms, List.map_map, ← vals]
  rfl

end RouterTerms

/-! ### A linked Keccak partition -/

section Keccak

variable {sponge : Bool} (called : Fin 2 → Bool) (capacity : ℕ)
  (records : O.Data → List KeccakPortRecord) (bitPoint : Fin 6 → F128)
  (endpoints : S → List Endpoint) (layouts : PortedLayouts (keccakPortCount sponge))
  (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex (keccakRecordBits capacity) → ℕ → F128)
  (reads : FamilyReadPlan (keccakPortCount sponge)) (constantRead : EndpointKey → Bool)
  (aliasClass : EndpointKey → Option ℕ) (pointBits : ℕ) (claims : PortedClaims S)
  (degrees : PortedDegrees (keccakLaneBits sponge called) (keccakRecordBits capacity))
  (router : LinkAddressReads O S (keccakRecordBits capacity))
  (terms : List (Fin (keccakPortCount sponge) × LinkSelector))

/-- The plan of a Keccak partition from its read plan. Its selectors are the committed flags. -/
local notation "keccakReadPlan" => PortedPlan.ofReadPlan (recordBits := keccakRecordBits capacity)
  reads layouts (keccakWords sponge called) (keccakRoutes sponge called) constantRead aliasClass
  FamilySelector.flags

/-- The layout geometry of a Keccak partition on the plan from its read plan. -/
local notation "keccakPlannedGeometry" => PortedGeometry.ofLayouts (S := S) layouts points
  indicator (keccakWords sponge called) (keccakRoutes sponge called)
  (fun data => keccakSelector (records data)) (fun data => keccakIncrement sponge bitPoint
    (records data)) keccakReadPlan pointBits claims degrees

/-- **The reader laws of a linked Keccak partition whose plan comes from one read plan.**

How to read it. The plan is `ofReadPlan` with flag selectors, and the `LinkAddr` member keeps
the router's parts with the read plan's address plans.

Why each premise is there:
* `laws`: the degree laws. At the scoped degrees (`keccakScopedDegrees`) they hold with no
  premise (`keccakDescriptor_scopedDegreeLaws`).
* `aliases`: keys in one group share their linear part, and a skipped key has none.
* `unstraddled`: a Keccak partition reads its byte addresses, so it is not a straddle family.
* `flags`: a flag selector of the link names a flag that the endpoint sends.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
theorem LinkedKeccak.onReadPlan_readerLaws
    (laws : (keccakDescriptor sponge called capacity records bitPoint endpoints
      keccakPlannedGeometry).DegreeLaws)
    (aliases : ∀ data draws, AliasesShareLinearParts constantRead aliasClass
      (PortedPlan.candidateReads keccakReadPlan layouts (keccakWords sponge called)
        (keccakRoutes sponge called))
      (layouts.keyLinear (laneBits := keccakLaneBits sponge called) points (reads.lowest / 8)
        (keccakWords sponge called)
        (keccakRoutes sponge called) (keccakSelector (records data))
        (keccakIncrement sponge bitPoint (records data)) (indicator data) draws))
    (unstraddled : reads.straddle = false)
    (flags : ∀ term ∈ terms, ∀ f, term.2 = .flag f →
      f ∈ sentFlags (FamilySelector.flags (recordBits := keccakRecordBits capacity)).source
        (keccakWords sponge called)) :
    (LinkedKeccak.onLayouts called capacity records bitPoint endpoints layouts points indicator
      keccakReadPlan pointBits claims degrees laws
      (router.withReadPlan terms reads layouts (keccakWords sponge called)
        constantRead)).ReaderLaws :=
  LinkedKeccak.onLayouts_readerLaws called capacity records bitPoint endpoints layouts points
    indicator _ pointBits claims degrees laws _
    { lists := PortedPlan.ofReadPlan_listsReads _ _ _ _ _ _ _
      aliases := aliases
      heads := PortedPlan.ofReadPlan_directHeadsLaneFree _ _ _ _ _ _ _
      tiles := fun _ _ h => nomatch h
      routed := fun f π h => keccakRoutes_words sponge called f π h }
    (PortedPlan.ofReadPlan_listsLinkAddress _ _ _ _ _ _ _ router terms unstraddled flags)

variable (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)

/-- **A linked Keccak partition whose plan comes from one read plan agrees on terms.**

Why each premise is there:
* `aliases`, `unstraddled`, `flags`: as in `onReadPlan_readerLaws`.
* `listed`, `named`: the batch runs the partition's linked contract under its name. -/
theorem LinkedKeccak.onReadPlan_familyTermsAgree
    (laws : (keccakDescriptor sponge called capacity records bitPoint endpoints
      keccakPlannedGeometry).DegreeLaws)
    (aliases : ∀ data draws, AliasesShareLinearParts constantRead aliasClass
      (PortedPlan.candidateReads keccakReadPlan layouts (keccakWords sponge called)
        (keccakRoutes sponge called))
      (layouts.keyLinear (laneBits := keccakLaneBits sponge called) points (reads.lowest / 8)
        (keccakWords sponge called)
        (keccakRoutes sponge called) (keccakSelector (records data))
        (keccakIncrement sponge bitPoint (records data)) (indicator data) draws))
    (unstraddled : reads.straddle = false)
    (flags : ∀ term ∈ terms, ∀ f, term.2 = .flag f →
      f ∈ sentFlags (FamilySelector.flags (recordBits := keccakRecordBits capacity)).source
        (keccakWords sponge called))
    (listed : PortId.keccak sponge ∈ ids)
    (named : contracts (.keccak sponge) = (LinkedKeccak.onLayouts called capacity records
      bitPoint endpoints layouts points indicator keccakReadPlan pointBits claims degrees laws
      (router.withReadPlan terms reads layouts (keccakWords sponge called)
        constantRead)).contract) :
    FamilyTermsAgree contracts ids native preceding statement (.keccak sponge) :=
  (LinkedKeccak.onLayouts called capacity records bitPoint endpoints layouts points indicator
    keccakReadPlan pointBits claims degrees laws
    (router.withReadPlan terms reads layouts (keccakWords sponge called)
      constantRead)).familyTermsAgree contracts ids native preceding statement
    (LinkedKeccak.onReadPlan_readerLaws called capacity records bitPoint endpoints layouts points
      indicator reads constantRead aliasClass pointBits claims degrees router terms laws
      aliases unstraddled flags) listed named

/-- **The reader laws of a linked Keccak partition whose link terms are the router's.** The
`LinkAddr` member takes the flag-link terms over the lowering's active pairs
(`flagLinkTerms_followsLink`), so no flag premise remains.

Why each premise is there: as in `onReadPlan_readerLaws`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape` -/
theorem LinkedKeccak.onRouter_readerLaws
    (laws : (keccakDescriptor sponge called capacity records bitPoint endpoints
      keccakPlannedGeometry).DegreeLaws)
    (aliases : ∀ data draws, AliasesShareLinearParts constantRead aliasClass
      (PortedPlan.candidateReads keccakReadPlan layouts (keccakWords sponge called)
        (keccakRoutes sponge called))
      (layouts.keyLinear (laneBits := keccakLaneBits sponge called) points (reads.lowest / 8)
        (keccakWords sponge called)
        (keccakRoutes sponge called) (keccakSelector (records data))
        (keccakIncrement sponge bitPoint (records data)) (indicator data) draws))
    (unstraddled : reads.straddle = false) :
    (LinkedKeccak.onLayouts called capacity records bitPoint endpoints layouts points indicator
      keccakReadPlan pointBits claims degrees laws
      (router.withReadPlan (flagLinkTerms (keccakWords sponge called)) reads layouts
        (keccakWords sponge called) constantRead)).ReaderLaws :=
  LinkedKeccak.onReadPlan_readerLaws called capacity records bitPoint endpoints layouts points
    indicator reads constantRead aliasClass pointBits claims degrees router _ laws
    aliases unstraddled (flagLinkTerms_sent _)

end Keccak

/-! ### A linked Xbigint class -/

section Bigint

variable {flavour : Fin 10} (capacity live : ℕ)
  (records : O.Data → List (BigintPortRecord flavour)) (bitPoint : Fin 6 → F128)
  (endpoints : S → List Endpoint) (layouts : PortedLayouts (bigintPortCount flavour))
  (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex (bigintRecordBits capacity) → ℕ → F128)
  (reads : FamilyReadPlan (bigintPortCount flavour)) (constantRead : EndpointKey → Bool)
  (aliasClass : EndpointKey → Option ℕ) (pointBits : ℕ) (claims : PortedClaims S)
  (degrees : PortedDegrees (bigintLaneBits flavour) (bigintRecordBits capacity))
  (router : LinkAddressReads O S (bigintRecordBits capacity))
  (terms : List (Fin (bigintPortCount flavour) × LinkSelector))
  (weights : ClassLinkReads O S (bigintRecordBits capacity))

/-- The plan of an Xbigint class from its read plan. Its selector is the public live tile. -/
local notation "bigintReadPlan" => PortedPlan.ofReadPlan (recordBits := bigintRecordBits capacity)
  reads layouts (bigintWords flavour) (bigintRoutes flavour) constantRead aliasClass
  (FamilySelector.tiles (bigintSelector live))

/-- The layout geometry of an Xbigint class on the plan from its read plan. -/
local notation "bigintPlannedGeometry" => PortedGeometry.ofLayouts (S := S) layouts points
  indicator (bigintWords flavour) (bigintRoutes flavour) (fun _ => bigintSelector live)
  (fun data => bigintIncrement flavour bitPoint (records data)) bigintReadPlan pointBits claims
  degrees

/-- **The reader laws of a linked Xbigint class whose plan comes from one read plan.**

How to read it. The plan is `ofReadPlan` with the live tile as its selector, and the `LinkAddr`
member keeps the router's parts with the read plan's address plans.

Why each premise is there:
* `laws`: the degree laws. At the scoped degrees (`bigintScopedDegrees`) they hold with no
  premise (`bigintDescriptor_scopedDegreeLaws`).
* `aliases`: keys in one group share their linear part, and a skipped key has none.
* `unstraddled`: an Xbigint class is not a straddle family.
* `hlinked`: the batch has a class link. Rust sets the flag when the router's class links are
  not empty, and this class has one.
* `flags`: a flag selector of the link names a sent flag. A tiled class sends no flag, so the
  link has no flag selector.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
theorem LinkedBigint.onReadPlan_readerLaws
    (laws : (bigintDescriptor flavour capacity live records bitPoint endpoints
      bigintPlannedGeometry).DegreeLaws)
    (aliases : ∀ data draws, AliasesShareLinearParts constantRead aliasClass
      (PortedPlan.candidateReads bigintReadPlan layouts (bigintWords flavour)
        (bigintRoutes flavour))
      (layouts.keyLinear (laneBits := bigintLaneBits flavour) points (reads.lowest / 8)
        (bigintWords flavour) (bigintRoutes flavour)
        (bigintSelector live) (bigintIncrement flavour bitPoint (records data)) (indicator data)
        draws))
    (unstraddled : reads.straddle = false) (hlinked : reads.linked = true)
    (flags : ∀ term ∈ terms, ∀ f, term.2 = .flag f →
      f ∈ sentFlags (FamilySelector.tiles
        (bigintSelector (recordBits := bigintRecordBits capacity) live)).source
        (bigintWords flavour)) :
    (LinkedBigint.onLayouts capacity live records bitPoint endpoints layouts points indicator
      bigintReadPlan pointBits claims degrees laws
      (router.withReadPlan terms reads layouts (bigintWords flavour) constantRead)
      weights).ReaderLaws :=
  LinkedBigint.onLayouts_readerLaws capacity live records bitPoint endpoints layouts points
    indicator _ pointBits claims degrees laws _ weights
    { lists := PortedPlan.ofReadPlan_listsReads _ _ _ _ _ _ _
      aliases := aliases
      heads := PortedPlan.ofReadPlan_directHeadsLaneFree _ _ _ _ _ _ _
      tiles := fun _ _ h _ => by cases h; rfl
      routed := fun f π h => bigintRoutes_words flavour f π h }
    (PortedPlan.ofReadPlan_listsLinkAddress _ _ _ _ _ _ _ router terms unstraddled flags)
    (PortedPlan.ofReadPlan_linkable _ _ _ _ _ _ _ Nat.one_pos hlinked unstraddled)

variable (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)

/-- **A linked Xbigint class whose plan comes from one read plan agrees on terms.**

Why each premise is there:
* `aliases`, `unstraddled`, `hlinked`, `flags`: as in `onReadPlan_readerLaws`.
* `listed`, `named`: the batch runs the class's linked contract under its name. -/
theorem LinkedBigint.onReadPlan_familyTermsAgree
    (laws : (bigintDescriptor flavour capacity live records bitPoint endpoints
      bigintPlannedGeometry).DegreeLaws)
    (aliases : ∀ data draws, AliasesShareLinearParts constantRead aliasClass
      (PortedPlan.candidateReads bigintReadPlan layouts (bigintWords flavour)
        (bigintRoutes flavour))
      (layouts.keyLinear (laneBits := bigintLaneBits flavour) points (reads.lowest / 8)
        (bigintWords flavour) (bigintRoutes flavour)
        (bigintSelector live) (bigintIncrement flavour bitPoint (records data)) (indicator data)
        draws))
    (unstraddled : reads.straddle = false) (hlinked : reads.linked = true)
    (flags : ∀ term ∈ terms, ∀ f, term.2 = .flag f →
      f ∈ sentFlags (FamilySelector.tiles
        (bigintSelector (recordBits := bigintRecordBits capacity) live)).source
        (bigintWords flavour))
    (listed : PortId.bigint flavour ∈ ids)
    (named : contracts (.bigint flavour) = (LinkedBigint.onLayouts capacity live records
      bitPoint endpoints layouts points indicator bigintReadPlan pointBits claims degrees laws
      (router.withReadPlan terms reads layouts (bigintWords flavour) constantRead)
      weights).contract) :
    FamilyTermsAgree contracts ids native preceding statement (.bigint flavour) :=
  (LinkedBigint.onLayouts capacity live records bitPoint endpoints layouts points indicator
    bigintReadPlan pointBits claims degrees laws
    (router.withReadPlan terms reads layouts (bigintWords flavour) constantRead)
    weights).familyTermsAgree contracts ids native preceding statement
    (LinkedBigint.onReadPlan_readerLaws capacity live records bitPoint endpoints layouts points
      indicator reads constantRead aliasClass pointBits claims degrees router terms weights laws
      aliases unstraddled hlinked flags) listed named

/-- **The `LinkAddr` reads of an Xbigint class as the router fixes them.** Its terms are the
first `registers` ports under the live tile, and its tile is the class's live tile. The other
parts are the router's, with the read plan's address plans.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape` -/
def LinkAddressReads.forBigintClass (registers : ℕ) : LinkAddressReads O S
    (bigintRecordBits capacity) :=
  ({ router with tile := bigintSelector live 0 } : LinkAddressReads O S
    (bigintRecordBits capacity)).withReadPlan (classLinkTerms registers) reads layouts
    (bigintWords flavour) constantRead

/-- **The `LinkWeights` reads of an Xbigint class as the router fixes them.** They share the
`LinkAddr` member's link point $r_{{\rm link},c}$, and their tile is the class's live tile.
`weight` is the sent weight $w_c$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_weights` -/
def ClassLinkReads.forBigintClass (weight : S → F128) :
    ClassLinkReads O S (bigintRecordBits capacity) :=
  layouts.classLinkReads (laneBits := bigintLaneBits flavour) points indicator
    (bigintWords flavour) (bigintRoutes flavour) bigintReadPlan router.linkPoint
    (bigintSelector live 0) weight

/-- **The reader laws of a linked Xbigint class whose link members are the router's.** Its
`LinkAddr` member takes the class-link terms and the live tile, and its `LinkWeights` member
shares the link point and the tile (`LinkedBigint.onRouter_followsLink`). No flag premise
remains.

Why each premise is there: as in `onReadPlan_readerLaws`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
theorem LinkedBigint.onRouter_readerLaws (registers : ℕ) (weight : S → F128)
    (laws : (bigintDescriptor flavour capacity live records bitPoint endpoints
      bigintPlannedGeometry).DegreeLaws)
    (aliases : ∀ data draws, AliasesShareLinearParts constantRead aliasClass
      (PortedPlan.candidateReads bigintReadPlan layouts (bigintWords flavour)
        (bigintRoutes flavour))
      (layouts.keyLinear (laneBits := bigintLaneBits flavour) points (reads.lowest / 8)
        (bigintWords flavour) (bigintRoutes flavour)
        (bigintSelector live) (bigintIncrement flavour bitPoint (records data)) (indicator data)
        draws))
    (unstraddled : reads.straddle = false) (hlinked : reads.linked = true) :
    (LinkedBigint.onLayouts capacity live records bitPoint endpoints layouts points indicator
      bigintReadPlan pointBits claims degrees laws
      (LinkAddressReads.forBigintClass capacity live layouts reads constantRead router registers)
      (ClassLinkReads.forBigintClass capacity live layouts points indicator reads constantRead
        aliasClass router weight)).ReaderLaws :=
  LinkedBigint.onReadPlan_readerLaws capacity live records bitPoint endpoints layouts points
    indicator reads constantRead aliasClass pointBits claims degrees _ _ _ laws
    aliases unstraddled hlinked (classLinkTerms_sent registers _ _)

/-- **The link members of an Xbigint class follow the router's class link.** The `LinkAddr`
member's terms are the link's terms, when the class has at most as many used registers as
ports. Both members read the router's link point, and both tiles are the class's live tile.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_weights` -/
theorem LinkedBigint.onRouter_followsLink (registers : ℕ) (weight : S → F128)
    (laws : (bigintDescriptor flavour capacity live records bitPoint endpoints
      bigintPlannedGeometry).DegreeLaws)
    (fits : registers ≤ bigintPortCount flavour) :
    let port := LinkedBigint.onLayouts capacity live records bitPoint endpoints layouts points
      indicator bigintReadPlan pointBits claims degrees laws
      (LinkAddressReads.forBigintClass capacity live layouts reads constantRead router registers)
      (ClassLinkReads.forBigintClass capacity live layouts points indicator reads constantRead
        aliasClass router weight)
    port.address.FollowsLink (.classLink registers) ∧
      port.weights.linkPoint = port.address.linkPoint ∧
      port.address.tile = bigintSelector live 0 ∧ port.weights.tile = bigintSelector live 0 :=
  ⟨classLinkTerms_followsLink (O := O) (S := S) (recordBits := bigintRecordBits capacity)
    { router with tile := bigintSelector live 0 } reads layouts (bigintWords flavour) constantRead
    fits, rfl, rfl, rfl⟩

end Bigint

end BinaryJoltQed.Piop.Reduce.Ports.Ported
