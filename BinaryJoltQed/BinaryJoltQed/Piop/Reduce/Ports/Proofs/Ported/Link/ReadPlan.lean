import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.LayoutAddress
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.ReadPlan

/-!
# A plan built from one read plan lists every read of `LinkAddr`

Rust builds the field list and the `LinkAddr` products from one read plan. So every read that
`LinkAddr` multiplies is a read the field list walks. This file proves that for the Lean
constructors `PortedPlan.ofReadPlan` and `LinkAddressReads.withReadPlan`: the law
`PortedPlan.ListsLinkAddress` holds with two premises. The family is not a straddle family, and
each flag selector of the link names a sent flag.

## Main definitions

* `AddressPlanRead`: what a read of a byte-address monomial says about its digit.

## Main statements

* `AddressPlan.monomials_read`: every read of a byte-address monomial is an `AddressPlanRead`.
* `PortedPlan.ofReadPlan_listsLinkAddress`: the plan built from the read plan lists every read
  of the member built from it.
* `PortedPlan.ofReadPlan_tiled`: with at least one flavour, the plan is tiled exactly when its
  family-wide selector is tiles.
* `PortedPlan.ofReadPlan_linkable`: an unstraddled tiled family of a linked batch reads the link
  cycle.
* `PortedPlan.ofReadPlan_directHeadsLaneFree`: the plan's direct heads carry nothing.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **What a read of a byte-address monomial says about its digit.**

How to read it. A plain address read names a digit with a word read. A delta address read names a
digit whose delta read the endpoint reads. A carry read names a digit and carries its addend. A
generate read names a generating digit. A propagate read names a digit above a generating digit. -/
def AddressPlanRead (port : ℕ) (digits : List AddressDigit) : EndpointKey → Prop
  | .address p u δ => p = port ∧ ∃ h : u < digits.length,
      (δ = true → digits[u].delta = .read) ∧ (δ = false → digits[u].word = true)
  | .carry p c g a => p = port ∧ ∃ h : c < digits.length, a = digits[c].addend ∧
      (g = true → digits[c].generate = true) ∧
      (g = false → ∃ s < c, ∃ hs : s < digits.length, digits[s].generate = true)
  | _ => False

/-- **A read of a carry chain** is a carry read of a digit in the chain's range: a generate read
at the start and a propagate read above it. -/
theorem mem_carryKeys {port : ℕ} {digits : List AddressDigit} {start stop : ℕ}
    {key : EndpointKey} (mem : key ∈ carryKeys port digits start stop) :
    ∃ c, start ≤ c ∧ c < stop ∧ ∃ h : c < digits.length,
      key = .carry port c (decide (c = start)) digits[c].addend := by
  unfold carryKeys at mem
  split_ifs at mem with fits
  · obtain ⟨read, inZip, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp inZip
    simp only [List.length_zip, List.length_range', List.length_take, List.length_drop] at hi
    refine ⟨start + i, by omega, by omega, by omega, ?_⟩
    simp [List.getElem_zip, List.getElem_range']
  · simp at mem

/-- **The reads of a carry chain from a generating digit** are `AddressPlanRead`s. -/
theorem carryKeys_read {port : ℕ} {digits : List AddressDigit} {start stop : ℕ}
    (hstart : start < digits.length) (generates : digits[start].generate = true) :
    ∀ key ∈ carryKeys port digits start stop, AddressPlanRead port digits key := by
  intro key mem
  obtain ⟨c, hle, _, hc, rfl⟩ := mem_carryKeys mem
  refine ⟨rfl, hc, rfl, fun hg => ?_, fun hg => ⟨start, ?_, hstart, generates⟩⟩
  · have : c = start := of_decide_eq_true hg
    subst this
    exact generates
  · have : c ≠ start := of_decide_eq_false hg
    omega

/-- The digit at `chunk` and the rest after it, from `digits.drop chunk = digit :: rest`. -/
theorem drop_eq_cons {digits rest : List AddressDigit} {digit : AddressDigit} {chunk : ℕ}
    (hrest : digits.drop chunk = digit :: rest) :
    ∃ h : chunk < digits.length, digits[chunk] = digit ∧ digits.drop (chunk + 1) = rest := by
  have hget : digits[chunk]? = some digit := by
    have := congrArg (fun l => l[0]?) hrest
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
    exact this
  obtain ⟨h, hd⟩ := List.getElem?_eq_some_iff.mp hget
  refine ⟨h, hd, ?_⟩
  have := congrArg (List.drop 1) hrest
  simpa [List.drop_drop, Nat.add_comm] using this

/-- **The reads of the digit monomials** are `AddressPlanRead`s, and the generate starts left
open are generating digits. -/
theorem digitMonomials_read (port : ℕ) (digits : List AddressDigit) :
    ∀ (rest : List AddressDigit) (chunk : ℕ) (generates : List ℕ),
      digits.drop chunk = rest →
      (∀ s ∈ generates, s < chunk ∧ ∃ h : s < digits.length, digits[s].generate = true) →
      (∀ m ∈ (digitMonomials port digits chunk generates rest).1, ∀ key ∈ m.factors,
          AddressPlanRead port digits key) ∧
        ∀ s ∈ (digitMonomials port digits chunk generates rest).2,
          ∃ h : s < digits.length, digits[s].generate = true
  | [], chunk, generates, _, hg => by
    simp only [digitMonomials]
    exact ⟨by simp, fun s hs => (hg s hs).2⟩
  | digit :: rest, chunk, generates, hrest, hg => by
    obtain ⟨hlen, hdigit, hnext⟩ := drop_eq_cons hrest
    have hg' : ∀ s ∈ (if digit.generate then generates ++ [chunk] else generates),
        s < chunk + 1 ∧ ∃ h : s < digits.length, digits[s].generate = true := by
      intro s hs
      split_ifs at hs with hgen
      · rcases List.mem_append.mp hs with hs | hs
        · exact ⟨by have := (hg s hs).1; omega, (hg s hs).2⟩
        · obtain rfl := List.mem_singleton.mp hs
          exact ⟨by omega, hlen, hdigit ▸ hgen⟩
      · exact ⟨by have := (hg s hs).1; omega, (hg s hs).2⟩
    obtain ⟨ih, open'⟩ := digitMonomials_read port digits rest (chunk + 1) _ hnext hg'
    refine ⟨fun m hm key hkey => ?_, open'⟩
    have chain : ∀ start ∈ generates, ∀ key ∈ carryKeys port digits start chunk,
        AddressPlanRead port digits key := fun start hs =>
      carryKeys_read (hg start hs).2.1 (hg start hs).2.2
    simp only [digitMonomials, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · split_ifs at hm with hword
      · obtain rfl := List.mem_singleton.mp hm
        obtain rfl := List.mem_singleton.mp hkey
        exact ⟨rfl, hlen, ⟨fun h => by simp at h, fun _ => hdigit ▸ hword⟩⟩
      · simp at hm
    · cases hdelta : digit.delta with
      | absent => simp [hdelta] at hm
      | constant word =>
        simp only [hdelta, List.mem_map, List.mem_reverse] at hm
        obtain ⟨start, hs, rfl⟩ := hm
        exact chain start hs key hkey
      | read =>
        simp only [hdelta, List.mem_map, List.mem_reverse] at hm
        obtain ⟨start, hs, rfl⟩ := hm
        rcases List.mem_cons.mp hkey with rfl | hkey
        · exact ⟨rfl, hlen, ⟨fun _ => hdigit ▸ hdelta, fun h => by simp at h⟩⟩
        · exact chain start hs key hkey
    · exact ih m hm key hkey

/-- **Every read of a byte-address monomial is an `AddressPlanRead`.** -/
theorem AddressPlan.monomials_read (plan : AddressPlan) (port : ℕ) :
    ∀ m ∈ plan.monomials port, ∀ key ∈ m.factors, AddressPlanRead port plan.digits key := by
  obtain ⟨body, open'⟩ := digitMonomials_read port plan.digits plan.digits 0 [] (by simp)
    (by simp)
  intro m hm key hkey
  simp only [AddressPlan.monomials, List.mem_append, List.mem_map, List.mem_reverse] at hm
  rcases hm with hm | ⟨start, hs, rfl⟩
  · exact body m hm key hkey
  · obtain ⟨h, generates⟩ := open' start hs
    exact carryKeys_read h generates key hkey

/-! ### The read plan's candidates -/

section Candidates

variable {ports : ℕ}

/-- **A read of a base digit is a candidate**, with the digit it reads. -/
theorem EndpointShape.mem_candidates_of_chunk (shape : EndpointShape ports)
    (places : List CyclePlace) (forms : ℕ) (flags : List ℕ) (cycleChunks : ℕ) (π : Fin ports)
    (u : ℕ) (chunk : ChunkShape) (hchunk : (shape.chunks π)[u]? = some chunk)
    (key : EndpointKey) (hkey : key ∈ chunk.keys π u) :
    (key, some (PointerOf.base π, u)) ∈ shape.candidates places forms flags cycleChunks := by
  unfold EndpointShape.candidates
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  exact List.mem_flatMap.mpr ⟨π, List.mem_finRange π, List.mem_flatMap.mpr
    ⟨(chunk, u), List.mem_zipIdx_iff_getElem?.mpr hchunk, List.mem_map.mpr ⟨key, hkey, rfl⟩⟩⟩

/-- **A sent flag is a candidate.** -/
theorem EndpointShape.mem_candidates_of_flag (shape : EndpointShape ports)
    (places : List CyclePlace) (forms : ℕ) (flags : List ℕ) (cycleChunks : ℕ) {f : ℕ}
    (hf : f ∈ flags) :
    (EndpointKey.flag f, none) ∈ shape.candidates places forms flags cycleChunks := by
  unfold EndpointShape.candidates
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ ?_)))
  exact List.mem_map.mpr ⟨f, hf, rfl⟩

end Candidates

namespace FamilyReadPlan

variable {flavours ports : ℕ} (reads : FamilyReadPlan ports) (layouts : PortedLayouts ports)
  (words : Fin flavours → Fin ports → ℕ)

/-- The byte-address scalar has no more digits than the base. -/
theorem addressDigits_length_le (π : Fin ports) :
    (reads.addressDigits layouts words π).length ≤ (layouts.baseWidths π).length := by
  unfold addressDigits
  split_ifs <;> simp [scalarDigits]

/-- **A digit above a generating digit propagates**, in the byte-address scalar. -/
theorem addressDigits_propagate (π : Fin ports) {s c : ℕ}
    (hs : s < (reads.addressDigits layouts words π).length)
    (hc : c < (reads.addressDigits layouts words π).length) (lt : s < c)
    (generates : (reads.addressDigits layouts words π)[s].generate = true) :
    (reads.addressDigits layouts words π)[c].propagate = true := by
  unfold addressDigits at hs hc generates ⊢
  split_ifs at hs hc generates ⊢
  · simp at hs
  · simp only [scalarDigits, List.getElem_map, List.getElem_range, bne_iff_ne,
      ne_eq] at generates ⊢
    exact List.any_eq_true.mpr ⟨s, List.mem_range.mpr lt, by simpa using generates⟩

/-- The chunk of digit `u` in the read plan's shape. -/
theorem shape_chunks_getElem? (routes : Fin flavours → Fin ports → Bool) (π : Fin ports) {u : ℕ}
    (hu : u < (layouts.baseWidths π).length) :
    ((reads.shape layouts words routes).chunks π)[u]? = some (reads.chunk layouts words π u) := by
  simp [shape, hu]

/-- **A digit of the address plan is the scalar's digit**: the same addend, word read and
generate read, and a delta read the endpoint reads only where the scalar reads a word with a
carry. -/
theorem addressPlan_digit (constantRead : EndpointKey → Bool) (π : Fin ports) {u : ℕ}
    (h : u < (reads.addressPlan layouts words constantRead π).digits.length) :
    ∃ hA : u < (reads.addressDigits layouts words π).length,
      (reads.addressPlan layouts words constantRead π).digits[u].addend =
          (reads.addressDigits layouts words π)[u].addend ∧
        (reads.addressPlan layouts words constantRead π).digits[u].word =
          (reads.addressDigits layouts words π)[u].word ∧
        (reads.addressPlan layouts words constantRead π).digits[u].generate =
          (reads.addressDigits layouts words π)[u].generate ∧
        ((reads.addressPlan layouts words constantRead π).digits[u].delta = .read →
          (reads.addressDigits layouts words π)[u].wordDelta = true) := by
  have hA : u < (reads.addressDigits layouts words π).length := by simpa [addressPlan] using h
  refine ⟨hA, ?_⟩
  simp only [addressPlan, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  refine ⟨trivial, trivial, trivial, ?_⟩
  split_ifs <;> simp_all

end FamilyReadPlan

/-- **A plan built from one read plan lists every read of the `LinkAddr` member built from it.**

How to read it. The plan is `PortedPlan.ofReadPlan`, and the member keeps the router's parts
with the read plan's address plans (`LinkAddressReads.withReadPlan`). Every flag, address and
carry read of every product is then a candidate of the plan.

Why each premise is there:
* `unstraddled`: `grouped` reads no byte address in a straddle family. A straddle family has no
  late link, so this costs nothing.
* `flags`: a flag selector of the link names a flag that the endpoint sends. Rust reads the
  flag's field, which exists only for an active flavour with flag selectors.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_addr` -/
theorem PortedPlan.ofReadPlan_listsLinkAddress {O : OracleBundle} {S : Type}
    {recordBits flavours ports : ℕ} (reads : FamilyReadPlan ports)
    (layouts : PortedLayouts ports) (words : Fin flavours → Fin ports → ℕ)
    (routes : Fin flavours → Fin ports → Bool) (constantRead : EndpointKey → Bool)
    (aliasClass : EndpointKey → Option ℕ) (selector : FamilySelector recordBits flavours)
    (router : LinkAddressReads O S recordBits) (terms : List (Fin ports × LinkSelector))
    (unstraddled : reads.straddle = false)
    (flags : ∀ term ∈ terms, ∀ f, term.2 = .flag f → f ∈ sentFlags selector.source words) :
    (PortedPlan.ofReadPlan reads layouts words routes constantRead aliasClass
      selector).ListsLinkAddress
      layouts words routes (router.withReadPlan terms reads layouts words constantRead) := by
  intro product hproduct key hkey
  simp only [LinkAddressReads.products, LinkAddressReads.withReadPlan, List.mem_flatMap,
    List.mem_cons, List.mem_map] at hproduct
  obtain ⟨⟨term, t⟩, hentry, hproduct⟩ := hproduct
  have hterm : term ∈ terms := by
    obtain ⟨ht, heq⟩ := List.mem_zipIdx' hentry
    rw [heq]
    exact List.getElem_mem ht
  have selector : ∀ key ∈ (match term.2 with
      | .flag f => [EndpointKey.flag f]
      | .live => []), ∃ digit, (key, digit) ∈
        (PortedPlan.ofReadPlan reads layouts words routes constantRead aliasClass
          selector).candidateReads
          layouts words routes := by
    intro key hkey
    cases hsel : term.2 with
    | flag f =>
      simp only [hsel, List.mem_singleton] at hkey
      subst hkey
      exact ⟨none, EndpointShape.mem_candidates_of_flag _ _ _ _ _ (flags term hterm f hsel)⟩
    | live => simp [hsel] at hkey
  rcases hproduct with rfl | ⟨m, hm, rfl⟩
  · unfold LinkProduct.keys at hkey
    rcases List.mem_append.mp hkey with hsel | hfac
    · exact selector key hsel
    · simp at hfac
  unfold LinkProduct.keys at hkey
  rcases List.mem_append.mp hkey with hsel | hfac
  · exact selector key hsel
  have hread := AddressPlan.monomials_read _ _ m hm key hfac
  have hle := reads.addressDigits_length_le layouts words term.1
  cases key <;> try exact False.elim hread
  case address p u δ =>
    obtain ⟨rfl, hu, hdelta, hword⟩ := hread
    obtain ⟨hA, -, hw, -, hd⟩ := reads.addressPlan_digit layouts words constantRead term.1 hu
    refine ⟨some (.base term.1, u), EndpointShape.mem_candidates_of_chunk _ _ _ _ _ term.1 u _
      (reads.shape_chunks_getElem? layouts words routes term.1 (lt_of_lt_of_le hA hle)) _ ?_⟩
    unfold ChunkShape.keys
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨δ, ?_, rfl⟩))
    simp only [FamilyReadPlan.chunk, unstraddled, Bool.false_eq_true, ite_false,
      List.getElem?_eq_getElem hA, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ScalarDigit.addressReads]
    cases δ
    · simp [← hw, hword rfl]
    · simp [hd (hdelta rfl)]
  case carry p c g a =>
    obtain ⟨rfl, hc, rfl, hgen, hprop⟩ := hread
    obtain ⟨hA, hadd, -, hg, -⟩ := reads.addressPlan_digit layouts words constantRead term.1 hc
    refine ⟨some (.base term.1, c), EndpointShape.mem_candidates_of_chunk _ _ _ _ _ term.1 c _
      (reads.shape_chunks_getElem? layouts words routes term.1 (lt_of_lt_of_le hA hle)) _ ?_⟩
    unfold ChunkShape.keys
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(g, _), ?_, rfl⟩)))
    simp only [FamilyReadPlan.chunk, List.mem_eraseDups, List.mem_flatMap]
    refine ⟨reads.addressDigits layouts words term.1, by simp [FamilyReadPlan.scalars], ?_⟩
    simp only [List.getElem?_eq_getElem hA, Option.toList_some, ScalarDigit.carryReads, hadd]
    cases g
    · obtain ⟨s, hsc, hs, hsgen⟩ := hprop rfl
      obtain ⟨hsA, -, -, hsg, -⟩ := reads.addressPlan_digit layouts words constantRead term.1 hs
      have := reads.addressDigits_propagate layouts words term.1 hsA hA hsc (hsg ▸ hsgen)
      simp [this]
    · simp [← hg, hgen rfl]

/-! ### The selector and the link cycle -/

section Selector

variable {recordBits flavours ports : ℕ} (reads : FamilyReadPlan ports)
  (layouts : PortedLayouts ports) (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool) (constantRead : EndpointKey → Bool)
  (aliasClass : EndpointKey → Option ℕ)

/-- **A plan with a flavour is tiled exactly when its selector is tiles.** So `PortedPlan.tiled`
is Rust's family-wide test `matches!(selector, Selector::Tiles(_))`.

Why `flavours` is positive. With no flavour every flavour's selector is vacuously a tile. Rust
has one family-wide selector instead. Every family has a flavour: a Keccak partition two, an
Xbigint class one.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
theorem PortedPlan.ofReadPlan_tiled (selector : FamilySelector recordBits flavours)
    (hpos : 0 < flavours) :
    (PortedPlan.ofReadPlan reads layouts words routes constantRead aliasClass selector).tiled =
      selector.isTiles := by
  cases selector with
  | flags =>
    simp only [PortedPlan.tiled, PortedPlan.ofReadPlan, FamilySelector.source,
      SelectorSource.isTile, FamilySelector.isTiles]
    exact decide_eq_false fun all => absurd (all ⟨0, hpos⟩) (by decide)
  | tiles table =>
    simp [PortedPlan.tiled, PortedPlan.ofReadPlan, FamilySelector.source, SelectorSource.isTile,
      FamilySelector.isTiles]

/-- **A tiled family of a linked batch reads the link cycle**, unless it is a straddle family:
the Xbigint condition `linkable` for a plan built from its read plan.

Why each premise is there:
* `hlinked`: the batch has a class link. Rust sets the flag when the router's class links are
  not empty. An Xbigint class with a class link is one of them.
* `unstraddled`: an Xbigint class is not a straddle family.
* `hpos`: the family has a flavour, as `ofReadPlan_tiled` needs.

`batch/geometry.rs::port_schedule_with_links_cached`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
theorem PortedPlan.ofReadPlan_linkable (table : Fin flavours → Vertex recordBits → F128)
    (hpos : 0 < flavours) (hlinked : reads.linked = true) (unstraddled : reads.straddle = false) :
    let plan := PortedPlan.ofReadPlan reads layouts words routes constantRead aliasClass
      (.tiles table)
    (plan.linked && plan.tiled && !plan.shape.straddle) = true := by
  intro plan
  have tiled := PortedPlan.ofReadPlan_tiled reads layouts words routes constantRead aliasClass
    (.tiles table) hpos
  simp only [plan] at tiled ⊢
  rw [tiled]
  simp [PortedPlan.ofReadPlan, FamilyReadPlan.shape, hlinked, unstraddled,
    FamilySelector.isTiles]

/-- **The direct heads of a plan built from its read plan carry nothing**: the law
`DirectHeadsLaneFree` holds with no premise, since the read plan computes the direct heads as
Rust does.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new` -/
theorem PortedPlan.ofReadPlan_directHeadsLaneFree (selector : FamilySelector recordBits flavours) :
    (PortedPlan.ofReadPlan reads layouts words routes constantRead aliasClass
      selector).DirectHeadsLaneFree layouts := by
  intro π u carryIn carryOut h
  simp only [PortedPlan.directHead, PortedPlan.ofReadPlan, FamilyReadPlan.shape, Fin.is_lt,
    dite_true, Fin.eta, List.getElem?_map] at h
  rcases hu : (List.range (layouts.baseWidths π).length)[u]? with _ | v
  · simp [hu] at h
  · simp only [hu, Option.map_some, Option.bind_some, FamilyReadPlan.chunk, directHeadOf] at h
    obtain rfl : u = v := by
      obtain ⟨_, hv⟩ := List.getElem?_eq_some_iff.mp hu
      simpa using hv
    split_ifs at h with hlane
    · cases h
      exact ⟨rfl, rfl, hlane⟩

end Selector

end BinaryJoltQed.Piop.Reduce.Ports.Ported
