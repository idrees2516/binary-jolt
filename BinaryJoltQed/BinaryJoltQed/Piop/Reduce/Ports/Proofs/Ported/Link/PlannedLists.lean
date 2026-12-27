import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.ReadPlan

/-!
# A plan built from one read plan lists the members' reads

The record members read the cycle digits, every head factor, every carry factor of a used port,
the direct and mirrored reads of each mirrored digit, and each port's padding read. The law
`PortedPlan.ListsReads` says each of these is a candidate of the plan. This file proves it for a
plan built from one read plan (`PortedPlan.ofReadPlan`).

It needs no premise. Every digit of a base has positive width, a field of `PortedLayouts`.

## Main statements

* `mem_headEntries_of_mem_headPaths`: every digit of a head path is one of the digit's entries.
* `mem_portWords`: a used port's word count is one of its bound scalars.
* `PortedPlan.ofReadPlan_listsReads`: the plan lists every read the members use.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-! ### Head paths and head entries -/

/-- **What a head path says about one digit**, over the digits `ws` from bit `start`.

How to read it. `carry :: path` lists each digit's incoming carry. An incoming carry needs an
earlier digit that reads lane bits, or `reaches`. An outgoing carry needs a later digit, and
either an incoming carry or lane bits on this digit. -/
theorem carryPaths_entry (lanes : ℕ) :
    ∀ (ws : List ℕ) (start : ℕ) (reaches carry : Bool) (path : List Bool),
      path ∈ carryPaths lanes ws start reaches carry → ∀ k < ws.length,
        ((carry :: path).getD k false = true →
          reaches = true ∨ ∃ w < k, start + (ws.take w).sum < lanes) ∧
        (path.getD k false = true → k + 1 < ws.length ∧
          ((carry :: path).getD k false = true ∨ start + (ws.take k).sum < lanes))
  | [], _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | w :: rest, start, reaches, carry, path, hpath, k, hk => by
    have hguard : carry = true → reaches = true := by
      intro h
      by_contra hr
      simp [carryPaths, h, hr] at hpath
    have hgate : (carry && !reaches) = false := by
      cases carry <;> cases reaches <;> simp_all
    simp only [carryPaths, hgate, Bool.false_eq_true, ↓reduceIte] at hpath
    simp only [List.mem_flatMap, List.mem_map] at hpath
    obtain ⟨out, hout, p, hp, rfl⟩ := hpath
    have hfact : out = true → rest ≠ [] ∧ (carry = true ∨ start < lanes) := by
      intro ho
      split_ifs at hout with hrest
      · simp [ho] at hout
      · refine ⟨fun hnil => hrest (by simp [hnil]), ?_⟩
        rcases Bool.eq_false_or_eq_true carry with hc | hc
        · exact Or.inl hc
        · by_cases hs : start < lanes
          · exact Or.inr hs
          · exact (hrest (by simp [hc, hs])).elim
    cases k with
    | zero =>
      refine ⟨fun h => Or.inl (hguard (by simpa using h)), fun h => ?_⟩
      obtain ⟨hne, hor⟩ := hfact (by simpa using h)
      refine ⟨?_, by simpa using hor⟩
      cases rest with
      | nil => exact absurd rfl hne
      | cons => simp
    | succ j =>
      have hj : j < rest.length := by simpa using hk
      obtain ⟨hin, hof⟩ := carryPaths_entry lanes rest (start + w) _ out p hp j hj
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases hin (by simpa using h) with hr | ⟨v, hv, hlt⟩
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
          rcases hr with hr | hr
          · exact Or.inl hr
          · exact Or.inr ⟨0, Nat.succ_pos j, by simpa using hr⟩
        · exact Or.inr ⟨v + 1, Nat.succ_lt_succ hv, by simpa [Nat.add_assoc] using hlt⟩
      · obtain ⟨hlen, hor⟩ := hof (by simpa using h)
        refine ⟨by simpa using hlen, ?_⟩
        rcases hor with hc | hs
        · exact Or.inl (by simpa using hc)
        · exact Or.inr (by simpa [Nat.add_assoc] using hs)

/-- **The digit before the top has a lower sum**: with positive widths, digit `u` below the
last ends before the base does. -/
theorem digitEnd_lt_sum {widths : List ℕ} (positive : ∀ w ∈ widths, 0 < w) {u : ℕ}
    (hu : u + 1 < widths.length) :
    digitStart widths u + digitWidth widths u < widths.sum := by
  have hsplit := List.sum_take_add_sum_drop widths (u + 1)
  have hdrop : 0 < (widths.drop (u + 1)).sum := by
    obtain ⟨x, xs, hx⟩ : ∃ x xs, widths.drop (u + 1) = x :: xs :=
      List.exists_cons_of_ne_nil (by simp; omega)
    have hxpos : 0 < x := positive x (List.mem_of_mem_drop (hx ▸ List.mem_cons_self))
    rw [hx, List.sum_cons]
    omega
  have htake : (widths.take (u + 1)).sum = digitStart widths u + digitWidth widths u := by
    rw [List.sum_take_succ _ _ (by omega)]
    simp [digitStart, digitWidth, List.getElem?_eq_getElem (show u < widths.length by omega)]
  omega

/-- **Every digit of a head path is one of the digit's head entries.**

Why `positive` is there. `headEntries` finds the top digit by its end bit, and a head path by
its position. They agree when every digit has positive width.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new` -/
theorem mem_headEntries_of_mem_headPaths {lanes : ℕ} {widths : List ℕ}
    (positive : ∀ w ∈ widths, 0 < w) {path : List Bool}
    (hpath : path ∈ headPaths lanes widths)
    {k : ℕ} (hk : k < widths.length) :
    (pathCarryIn path k, path.getD k false) ∈ headEntries widths lanes k := by
  obtain ⟨hin, hout⟩ := carryPaths_entry lanes widths 0 false false path hpath k hk
  have hcarry : pathCarryIn path k = (false :: path).getD k false := by
    cases k <;> simp [pathCarryIn]
  rw [hcarry]
  simp only [Bool.false_eq_true, false_or, Nat.zero_add] at hin hout
  have hnotTop : path.getD k false = true →
      digitStart widths k + digitWidth widths k ≠ widths.sum := fun h =>
    (digitEnd_lt_sum positive (hout h).1).ne
  simp only [headEntries, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_cons,
    List.not_mem_nil, Prod.mk.injEq]
  refine ⟨(false :: path).getD k false, ⟨by cases (false :: path).getD k false <;> simp, ?_⟩,
    path.getD k false, ⟨by cases path.getD k false <;> simp, ?_⟩, rfl, rfl⟩
  · cases hi : (false :: path).getD k false
    · simp
    · obtain ⟨v, hv, hlt⟩ := hin hi
      simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range,
        decide_eq_true_eq]
      exact ⟨v, hv, by simpa [digitStart] using hlt⟩
  · cases ho : path.getD k false
    · simp
    · obtain ⟨_, hor⟩ := hout ho
      have hne := hnotTop ho
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
      refine ⟨hne, ?_⟩
      rcases hor with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [digitStart] using h)

/-- The entry with no carry in or out is always a head entry of a digit. -/
theorem false_false_mem_headEntries (widths : List ℕ) (lanes u : ℕ) :
    (false, false) ∈ headEntries widths lanes u := by
  simp [headEntries]

/-! ### Bound scalars and carry reads -/

/-- **A used port's word count is one of its bound scalars.**

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::port_words` -/
theorem mem_portWords {flavours ports : ℕ} (words : Fin flavours → Fin ports → ℕ)
    (f : Fin flavours) (π : Fin ports) (hpos : 0 < words f π) :
    words f π ∈ portWords words π := by
  simp only [portWords, List.mem_eraseDups, List.mem_mergeSort, List.mem_filter, List.mem_map,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨⟨f, rfl⟩, hpos⟩

/-- **A carry read of a bound scalar's digit**: digit `g + k` of the bound of `n` words reads
the generate carry when `k = 0` and the propagate carry otherwise, when digit `g` generates. -/
theorem mem_carryReads_scalarDigits (widths : List ℕ) (n g k : ℕ)
    (hgen : g ∈ boundGenerators widths n) (hk : g + k < widths.length) :
    (k == 0, boundAddend widths n (g + k)) ∈
      ((scalarDigits widths (n - 1) false)[g + k]?).toList.flatMap ScalarDigit.carryReads := by
  have hg : boundAddend widths n g ≠ 0 := by
    simpa [boundGenerators] using (List.mem_filter.mp hgen).2
  simp only [scalarDigits, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.toList_some, List.flatMap_singleton, ScalarDigit.carryReads]
  cases k with
  | zero =>
    simp only [Nat.add_zero, beq_self_eq_true]
    have : (digitOf widths (n - 1) g != 0) = true := by simpa [boundAddend] using hg
    simp [this, boundAddend]
  | succ j =>
    have hprop : ((List.range (g + (j + 1))).any fun w => digitOf widths (n - 1) w != 0) = true :=
      List.any_eq_true.mpr ⟨g, List.mem_range.mpr (by omega), by simpa [boundAddend] using hg⟩
    simp [hprop, boundAddend]

/-- A port with no words has no generating digit. -/
theorem boundGenerators_zero (widths : List ℕ) : boundGenerators widths 0 = [] := by
  simp [boundGenerators, boundAddend, digitOf]

/-! ### The plan's candidates -/

section Plan

variable {recordBits flavours ports : ℕ} (reads : FamilyReadPlan ports)
  (layouts : PortedLayouts ports) (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool) (constantRead : EndpointKey → Bool)
  (aliasClass : EndpointKey → Option ℕ) (selector : FamilySelector recordBits flavours)

/-- **A read of a base digit in the read plan is a candidate of the plan built from it.** -/
theorem PortedPlan.ofReadPlan_mem_candidateReads (π : Fin ports) {u : ℕ}
    (hu : u < (layouts.baseWidths π).length) {key : EndpointKey}
    (hkey : key ∈ (reads.chunk layouts words π u).keys π u) :
    (key, some (PointerOf.base π, u)) ∈ (PortedPlan.ofReadPlan reads layouts words routes
      constantRead aliasClass selector).candidateReads layouts words routes :=
  EndpointShape.mem_candidates_of_chunk _ _ _ _ _ π u _
    (reads.shape_chunks_getElem? layouts words routes π hu) key hkey

/-- **The direct head of a digit of the plan built from a read plan** is `directHeadOf`. -/
theorem PortedPlan.ofReadPlan_directHead (π : Fin ports) {u : ℕ}
    (hu : u < (layouts.baseWidths π).length) :
    (PortedPlan.ofReadPlan reads layouts words routes constantRead aliasClass selector).directHead
      π u = directHeadOf (layouts.baseWidths π) (layouts.portLaneBits π) u := by
  simp only [PortedPlan.directHead, Fin.is_lt, dite_true, Fin.eta]
  rw [show (PortedPlan.ofReadPlan reads layouts words routes constantRead aliasClass
    selector).shape = reads.shape layouts words routes from rfl,
    reads.shape_chunks_getElem? layouts words routes π hu]
  rfl

/-- **A plan built from one read plan lists every read the record members use.** It lists the
value endpoint's cycle digits when the family writes, as the members read them.

Every digit of a base has positive width (`PortedLayouts.positive`). So the head entries of a
digit contain every head path's carries there.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new` -/
theorem PortedPlan.ofReadPlan_listsReads :
    (PortedPlan.ofReadPlan reads layouts words routes constantRead aliasClass
      selector).ListsReads layouts words routes where
  cycle e u listed := by
    unfold PortedPlan.candidateReads EndpointShape.candidates
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e.place, ?_, List.mem_map.mpr ⟨u, List.mem_range.mpr u.isLt, rfl⟩⟩))
    cases e
    · simp [CycleEndpoint.place, PortedPlan.cyclePlaces, EndpointShape.places,
        PortedPlan.ofReadPlan, FamilyReadPlan.shape]
    · simp [CycleEndpoint.place, PortedPlan.cyclePlaces, EndpointShape.places,
        PortedPlan.ofReadPlan, FamilyReadPlan.shape, lowersWrites, listed rfl]
  head π t k := by
    refine PortedPlan.ofReadPlan_mem_candidateReads reads layouts words routes constantRead
      aliasClass selector π k.isLt ?_
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(pathCarryIn ((layouts.paths π).get t) k,
        ((layouts.paths π).get t).getD k false), ?_, rfl⟩)))
    exact mem_headEntries_of_mem_headPaths (layouts.positive π) (List.get_mem _ _) k.isLt
  carry f π j k hk := by
    refine PortedPlan.ofReadPlan_mem_candidateReads reads layouts words routes constantRead
      aliasClass selector π hk ?_
    have hgen := List.get_mem (layouts.generators π (words f π)) j
    have hpos : 0 < words f π := by
      rcases Nat.eq_zero_or_pos (words f π) with h | h
      · simp [PortedLayouts.generators, h, boundGenerators_zero] at hgen
      · exact h
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(k == 0, boundAddend (layouts.baseWidths π) (words f π)
        ((layouts.generators π (words f π)).get j + k)), ?_, rfl⟩)))
    simp only [FamilyReadPlan.chunk, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨_, List.mem_append_left _
        (List.mem_map.mpr ⟨_, mem_portWords words f π hpos, rfl⟩),
      List.mem_flatMap.mp (mem_carryReads_scalarDigits _ _ _ _ hgen hk)⟩
  direct π u hw := by
    refine PortedPlan.ofReadPlan_mem_candidateReads reads layouts words routes constantRead
      aliasClass selector π u.isLt ?_
    rw [PortedPlan.ofReadPlan_directHead reads layouts words routes constantRead aliasClass
      selector π u.isLt]
    have hmirror : (digitWidth (layouts.baseWidths π) u != 1) = true := by
      simpa [digitWidth, List.getD_eq_getElem _ _ u.isLt] using hw
    unfold directHeadOf
    split_ifs with hlane
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨(false, false), false_false_mem_headEntries _ _ _, rfl⟩)))
    · refine List.mem_append_right _ ?_
      simp [FamilyReadPlan.chunk, hmirror, directHeadOf, hlane]
  mirror π u hw := by
    refine PortedPlan.ofReadPlan_mem_candidateReads reads layouts words routes constantRead
      aliasClass selector π u.isLt ?_
    have hmirror : (digitWidth (layouts.baseWidths π) u != 1) = true := by
      simpa [digitWidth, List.getD_eq_getElem _ _ u.isLt] using hw
    refine List.mem_append_right _ ?_
    simp [FamilyReadPlan.chunk, hmirror]
  padding π padded := by
    unfold PortedPlan.candidateReads EndpointShape.candidates
    exact List.mem_append_right _ (List.mem_map.mpr ⟨π, List.mem_filter.mpr
      ⟨List.mem_finRange π, padded⟩, rfl⟩)

end Plan

end BinaryJoltQed.Piop.Reduce.Ports.Ported
