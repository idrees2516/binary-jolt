import BinaryJoltQed.Piop.Stages.Sail.Admit

/-!
# Chunk widths of a plain RV64I instance

An epoch-1 instance carries two choices of chunk widths: the widths `admitBase` takes from
`Verifier.layoutOf` (`i.base.widths`), and the widths of the placement the header selects
(`Shape.widths`). This file proves that the two agree at `RV64I`, and that the placement then
uses no extra sheet, no M part and no rectangle.

A plain RV64I registration has no record key, so the capacity check admits only an empty record
list. With no record, the header has no crossing segment and reserves no M capacity, so the
placement search returns the best retained candidate. Every candidate places nothing and costs no
sheet, so the search sorts the candidates by their native key alone. `Verifier.chunkCounts`
keeps the least native key too, and two least keys are equal. The key determines the two chunk
counts, so both searches return the same chunk counts.

The soundness theorem `rv64iStage_haltingSailRun_sound` (`Piop/Stages/Sail/Cert.lean`) reads
the widths of `i.base`. `AdmittedMatchesInstance.widths_eq_shapeWidths` ties the widths of an
admitted context to the instance's placement, for callers that read the committed tables at
`s.placement`.

## Main statements

* `records_eq_nil_of_rv64i`: a plain RV64I instance declares no record.
* `placement_of_records_nil`: without records, the base widths are the placement's widths, and
  the placement has no extra sheet, no M part and no rectangle.
* `baseWidths_eq_shapeWidths`: the base widths of a plain RV64I instance are the shape's.
* `AdmittedMatchesInstance.widths_eq_shapeWidths`: so are the widths of a matching context.
-/

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Verifier (Admitted chunkCandidates chunkCounts keyLt layoutOf)
open BinaryJoltQed.Spec (AddressChoice Candidate Placement allocate maxLogRows)
open BinaryJoltQed.Spec.Epoch1 (Instance Shape)

/-! ### The order of native keys -/

private theorem keyLt_irrefl (a : ℕ × ℕ × ℕ × ℕ) : keyLt a a = false := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := a
  simp only [keyLt, Nat.lt_irrefl, decide_false, Bool.false_or, beq_self_eq_true,
    Bool.true_and]

private theorem keyLt_trans {a b c : ℕ × ℕ × ℕ × ℕ} (ab : keyLt a b = true)
    (bc : keyLt b c = true) : keyLt a c = true := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := a
  obtain ⟨b₁, b₂, b₃, b₄⟩ := b
  obtain ⟨c₁, c₂, c₃, c₄⟩ := c
  simp only [keyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ab bc ⊢
  omega

private theorem keyLt_or {a b c : ℕ × ℕ × ℕ × ℕ} (ac : keyLt a c = true) :
    keyLt a b = true ∨ keyLt b c = true := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := a
  obtain ⟨b₁, b₂, b₃, b₄⟩ := b
  obtain ⟨c₁, c₂, c₃, c₄⟩ := c
  simp only [keyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ac ⊢
  omega

/-- Two keys of which neither precedes the other are equal. -/
private theorem keyLt_antisymm {a b : ℕ × ℕ × ℕ × ℕ} (below : keyLt a b = false)
    (above : keyLt b a = false) : a = b := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := a
  obtain ⟨b₁, b₂, b₃, b₄⟩ := b
  simp only [keyLt, Bool.eq_false_iff, ne_eq, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at below above ⊢
  omega

/-! ### The least key of a merge sort -/

/-- The head of a merge of two lists, each headed by a least choice, is least in both. -/
private theorem merge_keyHead_least : ∀ (xs ys : List AddressChoice),
    (∀ c ∈ xs.head?, ∀ x ∈ xs, keyLt x.1 c.1 = false) →
    (∀ c ∈ ys.head?, ∀ y ∈ ys, keyLt y.1 c.1 = false) →
    ∀ c ∈ (xs.merge ys fun a b => keyLt a.1 b.1).head?,
      ∀ z ∈ xs ++ ys, keyLt z.1 c.1 = false
  | [], ys, _, least => by simpa using least
  | x :: xs, [], least, _ => by simpa using least
  | x :: xs, y :: ys, leastX, leastY => by
    intro c hc z hz
    rw [List.cons_merge_cons] at hc
    have hx := leastX x rfl
    have hy := leastY y rfl
    split at hc
    · next below =>
      obtain rfl : x = c := by simpa using hc
      rcases List.mem_append.mp hz with hz | hz
      · exact hx z hz
      · cases zx : keyLt z.1 x.1
        · rfl
        · exact absurd (keyLt_trans zx below) (by simp [hy z hz])
    · next above =>
      obtain rfl : y = c := by simpa using hc
      rcases List.mem_append.mp hz with hz | hz
      · cases zy : keyLt z.1 y.1
        · rfl
        · rcases keyLt_or (b := x.1) zy with zx | xy
          · exact absurd zx (by simp [hx z hz])
          · exact absurd xy above
      · exact hy z hz

open List.MergeSort.Internal in
/-- The head of a merge sort by native key is least in the sorted list. -/
private theorem mergeSort_keyHead_least : ∀ (l : List AddressChoice),
    ∀ c ∈ (l.mergeSort fun a b => keyLt a.1 b.1).head?,
      ∀ x ∈ l.mergeSort fun a b => keyLt a.1 b.1, keyLt x.1 c.1 = false
  | [], c, hc => by simp at hc
  | [a], c, hc => by
    simp only [List.mergeSort_singleton, List.head?_cons, Option.mem_def, Option.some.injEq] at hc
    subst hc
    intro x hx
    rw [List.mem_singleton.mp (List.mem_mergeSort.mp hx)]
    exact keyLt_irrefl _
  | a :: b :: xs, c, hc => by
    intro x hx
    simp only [List.mergeSort] at hc hx
    have : (splitInTwo ⟨a :: b :: xs, rfl⟩).1.1.length < xs.length + 1 + 1 := by
      simp [splitInTwo_fst]; omega
    have : (splitInTwo ⟨a :: b :: xs, rfl⟩).2.1.length < xs.length + 1 + 1 := by
      simp [splitInTwo_snd]; omega
    exact merge_keyHead_least _ _ (mergeSort_keyHead_least _) (mergeSort_keyHead_least _) c hc x
      (List.mem_append.mpr (List.mem_merge.mp hx))
termination_by l => l.length

/-! ### The two searches -/

/-- The fold of `Verifier.chunkCounts` returns a listed choice of least key. -/
private theorem chunkFold_least : ∀ (l : List AddressChoice) (init : Option AddressChoice)
    {m : AddressChoice}, l.foldl (fun best c => match best with
      | none => some c
      | some x => if keyLt c.1 x.1 then some c else best) init = some m →
    (init = some m ∨ m ∈ l) ∧ (∀ x ∈ l, keyLt x.1 m.1 = false) ∧
      ∀ y, init = some y → keyLt y.1 m.1 = false
  | [], init, m, h => by
    refine ⟨.inl h, by simp, fun y hy => ?_⟩
    obtain rfl : y = m := Option.some.inj (hy.symm.trans h)
    exact keyLt_irrefl _
  | c :: l, none, m, h => by
    obtain ⟨mem, least, head⟩ := chunkFold_least l (some c) h
    refine ⟨.inr ?_, ?_, by simp⟩
    · rcases mem with hm | hm
      · exact Option.some.inj hm ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm
    · simpa [head c rfl] using least
  | c :: l, some b, m, h => by
    by_cases cb : keyLt c.1 b.1 = true
    · simp only [List.foldl_cons, cb, ↓reduceIte] at h
      obtain ⟨mem, least, head⟩ := chunkFold_least l (some c) h
      refine ⟨.inr ?_, ?_, fun y hy => ?_⟩
      · rcases mem with hm | hm
        · exact Option.some.inj hm ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ hm
      · simpa [head c rfl] using least
      · rw [← Option.some.inj hy]
        cases bm : keyLt b.1 m.1
        · rfl
        · simpa [head c rfl] using keyLt_trans cb bm
    · simp only [List.foldl_cons, cb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨mem, least, head⟩ := chunkFold_least l (some b) h
      refine ⟨mem.imp_right (List.mem_cons_of_mem _), ?_, head⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨?_, least⟩
      cases cm : keyLt c.1 m.1
      · rfl
      · rcases keyLt_or (b := b.1) cm with h' | h'
        · exact absurd h' cb
        · simp [head b rfl] at h'

/-- A candidate's key sums its chunk counts and ends with its RAM chunk count, and its
indicators fit one sheet after the fixed columns. -/
private theorem mem_chunkCandidates {b a : ℕ} {x : AddressChoice}
    (h : x ∈ chunkCandidates b a) : x.1.1 = x.2.1 + x.2.2 ∧ x.1.2.2.2 = x.2.2 ∧
      Protocol.Layout.fixedColumns + x.1.2.2.1 ≤ Protocol.Layout.width := by
  simp only [chunkCandidates, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨dB, -, dR, -, h⟩ := h
  split at h
  · cases h
  · next fits =>
    cases h
    exact ⟨rfl, rfl, Nat.le_of_not_lt fits⟩

/-- The placement of a candidate with nothing to place: its chunk counts and no sheet. -/
private def emptyCandidate (x : AddressChoice) : Candidate :=
  ⟨⟨x.2.1, x.2.2, 0, none, []⟩, x.1, false, false⟩

/-- With nothing to place, a candidate that fits one sheet places as itself. -/
private theorem placeCandidate_empty {logT b a : ℕ} (rows : logT ≤ maxLogRows)
    {x : AddressChoice} (h : x ∈ chunkCandidates b a) :
    Spec.Epoch1.placeCandidate logT ⟨[], []⟩ x none = some (emptyCandidate x) := by
  obtain ⟨key, bc, ram⟩ := x
  have room := (mem_chunkCandidates h).2.2
  simp only [Spec.Epoch1.placeCandidate, allocate, guard, rows, room, and_self, ↓reduceIte,
    Option.pure_def, Placement.prefixedSegments, Option.toList_none, List.flatMap_nil,
    List.append_nil, List.zipIdx_nil, List.map_nil, BEq.rfl, List.mergeSort_nil, List.foldlM_nil,
    Option.bind_eq_bind, Option.bind_some, tsub_self, List.length_nil, zero_le, decide_true,
    Bool.and_true, zero_add, Option.any_none, Order.lt_add_one_iff, Bool.and_self,
    List.any_eq_true, Bool.false_eq_true, and_false, exists_false, Option.isSome_none,
    List.getD_eq_getElem?_getD, not_lt_zero, not_false_eq_true, getElem?_neg, Option.getD_none,
    Bool.true_and, Bool.false_and, List.any_nil, emptyCandidate]

/-- With nothing to place, the search returns the candidate of least native key. -/
private theorem selectPlacement_empty {logT b a : ℕ} (rows : logT ≤ maxLogRows) :
    Spec.Epoch1.selectPlacement logT ⟨[], []⟩ (fun _ => 0) b a =
      ((chunkCandidates b a).mergeSort fun x y => keyLt x.1 y.1).head?.map
        fun c => (emptyCandidate c).placement := by
  have place : (chunkCandidates b a).filterMap
      (fun choice => Spec.Epoch1.placeCandidate logT ⟨[], []⟩ choice none) =
        (chunkCandidates b a).map emptyCandidate := by
    rw [← List.filterMap_eq_map]
    exact List.filterMap_congr fun x h => placeCandidate_empty rows h
  have order : ∀ x ∈ chunkCandidates b a, ∀ y ∈ chunkCandidates b a,
      keyLt x.1 y.1 = Candidate.before (emptyCandidate x) (emptyCandidate y) :=
    fun _ _ _ _ => rfl
  simp only [Spec.Epoch1.selectPlacement, place, ← List.map_mergeSort order, List.head?_map,
    Finset.sum_const_zero, ↓reduceIte, Option.pure_def, Option.bind_eq_bind]
  cases ((chunkCandidates b a).mergeSort fun x y => keyLt x.1 y.1).head? <;> rfl

/-! ### No records -/

/-- A header without records has no crossing segment. -/
private theorem prefix_of_records_nil {cfg : Bytecode.Configuration} {logT : ℕ}
    (header : Spec.Epoch1.Header cfg logT) (h : header.records = []) :
    header.prefix = ⟨[], []⟩ := by
  obtain ⟨logKRam, pc, records⟩ := header
  subst h
  simp only [Spec.Epoch1.Header.prefix, Spec.Epoch1.Prefix.mk.injEq, List.flatMap_eq_nil_iff,
    Spec.Epoch1.Header.straddlePrefix, Spec.Epoch1.straddleSegments, Spec.dyadicSpans,
    Spec.Epoch1.Header.familyReserved, Full.Epoch1.familyCapacity, List.filter_nil, List.map_nil,
    List.sum_nil, Nat.size_zero, List.range_zero, List.reverse_nil, implies_true,
    Spec.Epoch1.Header.straddlePackedReads, and_self]

/-- Base admission takes its chunk widths from `Verifier.layoutOf`. -/
private theorem layoutOf_of_admitBase {cfg : Bytecode.Configuration}
    {statement : Spec.ConfiguredStatement cfg} {logT logKRam : ℕ} {finalPc : UInt64}
    {base : Spec.BaseAdmitted cfg}
    (accepted : Spec.admitBase statement logT logKRam finalPc = .ok base) :
    layoutOf statement.program.logKBytecode logKRam = some base.widths := by
  have layout := admitBase_layoutWidths accepted
  cases admitted : Verifier.admitLayout logT statement.program.logKBytecode logKRam
      statement.program.lowestAddress.toNat with
  | error e => rw [admitted] at layout; cases layout
  | ok w =>
    rw [admitted] at layout
    rw [← Except.ok.inj layout]
    unfold Verifier.admitLayout at admitted
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at admitted
    repeat' first | contradiction | split at admitted
    cases admitted
    assumption

/-- A plain RV64I instance declares no record: the registration has no record key, and the
capacity check admits no entry outside the keys. -/
theorem records_eq_nil_of_rv64i {s : Shape} (hcfg : s.configuration = .rv64i)
    (i : Instance s) : s.records = [] := by
  have h := i.domain.capacities
  simp only [Full.Epoch1.Registration.capacitiesAdmitted, Bool.and_eq_true] at h
  have keys : Full.Epoch1.domainKeys s.registration.configuration = [] := by
    rw [show s.registration.configuration = .rv64i from hcfg]
    decide +kernel
  have count := h.1.2
  simp only [keys, List.flatMap_nil, List.filter_nil, List.length_nil, beq_iff_eq] at count
  exact List.eq_nil_of_length_eq_zero count.symm

/-- **Without records, both searches choose the same chunk counts.** The base widths that
`admitBase` takes from `Verifier.layoutOf` are the widths of the selected placement, and the
placement uses no extra sheet, no M part and no rectangle. -/
theorem placement_of_records_nil {s : Shape} (i : Instance s) (hrec : s.records = []) :
    i.base.widths = s.widths ∧ s.placement.logSheets = 0 ∧
      s.placement.integer = none ∧ s.placement.rects = [] := by
  have rows : s.logT ≤ maxLogRows := by have := i.placement.2.2.1; omega
  have selected := i.placement.1
  have capacity : (s.header i.finalPc).integerCapacity = fun _ => 0 := by
    funext k
    simp [Spec.Epoch1.Header.integerCapacity, Shape.header, hrec,
      Full.Epoch1.RecordEntries.capacityOf, Full.Epoch1.RecordEntries.get]
  rw [Spec.Epoch1.selectedPlacement, prefix_of_records_nil _ hrec, capacity,
    selectPlacement_empty rows] at selected
  obtain ⟨⟨kc, dBc, dRc⟩, head, hc⟩ := Option.map_eq_some_iff.mp selected
  have layout := layoutOf_of_admitBase i.checked
  rw [i.bytecode] at layout
  unfold layoutOf chunkCounts at layout
  rw [Option.map_map] at layout
  obtain ⟨⟨km, dBm, dRm⟩, fold, hm⟩ := Option.map_eq_some_iff.mp layout
  obtain ⟨memM, leastM, -⟩ := chunkFold_least _ none fold
  replace memM := memM.resolve_left nofun
  have memC := List.mem_mergeSort.mp (List.mem_of_mem_head? head)
  have key := keyLt_antisymm (leastM _ memC)
    (mergeSort_keyHead_least _ _ head _ (List.mem_mergeSort.mpr memM))
  obtain ⟨sc, rc, -⟩ := mem_chunkCandidates memC
  obtain ⟨sm, rm, -⟩ := mem_chunkCandidates memM
  simp only at key sc rc sm rm
  obtain ⟨rfl, -, -, rfl⟩ := key
  obtain rfl : dRc = dRm := rc.symm.trans rm
  obtain rfl : dBc = dBm := by omega
  simp only [Shape.widths, ← hc, ← hm]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The base widths of a plain RV64I instance are the widths of its placement.** -/
theorem baseWidths_eq_shapeWidths {s : Shape} (hcfg : s.configuration = .rv64i)
    (i : Instance s) : i.base.widths = s.widths :=
  (placement_of_records_nil i (records_eq_nil_of_rv64i hcfg i)).1

/-- The widths of an admitted context that matches a plain RV64I instance are the widths of the
instance's placement. -/
theorem AdmittedMatchesInstance.widths_eq_shapeWidths {s : Shape}
    {hcfg : s.configuration = .rv64i} {i : Instance s} {adm : Admitted}
    (m : AdmittedMatchesInstance hcfg i adm) : adm.widths = s.widths :=
  m.widths.trans (baseWidths_eq_shapeWidths hcfg i)

end BinaryJoltQed.Piop.Stages
