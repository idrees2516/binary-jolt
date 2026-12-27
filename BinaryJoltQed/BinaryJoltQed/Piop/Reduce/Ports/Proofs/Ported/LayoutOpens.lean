import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.ReadsAgree
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LayoutReads
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Increment
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Columns

/-!
# The fields of a layout geometry open its columns

A ported family built from its pointer layouts sends one field per group of reads. This file
proves that the readers find each sent column's value in the honest fields. That is
`FieldsOpenColumns` for `PortedGeometry.ofLayouts`.

How to read it. Each reader adds a group's field to the key's public constant. On any committed
indicator columns this sum is the key's read value (`PortedLayouts.digitValue`), which is the
column the descriptor reads (`LayoutReads.lean`). A column that does not depend on the lane is a record column in the
last coordinates (`gridColumn_recordOnly`).

The proof takes four laws as hypotheses. The plan lists every read the members use
(`PortedPlan.ListsReads`). Aliased keys share their linear part (`AliasesShareLinearParts`). A
direct read through a head entry carries nothing (`PortedPlan.DirectHeadsLaneFree`). A tile
selector is its tile (`plan.source`), and routed ports have words.

The indicator columns need not encode pointers. The fields and the summand columns read the
same functionals of them, so the law holds for all committed columns.

## Main results

* `gridColumn_recordOnly`: a lane-free grid column is its record column.
* `ofLayouts_read`: a listed reader's value is its column at the point.
* `ofLayouts_gridOpens`, `ofLayouts_recordOpens`: each sent read opens its column.
* `ofLayouts_fieldsOpenColumns`: the fields of a layout geometry open its columns.
-/

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (tailPoint)

/-! ### Grid columns that do not depend on the lane -/

section Columns

variable {l r : ℕ}

/-- The column of a sum of tables is the sum of their columns. -/
theorem gridColumn_add (a b : Vertex l → Vertex r → F128) :
    gridColumn (fun lane g => a lane g + b lane g) = gridColumn a + gridColumn b := by
  simp only [gridColumn, tableExtension, map_add, add_mul, Finset.sum_add_distrib]

/-- Renaming into the last coordinates keeps every variable's degree at most one. -/
theorem degreeOf_rename_natAdd_le (p : MvPolynomial (Fin r) F128)
    (degree : ∀ i, degreeOf i p ≤ 1) (i : Fin (l + r)) :
    degreeOf i (rename (Fin.natAdd l) p) ≤ 1 := by
  classical
  have injective : Function.Injective (Fin.natAdd l : Fin r → Fin (l + r)) := fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  by_cases h : ∃ j, Fin.natAdd l j = i
  · obtain ⟨j, rfl⟩ := h
    rw [degreeOf_rename_of_injective injective]
    exact degree j
  · rw [degreeOf_def, degrees_rename_of_injective injective, Multiset.count_eq_zero.mpr]
    · exact zero_le_one
    · simp only [Multiset.mem_map, not_exists, not_and]
      exact fun j _ hj => h ⟨j, hj⟩

/-- **A grid column that ignores the lane is its record column** in the last coordinates. -/
theorem gridColumn_recordOnly (t : Vertex r → F128) :
    gridColumn (lanes := l) (fun _ g => t g) = rename (Fin.natAdd l) (recordColumn t) := by
  have recordDegree : ∀ i, degreeOf i (recordColumn t) ≤ 1 := fun i => by
    rw [recordColumn, extension_eq]
    exact MLE_degreeOf _ i
  refine eq_of_degreeOf_le_one_of_eval_zeroOne_eq _ _ (fun i => ?_)
    (degreeOf_rename_natAdd_le _ recordDegree) fun v => ?_
  · rw [gridColumn, extension_eq]
    exact MLE_degreeOf _ i
  · rw [← vertex_cast, eval_gridColumn, eval_rename]
    exact (eval_column t (recordPart v)).symm

/-- The last `r` coordinates of the window's tail are the tail of length `r`. -/
theorem tailPoint_natAdd {n : ℕ} (point : Fin n → F128) (fits : l + r ≤ n) (j : Fin r) :
    tailPoint (l + r) point (Fin.natAdd l j) = tailPoint r point j := by
  have small := j.isLt
  have inside : n - (l + r) + (l + j) < n := by omega
  have inside' : n - r + j < n := by omega
  simp only [tailPoint, Fin.val_natAdd]
  rw [dite_eq_left inside, dite_eq_left inside']
  exact congrArg point (Fin.ext (by simp only; omega))

/-- A lane-free grid column at the window's tail is its record column at the record tail. -/
theorem eval_gridColumn_recordOnly {n : ℕ} (point : Fin n → F128) (fits : l + r ≤ n)
    (t : Vertex r → F128) :
    eval (tailPoint (l + r) point) (gridColumn (lanes := l) fun _ g => t g) =
      eval (tailPoint r point) (recordColumn t) := by
  have tail : tailPoint (l + r) point ∘ Fin.natAdd l = tailPoint r point :=
    funext fun j => tailPoint_natAdd point fits j
  rw [gridColumn_recordOnly, eval_rename, tail]

end Columns

/-! ### Word forms and flags among the candidates -/

/-- A used and routed port's word form is among the family's word forms. -/
theorem mem_wordForms {flavours ports : ℕ} (words : Fin flavours → Fin ports → ℕ)
    (routes : Fin flavours → Fin ports → Bool) (f : Fin flavours) (π : Fin ports)
    (active : 0 < words f π) (routed : routes f π = true) :
    (π.val, words f π) ∈ wordForms words routes := by
  unfold wordForms
  rw [List.mem_eraseDups, List.mem_flatMap]
  exact ⟨f, List.mem_finRange f, List.mem_map.mpr
    ⟨π, List.mem_filter.mpr ⟨List.mem_finRange π, by simp [active, routed]⟩, rfl⟩⟩

/-- The point of a cycle endpoint is the point of its place. -/
theorem PortedPoints.placePoint_place (points : PortedPoints) (e : CycleEndpoint) :
    points.placePoint e.place = points.cycle e := by
  cases e <;> rfl

namespace PortedPlan

variable {recordBits flavours ports : ℕ} (plan : PortedPlan recordBits flavours ports)
  (layouts : PortedLayouts ports) (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool)

/-- Every word form is a candidate. -/
theorem word_mem (w : ℕ) (hw : w < (wordForms words routes).length) :
    (EndpointKey.word w, (none : Option (PointerOf × ℕ))) ∈ plan.candidateReads layouts words routes := by
  unfold candidateReads EndpointShape.candidates
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ ?_)))
  exact List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩

/-- The flag of an active flavour with a flag selector is a candidate. -/
theorem flag_mem (f : Fin flavours) (source : plan.source f = .flag) (π : Fin ports)
    (active : 0 < words f π) :
    (EndpointKey.flag f, (none : Option (PointerOf × ℕ))) ∈ plan.candidateReads layouts words routes := by
  unfold candidateReads EndpointShape.candidates
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ ?_)))
  refine List.mem_map.mpr ⟨f.val, ?_, rfl⟩
  unfold sentFlags
  refine List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨List.mem_finRange f, ?_⟩, rfl⟩
  simp only [source, Bool.true_and, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨π, active⟩

end PortedPlan

/-! ### The flag and word keys -/

namespace PortedLayouts

variable {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports) (points : PortedPoints) (origin : ℕ)
  (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
  (selector : Fin flavours → Vertex recordBits → F128)
  (increment : Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (draws : Fin layouts.mirrorDraws → F128)

/-- A flag key reads its flavour's selector. -/
theorem keyRead_flag (f : Fin flavours) (lane : Vertex laneBits) (g : Vertex recordBits) :
    layouts.keyLinear points origin words routes selector increment indicator draws (.flag f) lane g +
      layouts.keyConstant points origin (.flag f) lane = selector f g := by
  simp [keyLinear, keyConstant, keyDigitRead]

/-- A word key of a used and routed port reads its port's masked increment. -/
theorem keyRead_word (f : Fin flavours) (π : Fin ports) (active : 0 < words f π)
    (routed : routes f π = true) (lane : Vertex laneBits) (g : Vertex recordBits) :
    layouts.keyLinear points origin words routes selector increment indicator draws
        (.word ((wordForms words routes).idxOf (π.val, words f π))) lane g +
      layouts.keyConstant points origin (.word ((wordForms words routes).idxOf (π.val, words f π))) lane =
      laneMask (words f π) (increment π) lane g := by
  have mem := mem_wordForms words routes f π active routed
  have found : (wordForms words routes)[(wordForms words routes).idxOf (π.val, words f π)]? =
      some (π.val, words f π) := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem), List.getElem_idxOf]
  simp [keyLinear, keyConstant, keyDigitRead, found]

end PortedLayouts

/-! ### The readers of a layout geometry -/

section Readers

variable {O : OracleBundle} {S : Type} {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports) (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
  (selector : O.Data → Fin flavours → Vertex recordBits → F128)
  (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (plan : PortedPlan recordBits flavours ports) (pointBits : ℕ) (claims : PortedClaims S)
  (degrees : PortedDegrees laneBits recordBits)

/-- **A listed reader's value is its column at the point.** The reader adds the key's group
field to its constant. When the key's linear part plus constant is `table`, this is the
column of `table` at the window's tail. -/
theorem ofLayouts_read (data : O.Data) (draws : Fin layouts.mirrorDraws → F128) {n : ℕ}
    (point : Fin n → F128) (fits : laneBits + recordBits ≤ n)
    (aliases : AliasesShareLinearParts plan.constantRead plan.aliasClass
      (plan.candidateReads layouts words routes)
      (layouts.keyLinear points plan.origin words routes (selector data) (increment data)
        (indicator data) draws))
    (c : EndpointKey × Option (PointerOf × ℕ)) (mem : c ∈ plan.candidateReads layouts words routes)
    (table : Vertex laneBits → Vertex recordBits → F128)
    (column : ∀ lane g, layouts.keyLinear points plan.origin words routes (selector data)
        (increment data) (indicator data) draws c.1 lane g +
      layouts.keyConstant points plan.origin c.1 lane = table lane g) :
    plan.read (laneBits := laneBits) layouts points words routes
        ⟨List.ofFn ((PortedGeometry.ofLayouts (S := S) layouts points indicator words
          routes selector increment plan pointBits claims degrees).fieldValues data draws
          (tailPoint (laneBits + recordBits) point)), List.ofFn point⟩ c.1 =
      eval (tailPoint (laneBits + recordBits) point) (gridColumn table) := by
  have zero : eval (tailPoint (laneBits + recordBits) point)
      (gridColumn (0 : Vertex laneBits → Vertex recordBits → F128)) = 0 := by
    simp [gridColumn, tableExtension]
  obtain rfl : table = fun lane g => layouts.keyLinear points plan.origin words routes (selector data)
      (increment data) (indicator data) draws c.1 lane g +
      layouts.keyConstant points plan.origin c.1 lane :=
    funext fun lane => funext fun g => (column lane g).symm
  unfold PortedPlan.read PortedPlan.endpointConstant
  simp only [PortedEnd.tail_ofFn _ point _ fits]
  rw [ofLayouts_fieldValues]
  refine (readerValue_of_listed plan.constantRead plan.aliasClass _ _
    (fun t => eval (tailPoint (laneBits + recordBits) point) (gridColumn t)) zero _
    aliases c mem).trans ?_
  rw [gridColumn_add, map_add]

end Readers

/-! ### The fields open the columns -/

section Opens

variable {O : OracleBundle} {S : Type} {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports) (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool)
  (selector : O.Data → Fin flavours → Vertex recordBits → F128)
  (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (inWeight outWeight : S → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (plan : PortedPlan recordBits flavours ports) (pointBits : ℕ) (claims : PortedClaims S)
  (degrees : PortedDegrees laneBits recordBits)

/-- The ported descriptor of a layout geometry. -/
local notation "layoutDescriptor" => PortedDescriptor.ofGeometry laneBits recordBits flavours
  ports words routes selector increment inWeight outWeight (PortedGeometry.ofLayouts layouts
  points indicator words routes selector increment plan pointBits claims degrees)

/-- A flag selector reads its flag key. -/
theorem ofLayouts_selectorValue_flag (f : Fin flavours) (source : plan.source f = .flag)
    (e : PortedEnd) :
    (PortedGeometry.ofLayouts (S := S) (laneBits := laneBits) layouts points indicator words
        routes selector increment plan pointBits claims degrees).selectorValue e f =
      plan.read (laneBits := laneBits) layouts points words routes e (.flag f) := by
  simp only [PortedGeometry.ofLayouts, source]

/-- A tile selector reads its tile's record column at the endpoint's tail. -/
theorem ofLayouts_selectorValue_tile (f : Fin flavours) (table : Vertex recordBits → F128)
    (source : plan.source f = .tile table) (e : PortedEnd) :
    (PortedGeometry.ofLayouts (S := S) (laneBits := laneBits) layouts points indicator words
        routes selector increment plan pointBits claims degrees).selectorValue e f =
      eval (e.tail recordBits) (recordColumn table) := by
  simp only [PortedGeometry.ofLayouts, source]

/-- A direct read with no head entry reads its direct key. -/
theorem ofLayouts_directValue_none (π : Fin ports) (u : Fin (layouts.baseWidths π).length)
    (direct : plan.directHead π u = none)
    (e : PortedEnd) :
    (PortedGeometry.ofLayouts (S := S) (laneBits := laneBits) layouts points indicator words
        routes selector increment plan pointBits claims degrees).directValue e π u =
      plan.read (laneBits := laneBits) layouts points words routes e (.direct π u) := by
  simp only [PortedGeometry.ofLayouts, direct]

/-- A direct read through a head entry reads that entry's key. -/
theorem ofLayouts_directValue_some (π : Fin ports) (u : Fin (layouts.baseWidths π).length)
    (carryIn carryOut : Bool)
    (direct : plan.directHead π u = some (carryIn, carryOut)) (e : PortedEnd) :
    (PortedGeometry.ofLayouts (S := S) (laneBits := laneBits) layouts points indicator words
        routes selector increment plan pointBits claims degrees).directValue e π u =
      plan.read (laneBits := laneBits) layouts points words routes e (.head π u carryIn carryOut) := by
  simp only [PortedGeometry.ofLayouts, direct]

/-- A routed port's word value reads its word key. -/
theorem ofLayouts_wordValue_routed (f : Fin flavours) (π : Fin ports) (routed : routes f π = true)
    (e : PortedEnd) :
    (PortedGeometry.ofLayouts (S := S) (laneBits := laneBits) layouts points indicator words
        routes selector increment plan pointBits claims degrees).wordValue e f π =
      plan.read (laneBits := laneBits) layouts points words routes e
        (.word ((wordForms words routes).idxOf (π.val, words f π))) := by
  show (if routes f π then _ else 0) = _
  rw [ite_eq_left routed]

variable {layouts points indicator words routes selector increment plan}

/-- **The sent grid reads of a layout geometry open their columns.** -/
theorem ofLayouts_gridOpens (lists : plan.ListsReads layouts words routes)
    (aliases : ∀ data draws, AliasesShareLinearParts plan.constantRead plan.aliasClass
      (plan.candidateReads layouts words routes)
      (layouts.keyLinear points plan.origin words routes (selector data) (increment data)
        (indicator data) draws))
    (tiles : ∀ f table, plan.source f = .tile table → ∀ data, selector data f = table)
    (routed : ∀ f π, routes f π = true → 0 < words f π)
    (slice : (layoutDescriptor).Draws) (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (fits : laneBits + recordBits ≤ n) (read : (layoutDescriptor).GridRead)
    (sent : (layoutDescriptor).GridSent read) :
    (layoutDescriptor).gridValue
        ⟨List.ofFn ((layoutDescriptor).fieldValues data
          ((layoutDescriptor).mirrorCoefficients slice) (tailPoint (laneBits + recordBits) point)),
          List.ofFn point⟩ read =
      eval (tailPoint (laneBits + recordBits) point)
        ((layoutDescriptor).gridColumnOf data read) := by
  have opens := fun draws => ofLayouts_read (S := S) layouts points _ words routes selector
    increment plan pointBits claims degrees data draws point fits (aliases _ draws)
  cases read with
  | selector f =>
    obtain ⟨π, active⟩ := sent
    cases source : plan.source f with
    | flag =>
      exact (ofLayouts_selectorValue_flag layouts points indicator words
        routes selector increment plan pointBits claims degrees f source _).trans (opens _ _
        (plan.flag_mem layouts words routes f source π active) _ fun lane g => layouts.keyRead_flag points
    _ words routes _ _ _ _ f lane g) | tile table =>
      refine (ofLayouts_selectorValue_tile layouts points indicator
        words routes selector increment plan pointBits claims degrees f table source _).trans ?_
      rw [PortedEnd.tail_ofFn _ point _ (by omega), ← tiles f table source data]
      exact (eval_gridColumn_recordOnly point fits (selector data f)).symm
  | word f π =>
    have active := routed f π sent
    exact (ofLayouts_wordValue_routed layouts points indicator words
      routes selector increment plan pointBits claims degrees f π sent _).trans
      (opens _ _ (plan.word_mem layouts words routes _ (List.idxOf_lt_length_of_mem
        (mem_wordForms words routes f π active sent))) _ fun lane g =>
        layouts.keyRead_word points _ words routes _ _ _ _ f π active sent lane g)
  | cycle e u =>
    exact opens _ _ (lists.cycle e u fun value => by subst value; exact sent)
      (fun _ g => layouts.digitValue points plan.origin 0 (indicator data) (.cycle e.place u) g)
      fun lane g => layouts.keyRead_cycle_value points _ words routes _ _ _ _ e.place u lane g
  | head π t k =>
    exact opens _ _ (lists.head π t k) _ fun lane g =>
      layouts.keyRead_head_value points _ words routes _ _ _ _ π k _ _ lane g

/-- **The sent record reads of a layout geometry open their columns.** -/
theorem ofLayouts_recordOpens (lists : plan.ListsReads layouts words routes)
    (aliases : ∀ data draws, AliasesShareLinearParts plan.constantRead plan.aliasClass
      (plan.candidateReads layouts words routes)
      (layouts.keyLinear points plan.origin words routes (selector data) (increment data)
        (indicator data) draws))
    (heads : plan.DirectHeadsLaneFree layouts)
    (tiles : ∀ f table, plan.source f = .tile table → ∀ data, selector data f = table)
    (slice : (layoutDescriptor).Draws) (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (fits : laneBits + recordBits ≤ n) (read : (layoutDescriptor).RecordRead)
    (sent : (layoutDescriptor).RecordSent read) :
    (layoutDescriptor).recordValue
        ⟨List.ofFn ((layoutDescriptor).fieldValues data
          ((layoutDescriptor).mirrorCoefficients slice) (tailPoint (laneBits + recordBits) point)),
          List.ofFn point⟩ read =
      eval (tailPoint recordBits point) ((layoutDescriptor).recordColumnOf slice data read) := by
  have opens := fun draws c mem (t : Vertex recordBits → F128) column =>
    (ofLayouts_read (S := S) layouts points _ words routes selector increment plan
      pointBits claims degrees data draws point fits
      (aliases _ draws) c mem (fun _ g => t g) column).trans
      (eval_gridColumn_recordOnly point fits t)
  cases read with
  | selector f =>
    obtain ⟨π, active⟩ := sent
    cases source : plan.source f with
    | flag =>
      exact (ofLayouts_selectorValue_flag layouts points indicator words
        routes selector increment plan pointBits claims degrees f source _).trans (opens _ _
        (plan.flag_mem layouts words routes f source π active) _ fun lane g => layouts.keyRead_flag points
    _ words routes _ _ _ _ f lane g) | tile table =>
      refine (ofLayouts_selectorValue_tile layouts points indicator
        words routes selector increment plan pointBits claims degrees f table source _).trans ?_
      rw [PortedEnd.tail_ofFn _ point _ (by omega), ← tiles f table source data]
      rfl
  | carry f π j k =>
    exact opens _ _ (lists.carry f π j k (Nat.lt_sub_iff_add_lt'.mp k.isLt)) _ fun lane g =>
      layouts.keyRead_carry_value points _ words routes _ _ _ _ π _ _ _ lane g
  | direct π u =>
    have mirrored : (layouts.baseWidths π).get u ≠ 1 := bne_iff_ne.mp sent
    have mem := lists.direct π u mirrored
    cases direct : plan.directHead π u with
    | none =>
      rw [direct] at mem
      exact (ofLayouts_directValue_none layouts points indicator words
        routes selector increment plan pointBits claims degrees π u direct _).trans (opens _ _ mem _ fun
        lane g => layouts.keyRead_direct_value points _ words routes _ _ _ _ π u lane g)
    | some carries =>
      obtain ⟨carryIn, carryOut⟩ := carries
      obtain ⟨rfl, rfl, free⟩ := heads π u carryIn carryOut direct
      rw [direct] at mem
      exact (ofLayouts_directValue_some layouts points indicator words
        routes selector increment plan pointBits claims degrees π u false false direct _).trans (opens _ _
        mem _ fun lane g =>
          layouts.keyRead_directHead_value points _ words routes _ _ _ _ π u free lane g)
  | mirror π u =>
    have mirrored : (layouts.baseWidths π).get u ≠ 1 := bne_iff_ne.mp sent
    exact opens _ _ (lists.mirror π u mirrored) _ fun lane g =>
      layouts.keyRead_mirror_value points _ words routes _ _ _ _ π u lane g
  | padding π =>
    exact opens _ _ (lists.padding π sent) _ fun lane g =>
      layouts.keyRead_padding_value points plan.origin words routes (selector data)
        (increment data) (indicator data) (PortedDescriptor.mirrorCoefficients _ slice) π lane g

/-- **The fields of a layout geometry open its columns.** The readers find each sent column's
value in the honest fields.

How to read it. The committed indicator columns are arbitrary: they need not encode pointers.
`lists`, `aliases` and `heads` are the plan's laws. `tiles` says a tile
selector is its tile. `routed` says a routed port has words. -/
theorem ofLayouts_fieldsOpenColumns
    (lists : plan.ListsReads layouts words routes)
    (aliases : ∀ data draws, AliasesShareLinearParts plan.constantRead plan.aliasClass
      (plan.candidateReads layouts words routes)
      (layouts.keyLinear points plan.origin words routes (selector data) (increment data)
        (indicator data) draws))
    (heads : plan.DirectHeadsLaneFree layouts)
    (tiles : ∀ f table, plan.source f = .tile table → ∀ data, selector data f = table)
    (routed : ∀ f π, routes f π = true → 0 < words f π) :
    (layoutDescriptor).FieldsOpenColumns where
  shape := ⟨routed, fun _ _ listed => (Finset.mem_filter.mp listed).2⟩
  grid slice data _ point fits read sent :=
    ofLayouts_gridOpens inWeight outWeight pointBits claims degrees lists aliases tiles
      routed slice data point fits read sent
  record slice data _ point fits read sent :=
    ofLayouts_recordOpens inWeight outWeight pointBits claims degrees lists aliases
      heads tiles slice data point fits read sent

end Opens

end BinaryJoltQed.Piop.Reduce.Ports.Ported
