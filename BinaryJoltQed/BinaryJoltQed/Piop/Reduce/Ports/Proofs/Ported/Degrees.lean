import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Scopes
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Columns
import BinaryJoltQed.Piop.Memory.Read.Proofs.PairDegree

/-!
# The scoped degrees fit a ported family's members

Rust computes each member's round degrees from its columns' scopes (`scopedDegree`). This file
proves that those degrees bound the members' summands. A column has degree at most one in every
variable, since it is a multilinear extension. It has degree zero in a round outside its scope,
since its table ignores that bit. So a product has degree at most the number of its factors in
scope, which is the term's count in Rust.

## Main statements

* `PortedScopes.degreeOf_access_le`, `degreeOf_write_le`, `degreeOf_bounds_le`,
  `degreeOf_oneHot_le`: each summand fits its scoped degrees.
* `PortedScopes.degreeOf_incrementSummand_le`: the residual summand fits the scoped write degrees.
* `PortedScopes.degreeLaws`: the degree laws of a descriptor whose degrees are the scoped ones.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Memory.Read (IgnoresCoordinate degreeOf_mle_of_ignores)

variable {O : OracleBundle} {S : Type}

/-! ### The degree rule -/

/-- **A term's count is at most the degree of the round.** -/
theorem countP_le_scopedDegree {slots round : ℕ} {terms : List (List ColumnScope)}
    {term : List ColumnScope} (mem : term ∈ terms) :
    term.countP (fun scope => scope.uses slots round) ≤ scopedDegree slots terms round := by
  induction terms with
  | nil => simp at mem
  | cons head tail ih =>
    simp only [scopedDegree, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp mem with rfl | mem
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih mem)

/-- **Every round has degree at least one**, as the host requires. -/
theorem one_le_scopedDegree (slots round : ℕ) (terms : List (List ColumnScope)) :
    1 ≤ scopedDegree slots terms round := by
  induction terms with
  | nil => simp [scopedDegree]
  | cons head tail ih =>
    simp only [scopedDegree, List.foldr_cons] at ih ⊢
    exact le_max_of_le_right ih

/-- A record-scoped column depends on every round. -/
@[simp] theorem ColumnScope.record_uses (lanes round : ℕ) :
    (ColumnScope.record lanes).uses lanes round = true := by
  unfold ColumnScope.uses ColumnScope.record
  split_ifs with h <;> simp [h]

/-- In a window without lane bits, a column depends on a round when it depends on the records. -/
@[simp] theorem ColumnScope.uses_zero (scope : ColumnScope) (round : ℕ) :
    scope.uses 0 round = scope.calls := by
  simp [ColumnScope.uses]

/-- A call-scoped column ignores only lane bits. -/
theorem ColumnScope.lt_of_call_uses {lanes round : ℕ}
    (h : ColumnScope.call.uses lanes round = false) : round < lanes := by
  by_contra hr
  simp [ColumnScope.uses, ColumnScope.call, hr] at h

/-- A slot-scoped column ignores only record bits. -/
theorem ColumnScope.le_of_slot_uses {lanes round : ℕ}
    (h : (ColumnScope.slot lanes).uses lanes round = false) : lanes ≤ round := by
  by_contra hr
  simp [ColumnScope.uses, ColumnScope.slot, Nat.lt_of_not_le hr] at h

/-! ### Columns on the lane-and-record grid -/

section Grid

variable {lanes records : ℕ}

/-- Flipping a lane bit leaves the record part. -/
theorem recordPart_update_of_lt (vertex : Vertex (lanes + records)) (i : Fin (lanes + records))
    (lt : (i : ℕ) < lanes) (bit : Fin 2) :
    recordPart (Function.update vertex i bit) = recordPart vertex := by
  funext j
  simp only [recordPart]
  refine Function.update_of_ne (fun h => ?_) _ _
  have := congrArg Fin.val h
  simp at this
  omega

/-- Flipping a record bit leaves the lane part. -/
theorem lanePart_update_of_le (vertex : Vertex (lanes + records)) (i : Fin (lanes + records))
    (le : lanes ≤ (i : ℕ)) (bit : Fin 2) :
    lanePart (Function.update vertex i bit) = lanePart vertex := by
  funext j
  simp only [lanePart]
  refine Function.update_of_ne (fun h => ?_) _ _
  have := congrArg Fin.val h
  simp at this
  omega

/-- Flipping a lane bit flips the same bit of the lane part. -/
theorem lanePart_update_of_lt (vertex : Vertex (lanes + records)) (i : Fin (lanes + records))
    (lt : (i : ℕ) < lanes) (bit : Fin 2) :
    lanePart (Function.update vertex i bit) =
      Function.update (lanePart vertex) ⟨i, lt⟩ bit := by
  funext j
  simp only [lanePart, Function.update_apply, Fin.ext_iff, Fin.val_castAdd]

/-- **A grid column has degree zero in a bit its table ignores.** -/
theorem degreeOf_gridColumn_eq_zero (table : Vertex lanes → Vertex records → F128)
    (i : Fin (lanes + records))
    (ignores : IgnoresCoordinate (fun vertex => table (lanePart vertex) (recordPart vertex)) i) :
    (gridColumn table).degreeOf i = 0 := by
  rw [gridColumn, extension_eq]
  exact degreeOf_mle_of_ignores _ i ignores

/-- **A grid column's degree in a round is at most one if its scope uses the round, else zero.**
The premise says the table ignores every bit outside the scope. -/
theorem degreeOf_gridColumn_le_scope (table : Vertex lanes → Vertex records → F128)
    (scope : ColumnScope)
    (ignores : ∀ i : Fin (lanes + records), scope.uses lanes i = false →
      IgnoresCoordinate (fun vertex => table (lanePart vertex) (recordPart vertex)) i)
    (round : Fin (lanes + records)) :
    (gridColumn table).degreeOf round ≤ if scope.uses lanes round then 1 else 0 := by
  by_cases h : scope.uses lanes round
  · rw [ite_eq_left h, gridColumn, extension_eq]
    exact MLE_degreeOf _ _
  · rw [ite_eq_right h, degreeOf_gridColumn_eq_zero table round (ignores round (by simpa using h))]

/-- A table of the records only fits the call scope. -/
theorem degreeOf_recordTable_le (table : Vertex records → F128) (round : Fin (lanes + records)) :
    (gridColumn fun (_ : Vertex lanes) record => table record).degreeOf round ≤
      if ColumnScope.call.uses lanes round then 1 else 0 :=
  degreeOf_gridColumn_le_scope _ _ (fun i h vertex bit => by
    simp only [recordPart_update_of_lt vertex i (ColumnScope.lt_of_call_uses h)]) round

/-- A table of the lanes only fits the slot scope. -/
theorem degreeOf_laneTable_le (table : Vertex lanes → F128) (round : Fin (lanes + records)) :
    (gridColumn fun lane (_ : Vertex records) => table lane).degreeOf round ≤
      if (ColumnScope.slot lanes).uses lanes round then 1 else 0 :=
  degreeOf_gridColumn_le_scope _ _ (fun i h vertex bit => by
    simp only [lanePart_update_of_le vertex i (ColumnScope.le_of_slot_uses h)]) round

/-- Any grid column fits the record scope. -/
theorem degreeOf_gridColumn_le_record (table : Vertex lanes → Vertex records → F128)
    (round : Fin (lanes + records)) :
    (gridColumn table).degreeOf round ≤
      if (ColumnScope.record lanes).uses lanes round then 1 else 0 :=
  degreeOf_gridColumn_le_scope _ _ (fun i h => by simp at h) round

end Grid

/-! ### Products and sums -/

section Algebra

variable {n : ℕ} {i : Fin n}

/-- A product's degree is at most the sum of its factors' bounds. -/
theorem degreeOf_mul_le_of {a b : MvPolynomial (Fin n) F128} {m k : ℕ}
    (ha : a.degreeOf i ≤ m) (hb : b.degreeOf i ≤ k) : (a * b).degreeOf i ≤ m + k :=
  (degreeOf_mul_le i a b).trans (Nat.add_le_add ha hb)

/-- A sum's degree is at most a bound on every summand. -/
theorem degreeOf_sum_le_of {α : Type} {s : Finset α} {p : α → MvPolynomial (Fin n) F128} {m : ℕ}
    (h : ∀ j ∈ s, (p j).degreeOf i ≤ m) : (∑ j ∈ s, p j).degreeOf i ≤ m :=
  (degreeOf_sum_le i s p).trans (Finset.sup_le h)

/-- A sum of two has degree at most a bound on both. -/
theorem degreeOf_add_le_of {a b : MvPolynomial (Fin n) F128} {m : ℕ}
    (ha : a.degreeOf i ≤ m) (hb : b.degreeOf i ≤ m) : (a + b).degreeOf i ≤ m :=
  (degreeOf_add_le i a b).trans (max_le ha hb)

/-- A product of `k` factors of degree at most `m` has degree at most `k * m`. -/
theorem degreeOf_prod_le_of {k m : ℕ} {p : Fin k → MvPolynomial (Fin n) F128}
    (h : ∀ j, (p j).degreeOf i ≤ m) : (∏ j, p j).degreeOf i ≤ k * m := by
  refine (degreeOf_prod_le i _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => h j

/-- A constant has degree zero. -/
theorem aeval_C_formula {Read : Type} (c : Read → MvPolynomial (Fin n) F128) (a : F128) :
    aeval (Sum.elim c X) (C a : MvPolynomial (Read ⊕ Fin n) F128) = C a := by
  rw [aeval_C, algebraMap_eq]

/-- A list's count is the sum of its indicators. -/
theorem countP_ofFn {α : Type} {k : ℕ} (g : Fin k → α) (p : α → Bool) :
    (List.ofFn g).countP p = ∑ j, if p (g j) then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Fin.sum_univ_succ]
    exact Nat.add_comm _ _

end Algebra

/-! ### Record columns -/

/-- A record column has degree at most one in every record bit. -/
theorem degreeOf_recordColumn_le {m : ℕ} (table : Vertex m → F128) (round : Fin m) :
    (recordColumn table).degreeOf round ≤ 1 := by
  rw [recordColumn, extension_eq]
  exact MLE_degreeOf _ _

/-- The equality polynomial has degree at most one in every bit. -/
theorem degreeOf_equality_le {m : ℕ} (point : Fin m → F128) (round : Fin m) :
    (equalityPolynomial point).degreeOf round ≤ 1 := by
  rw [equality_eq]
  exact eqPolynomial_degreeOf _ _

/-! ### The members of a descriptor -/

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- **The cycle prefix fits its scopes**: its digits depend on the record bits only. -/
theorem degreeOf_cycle_le (data : O.Data) (point : CycleEndpoint)
    (round : Fin (descriptor.laneBits + descriptor.recordBits)) :
    (∏ chunk, gridColumn fun (_ : Vertex descriptor.laneBits) record =>
        descriptor.cycle data point chunk record).degreeOf round ≤
      (List.replicate descriptor.cycleChunks ColumnScope.call).countP
        (fun scope => scope.uses descriptor.laneBits round) := by
  rw [List.countP_replicate]
  refine (degreeOf_prod_le_of fun chunk => degreeOf_recordTable_le _ round).trans ?_
  split_ifs <;> simp

/-- **The mask fits its scope**: it depends on the lane bits only, and Rust drops it when it is
one on every lane. -/
theorem degreeOf_mask_le (column : descriptor.GridRead →
      MvPolynomial (Fin (descriptor.laneBits + descriptor.recordBits)) F128) (words : ℕ)
    (round : Fin (descriptor.laneBits + descriptor.recordBits)) :
    (aeval (Sum.elim column X) (descriptor.maskFactor words)).degreeOf round ≤
      (if words < 2 ^ descriptor.laneBits then [ColumnScope.slot descriptor.laneBits]
        else []).countP (fun scope => scope.uses descriptor.laneBits round) := by
  unfold maskFactor
  split_ifs
  · rw [public_subst]
    simp only [List.countP_cons, List.countP_nil, zero_add]
    exact degreeOf_laneTable_le (records := descriptor.recordBits)
      (fun lane => if vertexIndex lane < words then (1 : F128) else 0) round
  · simp

end PortedDescriptor

namespace PortedScopes

variable {descriptor : PortedDescriptor O S} (scopes : PortedScopes descriptor)

/-- **A head factor fits its scope**, by the law that it ignores the lane bits outside its
range. -/
theorem degreeOf_head_le (data : O.Data) (π : Fin descriptor.ports)
    (term : Fin (descriptor.headTerms π)) (factor : Fin (descriptor.headFactors π term))
    (round : Fin (descriptor.laneBits + descriptor.recordBits)) :
    (gridColumn (descriptor.head data π term factor)).degreeOf round ≤
      if (scopes.gridScope (.head π term factor)).uses descriptor.laneBits round then 1 else 0 := by
  refine degreeOf_gridColumn_le_scope _ _ (fun i h vertex bit => ?_) round
  have lt : (i : ℕ) < descriptor.laneBits := by
    by_contra hr
    simp [gridScope, ColumnScope.uses, hr] at h
  have out : ¬ ((scopes.headLanes π term factor).1 ≤ ((⟨i, lt⟩ : Fin descriptor.laneBits) : ℕ) ∧
      ((⟨i, lt⟩ : Fin descriptor.laneBits) : ℕ) < (scopes.headLanes π term factor).2) := by
    have h' := h
    simp only [gridScope, ColumnScope.uses, lt, ↓reduceIte] at h'
    exact of_decide_eq_false h'
  simp only [lanePart_update_of_lt vertex i lt, recordPart_update_of_lt vertex i lt]
  exact scopes.head_ignores data π term factor ⟨i, lt⟩ out _ _ _

/-- **A head product fits its scopes**: its degree is at most its count. -/
theorem degreeOf_headProduct_le (data : O.Data) (π : Fin descriptor.ports)
    (term : Fin (descriptor.headTerms π))
    (round : Fin (descriptor.laneBits + descriptor.recordBits)) :
    (∏ factor, gridColumn (descriptor.head data π term factor)).degreeOf round ≤
      (scopes.headScopes π term).countP (fun scope => scope.uses descriptor.laneBits round) := by
  rw [headScopes, countP_ofFn]
  exact (degreeOf_prod_le round _ _).trans
    (Finset.sum_le_sum fun factor _ => scopes.degreeOf_head_le data π term factor round)

/-- The access term of a head product of a used port is a term of the access member. -/
theorem accessTerm_mem (f : Fin descriptor.flavours) (π : Fin descriptor.ports)
    (term : Fin (descriptor.headTerms π)) (used : 0 < descriptor.words f π) :
    scopes.accessTerm f π term ∈ scopes.accessTerms :=
  List.mem_flatMap.2 ⟨f, List.mem_finRange f, List.mem_flatMap.2 ⟨π, List.mem_finRange π, by
    rw [ite_eq_left used]
    exact List.mem_map.2 ⟨term, List.mem_finRange term, rfl⟩⟩⟩

/-- **The access summand fits the scoped access degrees.** -/
theorem degreeOf_access_le (statement : S) (data : O.Data)
    (round : Fin (descriptor.laneBits + descriptor.recordBits)) :
    (formulaPolynomial (descriptor.gridColumnOf data)
      (descriptor.accessFormula statement)).degreeOf round ≤ scopes.accessDegrees round := by
  unfold formulaPolynomial PortedDescriptor.accessFormula
  rw [map_sum]
  refine degreeOf_sum_le_of fun f _ => ?_
  rw [map_sum]
  refine degreeOf_sum_le_of fun π _ => ?_
  by_cases used : 0 < descriptor.words f π
  swap
  · rw [ite_eq_right used, map_zero, degreeOf_zero]
    exact Nat.zero_le _
  rw [ite_eq_left used]
  simp only [map_mul, aeval_C_formula, public_subst, read_subst, PortedDescriptor.cyclePrefix,
    PortedDescriptor.headSum, map_prod, map_sum, Finset.mul_sum, PortedDescriptor.gridColumnOf]
  refine degreeOf_sum_le_of fun term _ =>
    le_trans ?_ (countP_le_scopedDegree (scopes.accessTerm_mem f π term used))
  refine (degreeOf_mul_le_of (degreeOf_mul_le_of (degreeOf_mul_le_of (degreeOf_mul_le_of
    (degreeOf_mul_le_of (degreeOf_C _ round).le
      (degreeOf_gridColumn_le_record (descriptor.inWeight statement π) round))
      (descriptor.degreeOf_mask_le _ (descriptor.words f π) round))
      (degreeOf_recordTable_le (descriptor.selector data f) round))
      (descriptor.degreeOf_cycle_le data .read round))
      (scopes.degreeOf_headProduct_le data π term round)).trans (le_of_eq ?_)
  simp only [accessTerm, List.countP_append, List.countP_cons, List.countP_nil]
  ring

/-- The write term of a head product of a routed port is a term of the write member. -/
theorem writeTerm_mem (f : Fin descriptor.flavours) (π : Fin descriptor.ports)
    (term : Fin (descriptor.headTerms π)) (routed : descriptor.routes f π) :
    scopes.writeTerm π term ∈ scopes.writeTerms :=
  List.mem_flatMap.2 ⟨f, List.mem_finRange f, List.mem_flatMap.2 ⟨π, List.mem_finRange π, by
    rw [ite_eq_left routed]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨term, List.mem_finRange term,
      List.mem_replicate.2 ⟨by omega, rfl⟩⟩)⟩⟩

/-- The residual term of a routed port is a term of the write member. -/
theorem residualTerm_mem (f : Fin descriptor.flavours) (π : Fin descriptor.ports)
    (routed : descriptor.routes f π) :
    [ColumnScope.call, .record descriptor.laneBits, .record descriptor.laneBits] ∈
      scopes.writeTerms :=
  List.mem_flatMap.2 ⟨f, List.mem_finRange f, List.mem_flatMap.2 ⟨π, List.mem_finRange π, by
    rw [ite_eq_left routed]
    exact List.mem_append_right _ (List.mem_singleton_self _)⟩⟩

/-- The two cycle prefixes of a write term, $\Phi_{r_5} + \mu\,\Phi_{r_4}$, share their scopes. -/
theorem degreeOf_writeCycles_le (data : O.Data) (slice : descriptor.Draws)
    (round : Fin (descriptor.laneBits + descriptor.recordBits)) :
    (aeval (Sum.elim (descriptor.gridColumnOf data) X) (descriptor.cyclePrefix .value +
        if descriptor.protects then C (slice descriptor.muIndex) * descriptor.cyclePrefix .read
        else 0)).degreeOf round ≤
      (List.replicate descriptor.cycleChunks ColumnScope.call).countP
        (fun scope => scope.uses descriptor.laneBits round) := by
  rw [map_add]
  refine degreeOf_add_le_of ?_ ?_
  · simp only [PortedDescriptor.cyclePrefix, map_prod, read_subst, PortedDescriptor.gridColumnOf]
    exact descriptor.degreeOf_cycle_le data .value round
  · split_ifs
    · simp only [map_mul, aeval_C_formula, PortedDescriptor.cyclePrefix, map_prod, read_subst,
        PortedDescriptor.gridColumnOf]
      exact (degreeOf_mul_le_of (degreeOf_C _ round).le
        (descriptor.degreeOf_cycle_le data .read round)).trans (by simp)
    · simp

/-- **The write summand fits the scoped write degrees.** -/
theorem degreeOf_write_le (slice : descriptor.Draws) (data : O.Data)
    (round : Fin (descriptor.laneBits + descriptor.recordBits)) :
    (formulaPolynomial (descriptor.gridColumnOf data)
      (descriptor.writeFormula slice)).degreeOf round ≤ scopes.writeDegrees round := by
  unfold formulaPolynomial PortedDescriptor.writeFormula
  rw [map_sum]
  refine degreeOf_sum_le_of fun f _ => ?_
  rw [map_sum]
  refine degreeOf_sum_le_of fun π _ => ?_
  by_cases routed : descriptor.routes f π
  swap
  · rw [ite_eq_right routed, map_zero, degreeOf_zero]
    exact Nat.zero_le _
  rw [ite_eq_left routed, map_mul, map_mul, map_mul, PortedDescriptor.headSum, map_sum, Finset.mul_sum]
  refine degreeOf_sum_le_of fun term _ =>
    le_trans ?_ (countP_le_scopedDegree (scopes.writeTerm_mem f π term routed))
  simp only [map_prod, read_subst, PortedDescriptor.gridColumnOf]
  refine (degreeOf_mul_le_of (degreeOf_mul_le_of (degreeOf_mul_le_of
    (degreeOf_recordTable_le (descriptor.selector data f) round)
    (degreeOf_gridColumn_le_record _ round))
    (degreeOf_writeCycles_le (descriptor := descriptor) data slice round))
    (scopes.degreeOf_headProduct_le data π term round)).trans (le_of_eq ?_)
  simp only [writeTerm, List.countP_append, List.countP_cons, List.countP_nil]
  ring

/-- **The residual summand fits the scoped write degrees**: Rust charges its term to the write
member. -/
theorem degreeOf_incrementSummand_le (statement : S) (data : O.Data)
    (round : Fin (descriptor.laneBits + descriptor.recordBits)) :
    (descriptor.incrementSummand statement data).degreeOf round ≤ scopes.writeDegrees round := by
  unfold PortedDescriptor.incrementSummand
  refine degreeOf_sum_le_of fun f _ => degreeOf_sum_le_of fun π _ => ?_
  unfold PortedDescriptor.incrementTerm
  split_ifs with routed
  · refine le_trans ?_ (countP_le_scopedDegree (scopes.residualTerm_mem f π routed))
    refine (degreeOf_mul_le_of (degreeOf_mul_le_of
      (degreeOf_recordTable_le (descriptor.selector data f) round)
      (degreeOf_gridColumn_le_record _ round))
      (degreeOf_gridColumn_le_record _ round)).trans (le_of_eq ?_)
    simp only [List.countP_cons, List.countP_nil]
    ring
  · simp

end PortedScopes

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- The term of a carry product of a used port is a term of the bounds member. -/
theorem boundsTerm_mem (f : Fin descriptor.flavours) (π : Fin descriptor.ports)
    (product : Fin (descriptor.boundProducts f π)) (used : 0 < descriptor.words f π) :
    [ColumnScope.call, .call] ++ List.replicate (descriptor.boundFactors f π product) .call ∈
      descriptor.boundsTerms :=
  List.mem_flatMap.2 ⟨f, List.mem_finRange f, List.mem_flatMap.2 ⟨π, List.mem_finRange π, by
    rw [ite_eq_left used]
    exact List.mem_map.2 ⟨product, List.mem_finRange product, rfl⟩⟩⟩

/-- **The bounds summand fits the scoped bounds degrees.** -/
theorem degreeOf_bounds_le (slice : descriptor.Draws) (data : O.Data)
    (round : Fin descriptor.recordBits) :
    (formulaPolynomial (descriptor.recordColumnOf slice data)
      (descriptor.boundsFormula slice)).degreeOf round ≤ descriptor.scopedBoundsDegrees round := by
  unfold formulaPolynomial boundsFormula
  rw [map_sum]
  refine degreeOf_sum_le_of fun f _ => ?_
  rw [map_sum]
  refine degreeOf_sum_le_of fun π _ => ?_
  by_cases used : 0 < descriptor.words f π
  swap
  · rw [ite_eq_right used, map_zero, degreeOf_zero]
    exact Nat.zero_le _
  rw [ite_eq_left used, map_sum]
  refine degreeOf_sum_le_of fun product _ =>
    le_trans ?_ (countP_le_scopedDegree (descriptor.boundsTerm_mem f π product used))
  simp only [map_mul, map_prod, aeval_C_formula, recordEqualityFactor, public_subst, read_subst,
    recordColumnOf]
  refine (degreeOf_mul_le_of (degreeOf_mul_le_of (degreeOf_mul_le_of (degreeOf_C _ round).le
    (degreeOf_equality_le _ round)) (degreeOf_recordColumn_le _ round))
    (degreeOf_prod_le_of fun _ => degreeOf_recordColumn_le _ round)).trans ?_
  simp [List.countP_replicate, ColumnScope.call]
  omega

/-- The terms of port `π` are terms of the one-hot member. -/
theorem oneHotTerms_mem (π : Fin descriptor.ports) {term : List ColumnScope}
    (mem : term ∈ ((List.finRange (descriptor.baseChunks π)).filter
        (descriptor.baseMirrored π)).map (fun _ => [ColumnScope.call, .call, .call]) ++
      [[.call]] ++
      if descriptor.basePadded π then
        [.call, .call] :: List.replicate (descriptor.paddingFlavours π).card [.call, .call, .call]
      else []) :
    term ∈ descriptor.oneHotTerms :=
  List.mem_flatMap.2 ⟨π, List.mem_finRange π, mem⟩

/-- A one-hot term of `k` call-scoped factors bounds the degree from below by `k`. -/
theorem le_scopedOneHotDegrees (round : Fin descriptor.recordBits) (k : ℕ)
    (mem : List.replicate k ColumnScope.call ∈ descriptor.oneHotTerms) :
    k ≤ descriptor.scopedOneHotDegrees round := by
  have := countP_le_scopedDegree (slots := 0) (round := (round : ℕ)) mem
  simp [List.countP_replicate, ColumnScope.call] at this
  exact this

/-- **The one-hot summand fits the scoped one-hot degrees.** -/
theorem degreeOf_oneHot_le (statement : S) (slice : descriptor.Draws) (data : O.Data)
    (round : Fin descriptor.recordBits) :
    (formulaPolynomial (descriptor.recordColumnOf slice data)
      (descriptor.oneHotFormula statement slice)).degreeOf round ≤
      descriptor.scopedOneHotDegrees round := by
  unfold formulaPolynomial oneHotFormula
  rw [map_sum]
  refine degreeOf_sum_le_of fun π _ => ?_
  have one := descriptor.le_scopedOneHotDegrees round 1 (descriptor.oneHotTerms_mem π
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
  simp only [map_mul, map_add, map_sum, aeval_C_formula, recordEqualityFactor, public_subst,
    read_subst, recordColumnOf]
  refine (degreeOf_mul_le_of (degreeOf_equality_le _ round)
    (k := descriptor.scopedOneHotDegrees round - 1) ?_).trans (by omega)
  refine degreeOf_add_le_of (degreeOf_add_le_of ?_ ?_) ?_
  · refine degreeOf_sum_le_of fun u _ => ?_
    by_cases hm : descriptor.baseMirrored π u
    · have three := descriptor.le_scopedOneHotDegrees round 3 (descriptor.oneHotTerms_mem π
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨u, List.mem_filter.2 ⟨List.mem_finRange u, hm⟩, rfl⟩))))
      exact (degreeOf_mul_le_of (degreeOf_mul_le_of (degreeOf_C _ round).le
        (degreeOf_recordColumn_le _ round)) (degreeOf_recordColumn_le _ round)).trans (by omega)
    · simp [mirrorWeight, hm]
  · rw [degreeOf_C]
    exact Nat.zero_le _
  · split_ifs with hp
    · have two := descriptor.le_scopedOneHotDegrees round 2 (descriptor.oneHotTerms_mem π
        (List.mem_append_right _ (by rw [ite_eq_left hp]; simp)))
      simp only [map_add, map_sum, map_mul, read_subst, recordColumnOf]
      refine degreeOf_add_le_of ((degreeOf_recordColumn_le _ round).trans (by omega))
        (degreeOf_sum_le_of fun g hg => ?_)
      have three := descriptor.le_scopedOneHotDegrees round 3 (descriptor.oneHotTerms_mem π
        (List.mem_append_right _ (by
          rw [ite_eq_left hp]
          exact List.mem_cons_of_mem _
            (List.mem_replicate.2 ⟨(Finset.card_pos.2 ⟨g, hg⟩).ne', rfl⟩))))
      exact (degreeOf_mul_le_of (degreeOf_recordColumn_le _ round)
        (degreeOf_recordColumn_le _ round)).trans (by omega)
    · simp

end PortedDescriptor

end BinaryJoltQed.Piop.Reduce.Ports.Ported
