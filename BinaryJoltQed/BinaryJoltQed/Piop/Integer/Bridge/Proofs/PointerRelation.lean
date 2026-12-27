import BinaryJoltQed.Piop.Integer.Bridge.Defs.PointerRelation
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Cube
import BinaryJoltQed.Piop.Integer.Bridge.Statements
import ArkLib.Data.MvPolynomial.Interpolation

/-!
# The affine pointer certificate characterizes one-hot pointers

Interpolation separates the certificate into one test per digit. A direct read is the digit's
local multilinear extension. A reflected read is the same extension at the flipped point. The
padding read counts the nonzero values of each digit. These facts hold for any pointer layout
and any live prefix, so the M table and each Xbigint class share them.

## Main results

* `PointerLayout.digitProduct_eq_indicator`: the direct digit product extends the indicator.
* `PointerLayout.residualAt_degree_le`, `residualAt_linear`: the residual's degree and its
  linearity in the draws.
* `PointerLayout.certified_iff_oneHot`: the identities at every point characterize one-hot
  digits with zero padding.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge.PointerLayout

open Interactive Verifier.Transcript MvPolynomial OneHotMirror

variable {O : OracleBundle} {logT logRecords : ℕ} (c : PointerLayout O logT logRecords)
  (live : ℕ) (data : O.Data) (r : Fin (2 ^ logRecords))
  (p : Fin logT → F128) (m : Fin c.mirrorCount → F128)

/-- Restore the omitted value zero in a weighted digit sum. -/
private lemma restore_zero {n : ℕ} (hn : 0 < n) (w : ℕ → F128) (a : Fin (n - 1) → F128) :
    w 0 + (∑ i, (w (i.val+1) + w 0) * a i) =
    ∑ j : Fin n, w j.val * (if j.val = 0 then 1 + ∑ i, a i
      else ∑ i, if i.val+1 = j.val then a i else 0) := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero,
      ite_false, Nat.add_right_cancel_iff, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [add_mul, mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_assoc, add_comm (∑ i, w (i.val + 1) * a i)]
    rfl

variable {c} in
/-- The field table of a digit, including the affine zero entry. -/
private def entries (d : Fin c.digitCount) (j : Fin (2 ^ c.width d)) :=
  c.entryAt data r d j.val

/-- Each affine read is a linear combination of the restored digit tables. -/
private lemma read_eq (k : Fin c.readCount) :
    c.readTable data p m k r = ∑ d, ∑ j : Fin (2 ^ c.width d),
      c.valueWeight p m k d j.val * entries data r d j := by
  rw [PointerLayout.readTable, PointerLayout.readConstant,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ =>
    restore_zero (Nat.two_pow_pos _) (c.valueWeight p m k d) (c.stored data r d)

/-- The direct reads and reflected reads occupy disjoint consecutive ranges. -/
private lemma direct_ne (d : Fin c.digitCount) (j : Fin c.mirrored.length) :
    c.digit d ≠ c.reflected j := by
  intro he
  have h : d.val = c.digitCount + j.val := congrArg Fin.val he
  omega

/-- A direct read is the local multilinear extension, independently of the mirror draws. -/
private lemma direct (d : Fin c.digitCount) :
    c.readTable data p m (c.digit d) r = multilinearAt (c.chunkPoint p d) (entries data r d) := by
  have last : c.digit d ≠ Fin.last c.mirrorCount := Fin.castSucc_ne_last _
  rw [read_eq, Fintype.sum_eq_single d]
  · simp [PointerLayout.valueWeight, last, multilinearAt]
  · intro e he
    have hne : c.digit d ≠ c.digit e := fun h => he (Fin.ext (congrArg (@Fin.val c.readCount) h.symm))
    simp [PointerLayout.valueWeight, last, hne, direct_ne]

variable {c} in
/-- Flattening the chunks gives the cycle coordinates, low digit first. -/
private def coordinates :
    (Σ d, Fin (c.width d)) ≃ Fin logT :=
  finSigmaFinEquiv.trans (finCongr c.covers)

variable {c} in
/-- A digit starts at the sum of the earlier widths. -/
private lemma start_eq (d : Fin c.digitCount) :
    c.start d = ∑ j : Fin d.val, c.width (Fin.castLE d.isLt.le j) := by
  symm
  refine Finset.sum_bij (fun j _ => Fin.castLE d.isLt.le j)
    (fun j _ => Finset.mem_Iio.mpr j.isLt)
    (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val c.digitCount) h)) ?_ (fun _ _ => rfl)
  exact fun i hi => ⟨⟨i, show i < d from Finset.mem_Iio.mp hi⟩, Finset.mem_univ _, rfl⟩

variable {c} in
/-- Embedding a chunk at its starting offset always yields an in-range coordinate. -/
private lemma coordinate_val (d : Fin c.digitCount) (j : Fin (c.width d)) :
    (coordinates (c := c) ⟨d,j⟩).val = c.start d + j.val := by
  simp [coordinates, finSigmaFinEquiv_apply, start_eq]

/-- The chunk projection is the restriction to the corresponding coordinates. -/
private lemma chunk_eq (d : Fin c.digitCount) (j : Fin (c.width d)) :
    c.chunkPoint p d j = p (coordinates (c := c) ⟨d,j⟩) := by
  have h := (coordinates (c := c) ⟨d,j⟩).isLt
  rw [coordinate_val] at h
  rw [PointerLayout.chunkPoint, Records.subPoint, dite_eq_left h]
  exact congrArg p (Fin.ext (coordinate_val _ _).symm)

/-- **The mixed-radix bijection** between digit values and cycles, low digit first. -/
def cycleEquiv :
    (∀ d, Fin (2 ^ c.width d)) ≃ Fin (2 ^ logT) :=
  finPiFinEquiv.trans (finCongr (by rw [Finset.prod_pow_eq_pow_sum, c.covers]))

variable {c} in
/-- **Decoding a cycle** by the bijection extracts the bits at the digit's offset. -/
theorem cycle_digit (t : Fin (2 ^ logT)) (d : Fin c.digitCount) :
    ((c.cycleEquiv).symm t d).val = t.val / 2 ^ c.start d % 2 ^ c.width d := by
  rw [start_eq, ← Finset.prod_pow_eq_pow_sum]
  rfl

/-- **The direct digit product is the extension of the pointer indicator**, for every record and
cycle point. The digits partition the cycle coordinates, so this holds before one-hotness.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:194` (`AuxRead::evaluate`) -/
theorem digitProduct_eq_indicator :
    c.digitProduct data p r = multilinearAt p (c.indicator data r) := by
  simp only [PointerLayout.digitProduct, direct, multilinearAt]
  rw [Fintype.prod_sum, ← (cycleEquiv c).symm.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  have chunk := cycle_digit (c := c) t
  rw [Finset.prod_mul_distrib]
  unfold PointerLayout.indicator
  simp only [← chunk]
  refine congrArg₂ (· * ·) ?_ rfl
  unfold cubeWeight
  rw [← (coordinates (c := c)).prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun d _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [chunk, coordinate_val, chunk_eq, Nat.testBit_mod_two_pow, decide_eq_true j.isLt,
    Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm j.val]

/-- Flipping the low bits of a vertex is equivalent to flipping its evaluation point. -/
private lemma complement_weight {n : ℕ} (q : Fin n → F128) (j : Fin (2 ^ n)) :
    cubeWeight q (2 ^ n - 1 - j.val) = cubeWeight (fun k => 1 + q k) j := by
  let x := BitVec.ofFin j
  have hx : x.toNat = j.val := rfl
  refine Finset.prod_congr rfl fun k _ => ?_
  have bit : (2 ^ n - 1 - j.val).testBit k.val = !j.val.testBit k.val := by
    rw [← hx, ← BitVec.toNat_not, BitVec.testBit_toNat, BitVec.getLsbD_not, BitVec.testBit_toNat]
    simp [k.isLt]
  rw [bit]
  cases j.val.testBit k.val <;> simp [CharTwo.sub_eq_add, CharTwo.add_cancel_left]

/-- The reflected read evaluates the same table at the flipped point. -/
private lemma reflected_read (j : Fin c.mirrored.length) :
    let d := c.mirrored.get j
    c.readTable data p m (c.reflected j) r =
      multilinearAt (fun k => 1 + c.chunkPoint p d k) (entries data r d) := by
  have last : c.reflected j ≠ Fin.last c.mirrorCount := Fin.castSucc_ne_last _
  have inj : Function.Injective c.reflected := by
    intro a b h
    have he : c.digitCount + a.val = c.digitCount + b.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel he)
  have val (d : Fin c.digitCount) (x : ℕ) :
      c.valueWeight p m (c.reflected j) d x =
      if c.mirrored.get j = d then cubeWeight (c.chunkPoint p d) (2 ^ c.width d - 1 - x)
      else 0 := by
    rw [PointerLayout.valueWeight, ite_eq_right last, ite_eq_right (direct_ne c d j).symm,
      Fintype.sum_eq_single j]
    · simp
    · intro k hk
      simp [inj.eq_iff, Ne.symm hk]
  rw [read_eq, Fintype.sum_eq_single (c.mirrored.get j)]
  · simp only [val, ite_true, complement_weight, multilinearAt]
  · intro d hd
    simp only [val, ite_eq_right (Ne.symm hd), zero_mul, Finset.sum_const_zero]

variable {c} in
/-- The padding read counts all entries except zero. -/
private def mass (d : Fin c.digitCount) :=
  ∑ j : Fin (2 ^ c.width d), if j.val = 0 then 0 else entries data r d j

variable {c} in
/-- A mirror test is the residual of one restored digit, in its own variables. -/
private def test (d : Fin c.digitCount) :=
  mirrorResidual (entries data r d ∘ finFunctionFinEquiv)

/-- Evaluate the mirror polynomial using the two certificate reads. -/
private lemma mirror_eval (j : Fin c.mirrored.length) :
    let d := c.mirrored.get j
    Protocol.mirrorTarget (c.chunkPoint p d) +
      c.readTable data p m (c.digit d) r * c.readTable data p m (c.reflected j) r =
    eval (c.chunkPoint p d) (test data r d) := by
  dsimp only
  rw [direct, reflected_read, Protocol.mirrorTarget_eq_eval_target, test, mirrorResidual,
    ← tableExtension_eq_MLE, map_sub, map_mul, eval_tableExtension, CharTwo.sub_eq_add, add_comm]
  have he {n : ℕ} (q : Fin n → F128) (f : MvPolynomial (Fin n) F128) :
      eval q (OneHotMirror.flip f) = eval (fun k => 1 + q k) f := by
    unfold OneHotMirror.flip
    rw [aeval_eq_bind₁]
    refine (eval₂Hom_bind₁ (RingHom.id F128) q _ f).trans ?_
    change eval (fun k => eval q (1 + X k)) f = _
    simp
  rw [he, eval_tableExtension]

/-- The sampled equation separates padding and reflected-digit tests. -/
private lemma residual_eq :
    c.residualAt live data p m r =
      (1 + (if r.val < live then 1 else 0)) *
        (∑ d, c.coefficient m d true * mass data r d) +
      ∑ j : Fin c.mirrored.length, c.coefficient m (c.mirrored.get j) false *
        eval (c.chunkPoint p (c.mirrored.get j)) (test data r (c.mirrored.get j)) := by
  have pad : c.readTable data p m (Fin.last c.mirrorCount) r =
      ∑ d, c.coefficient m d true * mass data r d := by
    rw [read_eq]
    simp only [PointerLayout.valueWeight, ite_true, mass, Finset.mul_sum,
      ite_mul, zero_mul, mul_ite, mul_zero]
  simp only [PointerLayout.residualAt, PointerLayout.residual, map_add, map_mul, map_sum,
    map_one, eval_X, eval_C, Option.elim, pad, mirror_eval]

/-- An injective renaming preserves the uniform individual degree bound. -/
private lemma rename_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (g : MvPolynomial α F128)
    (h : ∀ i, g.degreeOf i ≤ 2) (j : β) : (rename f g).degreeOf j ≤ 2 := by
  by_cases hj : (rename f g).degreeOf j = 0
  · simp [hj]
  obtain ⟨i, _, rfl⟩ := mem_vars_rename f g (mem_vars_iff_degreeOf_ne_zero.mpr hj)
  rw [degreeOf_rename_of_injective hf]
  exact h i

/-- Each mirror uses distinct cycle variables, and the padding term is constant. -/
private lemma residual_polynomial :
    ∃ g : MvPolynomial (Fin logT) F128, (∀ i, g.degreeOf i ≤ 2) ∧
      ∀ q, eval q g = c.residualAt live data q m r := by
  let embed := fun (d : Fin c.digitCount) (k : Fin (c.width d)) =>
    coordinates (c := c) ⟨d,k⟩
  refine ⟨C ((1 + (if r.val < live then 1 else 0)) *
      (∑ d, c.coefficient m d true * mass data r d)) +
      ∑ j : Fin c.mirrored.length, C (c.coefficient m (c.mirrored.get j) false) *
        rename (embed (c.mirrored.get j)) (test data r (c.mirrored.get j)), ?_, ?_⟩
  · intro i
    refine (degreeOf_add_le _ _ _).trans (max_le (by rw [degreeOf_C]; exact Nat.zero_le _) ?_)
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ =>
      (degreeOf_C_mul_le _ _ _).trans (rename_bound ?_ _ (degreeOf_mirrorResidual_le _) i))
    intro a b h
    exact eq_of_heq (Sigma.mk.inj ((coordinates (c := c)).injective h)).2
  · intro q
    simp only [residual_eq, map_add, eval_C, map_sum, map_mul, eval_rename]
    simp_rw [show ∀ d, q ∘ embed d = c.chunkPoint q d from
      fun d => funext fun k => (chunk_eq c q d k).symm]

/-- The list of mirrored digits contains each wide digit once. -/
private lemma nodup : c.mirrored.Nodup :=
  (List.nodup_finRange _).filter _

/-- Wide digits are exactly the entries of the mirror list. -/
private lemma wide (d : Fin c.digitCount) :
    d ∈ c.mirrored ↔ c.width d ≠ 1 := by
  simp [PointerLayout.mirrored]

/-- The first draw for a digit follows one draw per earlier digit and one per earlier mirror. -/
private def base (d : Fin c.digitCount) :=
  d.val + (c.mirrored.filter fun e => e < d).length

/-- The draw position, with padding after the mirror for each wide digit. -/
private def pos (d : Fin c.digitCount) (pad : Bool) :=
  base c d + if pad && c.width d != 1 then 1 else 0

/-- Count earlier mirrors by a set to compare consecutive draw positions. -/
private lemma earlier (d : Fin c.digitCount) :
    (c.mirrored.filter fun e => e < d).length =
      (c.mirrored.toFinset.filter fun e => e < d).card := by
  rw [← List.toFinset_card_of_nodup ((nodup c).filter _)]
  congr 1
  ext
  simp

/-- The extra slot of a wide digit still lies before every later digit. -/
private lemma pos_lt {d e : Fin c.digitCount} (h : d < e) (a b : Bool) :
    pos c d a < pos c e b := by
  have sub : (c.mirrored.toFinset.filter fun i => i < d) ⊆
      (c.mirrored.toFinset.filter fun i => i < e) := by
    intro i hi
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm, hi.trans h⟩
  have le := Finset.card_le_card sub
  simp only [pos, base, earlier, Bool.and_eq_true, bne_iff_ne]
  split_ifs with ha
  all_goals try omega
  ·
    have strict := Finset.card_lt_card (Finset.ssubset_iff_of_subset sub |>.mpr (by
      exact ⟨d, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((wide c d).mpr ha.2), h⟩, by simp⟩))
    omega

/-- Every coefficient has an index in the shared draw. -/
private lemma pos_bound (d : Fin c.digitCount) (a : Bool) : pos c d a < c.mirrorCount := by
  have sub := Finset.filter_subset (fun i => i < d) c.mirrored.toFinset
  have le := Finset.card_le_card sub
  have len := List.toFinset_card_of_nodup (nodup c)
  simp only [pos, base, earlier, Bool.and_eq_true, bne_iff_ne, PointerLayout.mirrorCount]
  split_ifs with ha
  · have strict := Finset.card_lt_card (Finset.ssubset_iff_of_subset sub |>.mpr (by
      exact ⟨d, List.mem_toFinset.mpr ((wide c d).mpr ha.2), by simp⟩))
    omega
  · omega

/-- Index the mirror and padding draws together without a sentinel for narrow digits. -/
private def draw (k : Fin c.digitCount ⊕ Fin c.mirrored.length) : Fin c.mirrorCount :=
  k.elim (fun d => ⟨pos c d true, pos_bound c d true⟩)
    (fun j => ⟨pos c (c.mirrored.get j) false, pos_bound c _ false⟩)

/-- No two padding or mirror checks share a coefficient. -/
private lemma draw_inj : Function.Injective (draw c) := by
  have same {d e : Fin c.digitCount} {a b : Bool} (he : pos c d a = pos c e b) : d = e := by
    rcases lt_trichotomy d e with h|h|h
    · exact False.elim ((pos_lt c h a b).ne he)
    · exact h
    · exact False.elim ((pos_lt c h b a).ne he.symm)
  have disjoint (d : Fin c.digitCount) (j : Fin c.mirrored.length) :
      draw c (.inl d) ≠ draw c (.inr j) := by
    intro h
    have he : pos c d true = pos c (c.mirrored.get j) false := congrArg Fin.val h
    rw [same he] at he
    have hw : c.width (c.mirrored.get j) ≠ 1 := (wide c _).mp (c.mirrored.get_mem j)
    simp [pos] at he
    exact hw he
  rintro (d|j) (e|k) h
  · exact congrArg Sum.inl (same (d := d) (e := e) (a := true) (b := true) (congrArg Fin.val h))
  · exact False.elim (disjoint d k h)
  · exact False.elim (disjoint e j h.symm)
  · exact congrArg Sum.inr ((nodup c).get_inj_iff.mp (same (d := c.mirrored.get j)
      (e := c.mirrored.get k) (a := false) (b := false) (congrArg Fin.val h)))

/-- Each coefficient selects exactly the draw at its calculated position. -/
private lemma coeff (d : Fin c.digitCount) (a : Bool) :
    c.coefficient m d a = m ⟨pos c d a, pos_bound c d a⟩ := by
  rw [PointerLayout.coefficient, Fintype.sum_eq_single ⟨pos c d a, pos_bound c d a⟩]
  · exact ite_eq_left rfl
  · exact fun j hj => ite_eq_right (fun he => hj (Fin.ext he))

/-- The individual tests before multiplying by the random coefficients. -/
private def checks : Fin c.digitCount ⊕ Fin c.mirrored.length → F128 :=
  Sum.elim (fun d => (1 + (if r.val < live then 1 else 0)) * mass data r d)
    (fun j => eval (c.chunkPoint p (c.mirrored.get j)) (test data r (c.mirrored.get j)))

/-- The full residual is a dot product with the draws in wire order. -/
private lemma dot :
    c.residualAt live data p m r = ∑ k, checks c live data r p k * m (draw c k) := by
  rw [residual_eq, Fintype.sum_sum_type, Finset.mul_sum]
  simp only [coeff, checks, draw, Sum.elim_inl, Sum.elim_inr]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm, mul_comm]
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The residual of a record has individual degree at most two** in the cycle coordinates.
Each mirror test reads its own digit's coordinates, and the padding term is constant. -/
theorem residualAt_degree_le :
    ∃ polynomial : MvPolynomial (Fin logT) F128,
      (∀ coordinate, polynomial.degreeOf coordinate ≤ 2) ∧
      ∀ point, MvPolynomial.eval point polynomial = c.residualAt live data point m r :=
  residual_polynomial c live data r m

/-- **The residual of a record is linear in the draws**: a dot product of the draws with the
individual mirror and padding tests, in wire order. -/
theorem residualAt_linear :
    ∃ coefficients : Fin c.mirrorCount → F128,
      ∀ draws, c.residualAt live data p draws r = ∑ draw, coefficients draw * draws draw := by
  refine ⟨fun i => ∑ k, if draw c k = i then checks c live data r p k else 0, fun m => ?_⟩
  rw [dot]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The single stored Boolean and its complement already select one value. -/
private lemma narrow {n : ℕ} (hn : n = 1) (a : Fin (2 ^ n - 1) → F128)
    (ha : ∀ i, a i = 0 ∨ a i = 1) :
    ∃ u : Fin (2 ^ n), ∀ j : Fin (2 ^ n),
      (if j.val = 0 then 1 + ∑ i, a i else ∑ i, if i.val+1 = j.val then a i else 0) =
      if j = u then 1 else 0 := by
  subst n
  change ∃ u : Fin 2, ∀ j : Fin 2, _
  change Fin 1 → F128 at a
  rcases ha (0 : Fin 1) with h|h
  · refine ⟨0, fun j => ?_⟩
    fin_cases j <;> simp [h]
  · refine ⟨1, fun j => ?_⟩
    fin_cases j <;> simp [h, CharTwo.add_self_eq_zero]

/-- Translate the mirror criterion between bit vectors and numeric indices. -/
private lemma test_zero (d : Fin c.digitCount) :
    test data r d = 0 ↔ ∃ u, ∀ j, entries data r d j = if j = u then 1 else 0 := by
  rw [test, mirrorResidual, sub_eq_zero, mirror_iff]
  constructor
  · rintro ⟨u, h⟩
    refine ⟨finFunctionFinEquiv u, fun j => ?_⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, OneHotMirror.indicator,
      Equiv.symm_apply_eq]
      using congrFun h (finFunctionFinEquiv.symm j)
  · rintro ⟨u, h⟩
    exact ⟨finFunctionFinEquiv.symm u, funext fun j => by
      simp only [Function.comp_apply, h, OneHotMirror.indicator, Equiv.eq_symm_apply]⟩

/-- On a one-hot digit the padding read detects precisely a nonzero selection. -/
private lemma mass_eq (d : Fin c.digitCount) {u : Fin (2 ^ c.width d)}
    (h : ∀ j, entries data r d j = if j = u then 1 else 0) :
    mass data r d = if u.val = 0 then 0 else 1 := by
  rw [mass, Fintype.sum_eq_single u]
  · simp [h]
  · intro j hj
    simp [h, hj]

/-- A basis draw isolates a single test. Varying the cycle point covers every local grid. -/
private lemma selected (h : ∀ p, c.Certified live data p) (d : Fin c.digitCount) :
    ∃ u : Fin (2 ^ c.width d), (live ≤ r.val → u.val = 0) ∧
      ∀ j, entries data r d j = if j = u then 1 else 0 := by
  have zero (p : Fin logT → F128) (k) : checks c live data r p k = 0 := by
    simpa only [dot, mul_ite, mul_one, mul_zero, (draw_inj c).eq_iff,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
      h p (fun i => if i = draw c k then 1 else 0) r
  have hot : ∃ u, ∀ j, entries data r d j = if j = u then 1 else 0 := by
    by_cases hw : c.width d = 1
    · apply narrow hw (c.stored data r d)
      intro i
      unfold PointerLayout.stored
      split <;> (try split_ifs) <;> simp
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((wide c d).mpr hw)
    subst d
    apply (test_zero c data r _).mp
    apply eq_zero_of_degreeOf_lt_card_of_eval_eq_zero_of_fin (fun _ => Finset.univ)
    · intro i
      refine (degreeOf_mirrorResidual_le _ i).trans_lt ?_
      rw [Finset.card_univ, show Fintype.card F128 = 2 ^ 128 from field_card_eq_two_pow_128]
      decide
    intro q _
    let f := fun (i : Fin (c.width (c.mirrored.get j))) =>
      coordinates (c := c) ⟨c.mirrored.get j, i⟩
    have hf : Function.Injective f := fun _ _ he =>
      eq_of_heq (Sigma.mk.inj ((coordinates (c := c)).injective he)).2
    have point : c.chunkPoint (Function.extend f q 0) (c.mirrored.get j) = q :=
      funext fun i => (chunk_eq c _ _ i).trans (hf.extend_apply q 0 i)
    have he := zero (Function.extend f q 0) (.inr j)
    simp only [checks, Sum.elim_inr, point] at he
    exact he
  obtain ⟨u, hu⟩ := hot
  refine ⟨u, fun hl => ?_, hu⟩
  by_contra hn
  have he := zero 0 (.inl d)
  simp [checks, not_lt.mpr hl, mass_eq c data r d hu, hn] at he
/-- **The certificate identities at every cycle point hold exactly when the pointer is
one-hot**, with value zero on every record past the live prefix.

How to read it: the left side quantifies over all points and draws, as polynomial identities.
A single evaluation at the verifier's point would not suffice. The soundness error of that
step is the Schwartz–Zippel bound on the batched residual.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs:37` (`PointerRelation::new`) -/
theorem certified_iff_oneHot :
    (∀ point, c.Certified live data point) ↔ c.OneHot live data := by
  refine ⟨fun h r => selected c live data r h, ?_⟩
  intro h p m r
  rw [dot]
  refine Finset.sum_eq_zero fun k _ => ?_
  suffices checks c live data r p k = 0 by rw [this, zero_mul]
  cases k with
  | inl d =>
    obtain ⟨u, hp, hu⟩ := h r d
    by_cases hl : r.val < live
    · simp [checks, hl, CharTwo.add_self_eq_zero]
    · simp [checks, mass_eq c data r d hu, hp (le_of_not_gt hl)]
  | inr j =>
    obtain ⟨u, _, hu⟩ := h r (c.mirrored.get j)
    simp only [checks, Sum.elim_inr, map_zero, (test_zero c data r _).mpr ⟨u, hu⟩]

/-- At a certified point every individual test vanishes: a unit draw isolates each one. -/
private lemma checks_zero (h : c.Certified live data p)
    (k : Fin c.digitCount ⊕ Fin c.mirrored.length) : checks c live data r p k = 0 := by
  simpa only [dot, mul_ite, mul_one, mul_zero, (draw_inj c).eq_iff,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
    h (fun i => if i = draw c k then 1 else 0) r

/-- A narrow digit is always one-hot. A wide digit is one-hot when its mirror test vanishes. -/
private lemma hot_of_test (d : Fin c.digitCount) (htest : c.width d ≠ 1 → test data r d = 0) :
    ∃ u, ∀ j, entries data r d j = if j = u then 1 else 0 := by
  by_cases hw : c.width d = 1
  · apply narrow hw (c.stored data r d)
    intro i
    unfold PointerLayout.stored
    split <;> (try split_ifs) <;> simp
  · exact (test_zero c data r d).mp (htest hw)

/-- **A pointer that is not one-hot gives one nonzero residual in the cycle point.** It has
degree at most two in each coordinate and vanishes wherever the certificate holds.

How to read it: the polynomial depends only on the committed data, not on the cycle point. It
is the mirror test of one wide digit that is not one-hot. If every digit is one-hot, some dead
record selects a nonzero value. Its padding test is then one at every point, so no point passes
the certificate, and the polynomial is one.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618` (`MirrorCertificate::residual`) -/
theorem exists_residual_of_not_oneHot (hNot : ¬ c.OneHot live data) :
    ∃ g : MvPolynomial (Fin logT) F128, (∀ i, g.degreeOf i ≤ 2) ∧ g ≠ 0 ∧
      ∀ point, c.Certified live data point → eval point g = 0 := by
  by_cases hBad : ∃ (r : Fin (2 ^ logRecords)) (j : Fin c.mirrored.length),
      test data r (c.mirrored.get j) ≠ 0
  · obtain ⟨r, j, hj⟩ := hBad
    let f := fun (i : Fin (c.width (c.mirrored.get j))) =>
      coordinates (c := c) ⟨c.mirrored.get j, i⟩
    have hf : Function.Injective f := fun _ _ he =>
      eq_of_heq (Sigma.mk.inj ((coordinates (c := c)).injective he)).2
    refine ⟨rename f (test data r (c.mirrored.get j)),
      fun i => rename_bound hf _ (degreeOf_mirrorResidual_le _) i,
      (map_ne_zero_iff _ (rename_injective _ hf)).mpr hj, fun point h => ?_⟩
    have he := checks_zero c live data r point h (.inr j)
    have hpoint : point ∘ f = c.chunkPoint point (c.mirrored.get j) :=
      funext fun i => (chunk_eq c point _ i).symm
    simp only [checks, Sum.elim_inr] at he
    rw [eval_rename, hpoint]
    exact he
  · refine ⟨1, fun i => by simp, one_ne_zero, fun point h => absurd ?_ hNot⟩
    intro r d
    obtain ⟨u, hu⟩ := hot_of_test c data r d fun hw => by
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((wide c d).mpr hw)
      subst d
      by_contra hne
      exact hBad ⟨r, j, hne⟩
    refine ⟨u, fun hl => ?_, hu⟩
    by_contra hn
    have he := checks_zero c live data r point h (.inl d)
    simp [checks, not_lt.mpr hl, mass_eq c data r d hu, hn] at he

end BinaryJoltQed.Piop.Integer.Bridge.PointerLayout
