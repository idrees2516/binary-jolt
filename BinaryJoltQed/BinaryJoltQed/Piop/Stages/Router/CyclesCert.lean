import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.Router.Cycles

/-!
# The certificate of `router.cycles`

Each member of `router.cycles` is the product of the multilinear extensions of its factor tables
on the `t` cycle variables (`routerSummand`), so its sum over the cube is the sum over the cycles
of the product of its factors, which is the fold claim, and its value at `r₃` is the product of
the factors read at `r₃`. The equality factor reads as `eq(r₁, r₃)`, each selector factor as the
sent value of the same name, and the source factor as the weighted sum of the sent words that the
verifier computes (`mleAt_sourceFactor`): a source table selects its word by the high bits of its
source index, and reading such a table at `x_src` weights each word by `eq` at those bits of `x`.
These facts are the member facts of the batch (`routerCyclesBatch_memberFacts`), from which the
generic certificate of a batch with a side family (`Batch.stageWithSide_cert`, with the mirror
side family `routerMirrorSide`) certifies the stage.

## Main statements

* `mleAt_atAddress`: a two-part table read at the address point and then at `r₃` is its
  two-part reading at both points.
* `mleAt_sourceFactor`: the source factor at `r₃` is the source that the verifier computes from
  the true openings.
* `routerCyclesBatch_memberFacts`: the member facts of the batch.
* `routerCyclesStage_cert`: the stage is certified, at the error `(5t + 1) / |F|`.

## References

* `crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::new`
  (lines 45-109): the word weights and the constant weights that the source reading produces.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open MvPolynomial (eval)
open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice eqAt)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Verifier.Stages.Router.Cycles (Values)
open scoped ENNReal

section Reading

variable {n : ℕ}

/-- **A two-part table read at the address point `u` and then at `r`** is its two-part reading
at `(u, r)`. -/
theorem mleAt_atAddress {w : ℕ} (T : Fin (2 ^ w) → Fin (2 ^ n) → F128) (u : Fin w → F128)
    (r : Fin n → F128) : mleAt r (fun j => mleAt u fun a => T a j) = twoPartValue u r T := by
  simp only [mleAt, twoPartValue, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The reading of `mleAt_atAddress` for a table on the 64 bits of a word. -/
theorem mleAt_atAddress_word (T : Fin 64 → Fin (2 ^ n) → F128) (u : Fin 6 → F128)
    (r : Fin n → F128) :
    mleAt r (fun j => mleAt u fun a : Fin 64 => T a j) = twoPartValue u r T := by
  simp only [mleAt, twoPartValue, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Reading

section Generic

variable {F : Type} [Field F] [CharP F 2] {n : ℕ}

omit [CharP F 2] in
/-- Reading at a point is additive in the table. -/
private theorem read_add (x : Fin n → F) (f g : Fin (2 ^ n) → F) :
    mleAt x (fun j => f j + g j) = mleAt x f + mleAt x g := by
  simp only [mleAt, mul_add, Finset.sum_add_distrib]

omit [CharP F 2] in
/-- Reading at a point commutes with a constant factor. -/
private theorem read_scale (x : Fin n → F) (c : F) (f : Fin (2 ^ n) → F) :
    mleAt x (fun j => c * f j) = c * mleAt x f := by
  simp only [mleAt, Finset.mul_sum, mul_left_comm c]

omit [CharP F 2] in
/-- An indicator on the cube reads as the weight `eq(x, k)` of its index. -/
private theorem mleAt_indicator (x : Fin n → F) (k : ℕ) (hk : k < 2 ^ n) :
    mleAt x (fun j => if j.val = k then 1 else 0) = eqAt x k := by
  have h (j : Fin (2 ^ n)) : j.val = k ↔ j = ⟨k, hk⟩ := by rw [Fin.ext_iff]
  simp [mleAt, eqAt, Nat.mod_eq_of_lt hk, h]

/-- **A word selected by the high bits of its index** reads as `eq(y, k)` times the word read
at the low part `x`. -/
private theorem mleAt_word (x : Fin 6 → F) (y : Fin n → F) (k : ℕ) (hk : k < 2 ^ n)
    (word : Fin 64 → F) :
    mleAt (Fin.append x y) (fun j =>
      (if (Tables.slice j 6 n).val = k then 1 else 0) * word (Tables.slice j 0 6)) =
      eqAt y k * mleAt x word := by
  let f := fun (a : Fin 64) (b : Fin (2 ^ n)) => (if b.val = k then 1 else 0) * word a
  change mleAt (Fin.append x y) (fun j => f (Tables.slice j 0 6) (Tables.slice j 6 n)) = _
  have hHigh (a : Fin 64) : mleAt y (f a) = eqAt y k * word a := by
    rw [← mleAt_indicator y k hk]
    simp only [f, mleAt, Finset.sum_mul, mul_assoc]
  exact (mleAt_append_slice x y f).trans (by
    simp_rw [hHigh]
    exact read_scale _ _ _)

/-- **A one-bit choice of two words** reads as `eq(y, 0)` times the first word plus `eq(y, 1)`
times the second, each read at `x`. -/
private theorem mleAt_pair (x : Fin 6 → F) (y : Fin 1 → F) (a b : Fin 64 → F) :
    mleAt (Fin.append x y) (fun j =>
      let u : F := Tables.ofBool ((Tables.slice j 6 1).val = 1)
      (1 + u) * a (Tables.slice j 0 6) + u * b (Tables.slice j 0 6)) =
      eqAt y 0 * mleAt x a + eqAt y 1 * mleAt x b := by
  rw [← mleAt_word x y 0 (by decide), ← mleAt_word x y 1 (by decide), ← read_add]
  apply congrArg (mleAt _)
  funext j
  generalize Tables.slice j 6 1 = digit
  fin_cases digit <;> simp [Tables.ofBool, CharTwo.add_self_eq_zero]

end Generic

section Source

variable {admitted : Admitted} (w : BitTable admitted) (x : Fin 17 → F128)
  (r : Fin admitted.logT → F128)

private theorem variant_source :
    mleAt r (sourceFactor w x .variant) = routerSource x (routerOpenings w x r) .variant := by
  have hSplit : slice x 0 10 = Fin.append (slice x 0 6) (slice x 6 4) := by
    funext i; fin_cases i <;> rfl
  have hPoint : sourcePoint x .variant = Fin.append (slice x 0 6) (slice x 6 4) := by
    rw [← hSplit]; funext i; fin_cases i <;> rfl
  have hWord (n : Fin 8) (j : Fin (2 ^ admitted.logT)) :=
    mleAt_word (slice x 0 6) (slice x 6 4) n.val (by omega) (fun a =>
      Tables.variantWord admitted.widths (fieldTable w) admitted.pub n a j)
  unfold sourceFactor atAddress
  rw [hPoint]
  simp only [Tables.LaneRouter.sourceBits, Tables.source]
  simp only [mleAt_add, mleAt_sum, hWord,
    mleAt_indicator (Fin.append (slice x 0 6) (slice x 6 4)) 768 (by decide), mleAt_const_mul,
    mleAt_const, mleAt_atAddress, mleAt_atAddress_word]
  rw [← hSplit, Fin.sum_univ_eight]
  unfold routerSource
  rw [Fin.sum_univ_eight]
  rfl

private theorem compare_source :
    mleAt r (sourceFactor w x .compare) = routerSource x (routerOpenings w x r) .compare := by
  have hPoint : sourcePoint x .compare = Fin.append (slice x 0 6) (slice x 12 2) := by
    funext i; fin_cases i <;> rfl
  have hWord (n : Fin 3) (j : Fin (2 ^ admitted.logT)) :=
    mleAt_word (slice x 0 6) (slice x 12 2) n.val (by omega) (fun a =>
      Tables.compareWord admitted.widths (fieldTable w) admitted.pub n a j)
  have hOne : mleAt (Fin.append (slice x 0 6) (slice x 12 2)) (fun s =>
      if (Tables.slice s 6 2).val = 3 ∧ (Tables.slice s 0 6).val = 0 then 1 else 0) =
      eqAt (slice x 0 6) 0 * eqAt (slice x 12 2) 3 := by
    rw [mul_comm, ← mleAt_indicator (slice x 0 6) 0 (by decide), ← mleAt_word _ _ 3 (by decide)]
    simp only [ite_mul, one_mul, zero_mul, ite_and]
  unfold sourceFactor atAddress
  rw [hPoint]
  simp only [Tables.LaneRouter.sourceBits, Tables.source]
  simp only [mleAt_add, mleAt_sum, hWord, hOne, mleAt_const_mul, mleAt_const,
    mleAt_atAddress_word]
  rw [Fin.sum_univ_three]
  rfl

private theorem memory_source :
    mleAt r (sourceFactor w x .memory) = routerSource x (routerOpenings w x r) .memory := by
  have hPoint : sourcePoint x .memory = Fin.append (slice x 0 6) (slice x 9 1) := by
    funext i; fin_cases i <;> rfl
  have hPair (j : Fin (2 ^ admitted.logT)) := mleAt_pair (slice x 0 6) (slice x 9 1)
    (fun a => Tables.ramRead admitted.widths (fieldTable w) admitted.pub a j)
    (fun a => Tables.rdPre admitted.widths (fieldTable w) admitted.pub a j)
  unfold sourceFactor atAddress
  rw [hPoint]
  simp only [Tables.LaneRouter.sourceBits, Tables.source, hPair, mleAt_add, mleAt_const_mul,
    mleAt_atAddress_word]
  rfl

private theorem branch_source :
    mleAt r (sourceFactor w x .branch) = routerSource x (routerOpenings w x r) .branch := by
  have hPoint : sourcePoint x .branch = Fin.append (slice x 0 6) (slice x 6 1) := by
    funext i; fin_cases i <;> rfl
  have hPair (j : Fin (2 ^ admitted.logT)) := mleAt_pair (slice x 0 6) (slice x 6 1)
    (fun a => Tables.ft admitted.widths (fieldTable w) admitted.pub a j)
    (fun a => Tables.pcImm admitted.widths (fieldTable w) admitted.pub a j)
  unfold sourceFactor atAddress
  rw [hPoint]
  simp only [Tables.LaneRouter.sourceBits, Tables.source, hPair, mleAt_add, mleAt_const_mul,
    mleAt_atAddress_word]
  rfl

private theorem shift_source :
    mleAt r (sourceFactor w x .shift) = routerSource x (routerOpenings w x r) .shift := by
  have hPoint : sourcePoint x .shift = slice x 0 6 := by funext i; fin_cases i <;> rfl
  unfold sourceFactor atAddress
  rw [hPoint]
  exact mleAt_atAddress_word _ _ _

/-- **The source factor at `r₃`** is the source that the verifier computes from the true
openings (`routerSource`): each word read at `(x_{0:6}, r₃)`, weighted by `eq` at the bits of
`x` that select it. -/
theorem mleAt_sourceFactor (ρ : LaneRouter) :
    mleAt r (sourceFactor w x ρ) = routerSource x (routerOpenings w x r) ρ := by
  cases ρ
  exacts [variant_source w x r, shift_source w x r, memory_source w x r, compare_source w x r,
    branch_source w x r]

/-- A position factor at `r₃` is the two-part reading of its table. -/
private theorem mleAt_posFactor (δ : Fin 2) :
    mleAt r (posFactor w x δ) =
      twoPartValue (slice x (6 + 3 * δ.val) 3) r (Tables.posTable (fieldTable w) δ) :=
  mleAt_atAddress _ _ _

end Source

section Facts

variable {admitted : Admitted} (c : RouterCyclesInput admitted) (w : BitTable admitted)

/-- **The term of each member at the true openings is its value at `r₃`**: the product of its
factors read at `r₃`. -/
private theorem routerTerm_routerOpenings (r : Fin admitted.logT → F128) (ρ : LaneRouter) :
    routerTerm c r (routerOpenings w c.x r) ρ = eval r (routerSummand c w ρ) := by
  have e : mleAt r (eqFactor c.r₁) = eq c.r₁ r := mleAt_eq r c.r₁
  have a {m : ℕ} (T : Fin (2 ^ m) → Fin (2 ^ admitted.logT) → F128) (u : Fin m → F128) :
      mleAt r (atAddress T u) = twoPartValue u r T := mleAt_atAddress T u r
  rw [routerSummand, eval_onePartProd]
  cases ρ <;>
    simp only [routerFactors, variantFactors, shiftFactors, memoryFactors, compareFactors,
      branchFactors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, e, a,
      mleAt_sourceFactor, mleAt_posFactor, routerTerm, mul_assoc] <;>
    rfl

/-- Each member has degree at most five in each cycle variable, one per factor. -/
private theorem degreeOf_routerSummand_le (ρ : LaneRouter) (k : Fin admitted.logT) :
    (routerSummand c w ρ).degreeOf k ≤ 5 := by
  refine (degreeOf_onePartProd_le _ k).trans ?_
  cases ρ <;> simp [routerFactors, variantFactors, shiftFactors, memoryFactors, compareFactors,
    branchFactors]

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The member facts of `router.cycles`**: the fold claims are the cube sums of the members,
each member has degree at most five, and the term of each member at the true openings is its
value at `r₃`; the output claims are exactly that the sent values are the true openings. -/
theorem routerCyclesBatch_memberFacts : (routerCyclesBatch admitted bitsOf).MemberFacts :=
  Batch.MemberFacts.ofHonest _ rfl
    (fun c d => ⟨fun h ρ => by
      cases ρ
      exacts [h.variant.trans (cubeSum_onePartProd (variantFactors c (bitsOf d))).symm,
        h.shift.trans (cubeSum_onePartProd (shiftFactors c (bitsOf d))).symm,
        h.memory.trans (cubeSum_onePartProd (memoryFactors c (bitsOf d))).symm,
        h.compare.trans (cubeSum_onePartProd (compareFactors c (bitsOf d))).symm,
        h.branch.trans (cubeSum_onePartProd (branchFactors c (bitsOf d))).symm],
      fun h => ⟨(h .variant).trans (cubeSum_onePartProd (variantFactors c (bitsOf d))),
        (h .shift).trans (cubeSum_onePartProd (shiftFactors c (bitsOf d))),
        (h .memory).trans (cubeSum_onePartProd (memoryFactors c (bitsOf d))),
        (h .compare).trans (cubeSum_onePartProd (compareFactors c (bitsOf d))),
        (h .branch).trans (cubeSum_onePartProd (branchFactors c (bitsOf d)))⟩⟩)
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun c d ρ k => degreeOf_routerSummand_le c (bitsOf d) ρ k)
    (fun c d r ρ => routerTerm_routerOpenings c (bitsOf d) r ρ)

variable (admitted) in
/-- **`router.cycles` is certified**, at the error `(5t + 1) / |F|` of
`routerCyclesStage_errBound`: `1 / |F|` at the coefficients `β`, from false fold claims, and
`5 / |F|` at each of the `t` rounds of degree five. Completeness: the honest openings pass the
terminal check, and the residuals of one-hot chunks are zero. Soundness: true output claims give
each member's value at `r₃` as its term, so the terminal check fails on a false final claim; a
chunk that is not one-hot leaves a nonzero multilinear side polynomial, which a round sends to
zero with probability at most `1 / |F|`, within its error `5 / |F|` (`Batch.stageWithSide_cert`). -/
theorem routerCyclesStage_cert : (routerCyclesStage admitted bitsOf).Cert :=
  Batch.stageWithSide_cert (routerCyclesBatch_memberFacts bitsOf) _

end Facts

end BinaryJoltQed.Piop.Stages
