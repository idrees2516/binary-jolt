import BinaryJoltQed.Piop.Stages.SheetFoldCert
import BinaryJoltQed.Piop.Stages.Zicclsm.ValueBind

/-!
# The straddle value bind is certified

This file proves that `straddleValueBindStage` is perfectly complete and round-by-round sound,
from the input claims and the value identity of every declared family to the true gather sum
(and the store's true increment field), with the error $\mathrm{valueBindLoss} / |F|$, where
$\mathrm{valueBindLoss} = (m_L + 7) + (m_S + 8)$ over the declared families. With no declared family
the stage is the empty stage, of error zero.

Soundness rests on two bounds. A false value identity is a nonzero table on the cube, which
vanishes at a uniform point with probability at most $n_P / |F|$ (`pointStage_cert`). The gather
sum after a family is affine in the family's three coefficients, so if the sum before it or one of
its fields is false, the sum after it is true with probability at most $1 / |F|$
(`prob_accumulate_le`). The fields of the store family are sent after the load family's
coefficients are drawn and may depend on them; round by round this costs nothing more, and
`prob_accumulate_two_le` states the bound of the two gather draws together: two false gathers
cancel in the sum with probability at most $2 / |F|$, also when the store's errors are chosen
after the load's coefficients.

## Main definitions

None: the file certifies the stages that `Zicclsm/ValueBind.lean` defines.

## Main statements

* `prob_accumulate_le`: one gather draw.
* `prob_accumulate_two_le`: two gather draws, the second error chosen after the first draw.
* `familyStage_cert`, `familyStage_errBound`: one family, with error $(n_P + 1) / |F|$.
* `valueBindStageAt_cert`: the stage with nested output is certified.
* `valueBindOutputClaims_holds_ofNested`: the named output's claims are the nested output's.
* `straddleValueBindStage_pre`, `straddleValueBindStage_post`: the stage's claims.
* `straddleValueBindStage_errBound`, `straddleValueBindStage_cert`: the stage is certified with
  error $\mathrm{valueBindLoss} / |F|$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Zicclsm

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped BigOperators ENNReal

/-! ## The gather draws -/

/-- The gather sum `E + ∑ c_i e_i` after a draw of the coefficients `c`. -/
private def accumulated {k : ℕ} (E : F128) (e : Fin k → F128) (c : Fin k → F128) : F128 :=
  E + ∑ i, c i * e i

/-- The gather sum is affine in the coefficients. -/
private theorem accumulated_affine {k : ℕ} (E : F128) (e : Fin k → F128)
    (x y : Fin k → F128) (t : F128) :
    accumulated E e (x + t • y) =
      accumulated E e x + t * (accumulated E e y - accumulated E e 0) := by
  simp only [accumulated, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, add_sub_cancel_left, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum, add_assoc]

/-- **One gather draw**: if the error `E` of the gather sum before the draw or one of the errors
`e i` of the fields is nonzero, the sum after the draw, `E + ∑ c_i e_i`, is zero with probability
at most `1 / |F|` over uniform coefficients `c`. -/
theorem prob_accumulate_le {k : ℕ} (E : F128) (e : Fin k → F128)
    (h : ¬ (E = 0 ∧ ∀ i, e i = 0)) :
    Pr{let c ← $ᵗ (Fin k → F128)}[E + ∑ i, c i * e i = 0] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  have nonzero : ¬ ∀ c, accumulated E e c = 0 := fun zero => by
    have hE : E = 0 := by simpa [accumulated] using zero 0
    refine h ⟨hE, fun i => ?_⟩
    simpa [accumulated, hE, Pi.single_apply] using zero (Pi.single i 1)
  exact (prEvent_mono _ _ (fun c => accumulated E e c = 0) fun _ h => h).trans
    (prob_affine_zero (accumulated E e) (accumulated_affine E e) nonzero)

/-- **Two gather draws, the second error adaptive**: the load family's errors `E, eL` are fixed
before its coefficients `c.1` are drawn, and the store family's errors `eS c.1` may depend on
them. The final gather sum is zero while some error is nonzero with probability at most
`2 / |F|`: either the sum after the first draw is zero although `E` or `eL` is not, or it is
nonzero or the store's errors are, and the second draw hides that. -/
theorem prob_accumulate_two_le {k : ℕ} (E : F128) (eL : Fin k → F128)
    (eS : (Fin k → F128) → Fin k → F128) :
    Pr{let c ← $ᵗ ((Fin k → F128) × (Fin k → F128))}[
      E + ∑ i, c.1 i * eL i + ∑ i, c.2 i * eS c.1 i = 0 ∧
        ¬ (E = 0 ∧ (∀ i, eL i = 0) ∧ ∀ i, eS c.1 i = 0)] ≤
      2 * (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  let p : (Fin k → F128) → Prop := fun a =>
    E + ∑ i, a i * eL i = 0 ∧ ¬ (E = 0 ∧ ∀ i, eL i = 0)
  let q : (Fin k → F128) × (Fin k → F128) → Prop := fun c =>
    (E + ∑ i, c.1 i * eL i) + ∑ i, c.2 i * eS c.1 i = 0 ∧
      ¬ (E + ∑ i, c.1 i * eL i = 0 ∧ ∀ i, eS c.1 i = 0)
  refine (prEvent_mono _ _ (fun c => p c.1 ∨ q c) fun c hc => ?_).trans
    ((prEvent_or_le _ _ _).trans ?_)
  · by_cases first : E + ∑ i, c.1 i * eL i = 0
    · by_cases hL : E = 0 ∧ ∀ i, eL i = 0
      · exact Or.inr ⟨hc.1, fun h => hc.2 ⟨hL.1, hL.2, h.2⟩⟩
      · exact Or.inl ⟨first, hL⟩
    · exact Or.inr ⟨hc.1, fun h => first h.1⟩
  rw [two_mul, SampleableType.prEvent_uniformSample_fst p]
  refine add_le_add ?_ (SampleableType.prEvent_uniformSample_prod_le_of_forall_fst q fun a => ?_)
  · by_cases hL : E = 0 ∧ ∀ i, eL i = 0
    · exact (prEvent_eq_zero_of_forall_not _ _ fun a ha => ha.2 hL).trans_le bot_le
    · exact (prEvent_mono _ _ _ fun a ha => ha.1).trans (prob_accumulate_le E eL hL)
  · by_cases hS : E + ∑ i, a i * eL i = 0 ∧ ∀ i, eS a i = 0
    · exact (prEvent_eq_zero_of_forall_not _ _ fun b hb => hb.2 hS).trans_le bot_le
    · exact (prEvent_mono _ _ _ fun b hb => hb.1).trans (prob_accumulate_le _ (eS a) hS)

/-! ## One family -/

variable {O : OracleBundle} {X : Type} {n e : ℕ}

/-- A true value identity makes the tables' readings sum to zero at every point. -/
theorem sum_mleAt_eq_zero {T : O.Data → Fin (3 + e) → Fin (2 ^ n) → F128} {d : O.Data}
    (h : ValueHolds T d) (z : Fin n → F128) : ∑ i, mleAt z (T d i) = 0 := by
  rw [← mleAt_sum, show (fun g => ∑ i, T d i g) = fun _ => 0 from funext h]
  simp only [mleAt, mul_zero, Finset.sum_const_zero]

variable (A : ClaimsWithGatherSum O X) (T : O.Data → Fin (3 + e) → Fin (2 ^ n) → F128)

/-- **The point draw is certified**: a false value identity is a nonzero table on the cube, so
its reading at a uniform point vanishes with probability at most `n / |F|`. -/
theorem pointStage_cert : (pointStage A T).Cert := by
  refine drawStage_cert (fun x d z pre => ⟨pre.1, sum_mleAt_eq_zero pre.2 z⟩) fun x d npre => ?_
  refine prob_le_of_not_imp (A := ValueHolds T d) (B := A.Holds x d) (fun h => npre ⟨h.2, h.1⟩)
    (fun _ hz => hz.1) fun hv => ?_
  refine (prEvent_mono _ _ _ fun z hz => ?_).trans
    (prob_mleAt_eq_zero_le (fun g => ∑ i, T d i g) hv)
  rw [mleAt_sum]
  exact hz.2

/-- **The fields are certified**: the honest fields are the true readings, which sum to zero, and
sent fields that are the true readings and pass the check make the readings sum to zero. The
stage draws nothing. -/
theorem fieldsStage_cert : (fieldsStage A T).Cert := by
  refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun x d pre => ?_) (fun x d => ?_)
    fun _ => Finset.sum_const_zero.le
  · exact CompleteAt.send (v := fun o i => mleAt x.value (T o i))
      (completeAt_finish_check (decide_eq_true pre.2) ⟨rfl, pre.1, fun _ => rfl⟩)
  · refine SoundAt.message fun v => soundAt_done fun accept post => ⟨post.1, ?_⟩
    have sum : ∑ i, v i = 0 := of_decide_eq_true (accept _ (List.mem_singleton.mpr rfl))
    exact (Finset.sum_congr rfl fun i _ => (post.2 i).symm).trans sum

/-- **The gather draw is certified**: true fields fold into a true gather sum at every draw. If a
field past the third or another claim is false, no draw makes the claims after it true; otherwise
the gather sum or one of the three gathered fields is false, and the sum after the draw is true
with probability at most `1 / |F|` (`prob_accumulate_le`). -/
theorem gatherStage_cert : (gatherStage A T).Cert := by
  refine drawStage_cert (fun y d c pre => ⟨?_, pre.1.2, fun j => pre.2 _⟩) fun y d npre => ?_
  · change A.claimed y.claims.claims + ∑ i : Fin 3, c i * y.value (Fin.castAdd e i) =
      A.actual y.claims.claims d + ∑ i : Fin 3, c i * mleAt y.claims.value (T d (Fin.castAdd e i))
    rw [pre.1.1]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [pre.2])
  by_cases hr : A.rest y.claims.claims d ∧ ∀ j : Fin e,
      y.value (Fin.natAdd 3 j) = mleAt y.claims.value (T d (Fin.natAdd 3 j))
  · have key : ¬ (A.claimed y.claims.claims - A.actual y.claims.claims d = 0 ∧
        ∀ i : Fin 3, y.value (Fin.castAdd e i) - mleAt y.claims.value (T d (Fin.castAdd e i)) =
          0) := by
      rintro ⟨h0, h1⟩
      refine npre ⟨⟨sub_eq_zero.mp h0, hr.1⟩, fun i => ?_⟩
      induction i using Fin.addCases with
      | left i => exact sub_eq_zero.mp (h1 i)
      | right j => exact hr.2 j
    refine (prEvent_mono _ _ _ fun c hc => ?_).trans (prob_accumulate_le
      (A.claimed y.claims.claims - A.actual y.claims.claims d)
      (fun i => y.value (Fin.castAdd e i) - mleAt y.claims.value (T d (Fin.castAdd e i))) key)
    have h : A.claimed y.claims.claims + ∑ i : Fin 3, c i * y.value (Fin.castAdd e i) =
        A.actual y.claims.claims d +
          ∑ i : Fin 3, c i * mleAt y.claims.value (T d (Fin.castAdd e i)) := hc.1
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_add_sub_comm, h, sub_self]
  · exact (prEvent_eq_zero_of_forall_not _ _ fun c hc => hr hc.2).trans_le bot_le

/-- **One straddle family is certified**: the point draw, the fields and the gather draw in
sequence, each stage's output claims being the next one's input claims. -/
theorem familyStage_cert : (familyStage A T).Cert :=
  (pointStage_cert A T).seq ((fieldsStage_cert A T).seq (gatherStage_cert A T)
    fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-- **The error of one family** is `(n + 1) / |F|`: `n / |F|` at the point draw and `1 / |F|` at
the gather draw. -/
theorem familyStage_errBound :
    (familyStage A T).errBound = ((n + 1 : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  change (n : ℝ≥0∞) / _ + (0 + (Fintype.card F128 : ℝ≥0∞)⁻¹) = _
  rw [zero_add, Nat.cast_add, Nat.cast_one, ENNReal.add_div, one_div]

/-! ## The stage -/

variable (TL : (m : ℕ) → O.Data → Fin (3 + 0) → Fin (2 ^ (m + 6)) → F128)
  (TS : (m : ℕ) → O.Data → Fin (3 + 1) → Fin (2 ^ (m + 7)) → F128)

/-- **The input claims of the value bind with nested output**: the input claims `A.Holds` and the
value identity of every declared family. -/
theorem valueBindStageAt_pre (occ : ZicclsmOccupancy) (x : X) (d : O.Data) :
    (valueBindStageAt A TL TS occ.load occ.store).Pre x d ↔
      A.Holds x d ∧ StraddleValuesHold TL TS occ d := by
  unfold StraddleValuesHold
  rcases occ with ⟨_ | mL, _ | mS⟩
  · exact ⟨fun h => ⟨h, ⟨fun m (h' : none = some m) => (nomatch h'),
      fun m (h' : none = some m) => (nomatch h')⟩⟩, fun h => h.1⟩
  · exact ⟨fun h => ⟨h.1, ⟨fun m (h' : none = some m) => (nomatch h'),
      fun m (h' : some mS = some m) => by cases h'; exact h.2⟩⟩,
    fun h => ⟨h.1, h.2.2 mS rfl⟩⟩
  · exact ⟨fun h => ⟨h.1, ⟨fun m (h' : some mL = some m) => by cases h'; exact h.2,
      fun m (h' : none = some m) => (nomatch h')⟩⟩, fun h => ⟨h.1, h.2.1 mL rfl⟩⟩
  · exact ⟨fun h => ⟨h.1.1, ⟨fun m (h' : some mL = some m) => by cases h'; exact h.1.2,
        fun m (h' : some mS = some m) => by cases h'; exact h.2⟩⟩,
      fun h => ⟨⟨h.1, h.2.1 mL rfl⟩, h.2.2 mS rfl⟩⟩

/-- **The nested output claims of the value bind**: the gather sum after the declared families is
true, and so are the store's increment field and the other claims. -/
theorem valueBindStageAt_post (occ : ZicclsmOccupancy) :
    (valueBindStageAt A TL TS occ.load occ.store).Post =
      (valueBindClaims A TL TS occ.load occ.store).Holds := by
  rcases occ with ⟨_ | mL, _ | mS⟩ <;> rfl

/-- **The error of the value bind with nested output** is `valueBindLoss / |F|`: `(m_L + 7) / |F|`
for a declared load family and `(m_S + 8) / |F|` for a declared store family, zero with neither. -/
theorem valueBindStageAt_errBound (occ : ZicclsmOccupancy) :
    (valueBindStageAt A TL TS occ.load occ.store).errBound =
      (occ.valueBindLoss : ℝ≥0∞) / Fintype.card F128 := by
  rcases occ with ⟨_ | mL, _ | mS⟩
  · change (0 : ℝ≥0∞) = ((0 : ℕ) : ℝ≥0∞) / _
    rw [Nat.cast_zero, ENNReal.zero_div]
  · change (familyStage A (TS mS)).errBound = _
    rw [familyStage_errBound]
    congr 2
    simp only [ZicclsmOccupancy.valueBindLoss, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some]
    omega
  · change (familyStage A (TL mL)).errBound = _
    rw [familyStage_errBound]
    congr 2
  · change (familyStage A (TL mL)).errBound + (familyStage _ (TS mS)).errBound = _
    rw [familyStage_errBound, familyStage_errBound, ← ENNReal.add_div, ← Nat.cast_add]
    congr 2

/-- **The straddle value bind with nested output is certified**: perfectly complete and
round-by-round sound from `A.Holds` and the value identity of every declared family to the true
gather sum and the store's true increment field, with error `valueBindLoss / |F|`
(`valueBindStageAt_errBound`). With both
families the store's value identity passes beside the load family, which keeps the data. -/
theorem valueBindStageAt_cert (occ : ZicclsmOccupancy) :
    (valueBindStageAt A TL TS occ.load occ.store).Cert := by
  rcases occ with ⟨_ | mL, _ | mS⟩
  · exact passStage_cert _
  · exact familyStage_cert _ _
  · exact familyStage_cert _ _
  · exact ((familyStage_cert A (TL mL)).beside _).seq (familyStage_cert _ _) fun _ _ => Iff.rfl

/-! ## The named output -/

/-- **The named output carries the nested output claims**: the claims after the value bind hold
of the named output of nested output claims `y` exactly when they hold of `y`. -/
theorem valueBindOutputClaims_holds_ofNested :
    ∀ {load store : Option ℕ} (y : ValueBindNested X load store) (d : O.Data),
      (valueBindOutputClaims A TL TS ⟨load, store⟩).Holds (ValueBindOutput.ofNested y) d ↔
        (valueBindClaims A TL TS load store).Holds y d
  | none, none, _, _ => by
    simp only [ClaimsWithGatherSum.Holds, valueBindOutputClaims, ValueBindOutput.gatherSum,
      ValueBindOutput.ofNested, IfDeclared.elim, add_zero, and_true, valueBindClaims,
      ValueBindDeltaHolds]
  | some _, none, _, _ => by
    simp only [ClaimsWithGatherSum.Holds, valueBindOutputClaims, ValueBindOutput.gatherSum,
      ValueBindOutput.ofNested, IfDeclared.elim, add_zero, and_true, valueBindClaims, gatherClaims,
      ValueDraws.gather, ValueDraws.trueGather, ValueDraws.ofGathered, IsEmpty.forall_iff,
      ValueBindDeltaHolds]
  | none, some _, _, _ => by
    simp only [ClaimsWithGatherSum.Holds, valueBindOutputClaims, ValueBindOutput.gatherSum,
      ValueBindOutput.ofNested, IfDeclared.elim, add_zero, valueBindClaims, gatherClaims,
      ValueDraws.gather, ValueDraws.trueGather, ValueDraws.ofGathered, ValueDraws.IncrementTrue,
      ValueBindDeltaHolds]
  | some _, some _, _, _ => by
    simp only [ClaimsWithGatherSum.Holds, valueBindOutputClaims, ValueBindOutput.gatherSum,
      ValueBindOutput.ofNested, IfDeclared.elim, valueBindClaims, gatherClaims, ValueDraws.gather,
      ValueDraws.trueGather, ValueDraws.ofGathered, ValueDraws.IncrementTrue, IsEmpty.forall_iff,
      ValueBindDeltaHolds, and_true]

/-- **The input claims of the value bind**: the input claims `A.Holds` and the value identity of
every declared family. -/
theorem straddleValueBindStage_pre (occ : ZicclsmOccupancy) (x : X) (d : O.Data) :
    (straddleValueBindStage A TL TS occ).Pre x d ↔
      A.Holds x d ∧ StraddleValuesHold TL TS occ d :=
  valueBindStageAt_pre A TL TS occ x d

/-- **The output claims of the value bind**: the verifier's gather sum is the true gather sum,
and the store's increment field and the other claims are true. -/
theorem straddleValueBindStage_post (occ : ZicclsmOccupancy) :
    (straddleValueBindStage A TL TS occ).Post = (valueBindOutputClaims A TL TS occ).Holds :=
  rfl

/-- **The error of the value bind** is `valueBindLoss / |F|`: `(m_L + 7) / |F|` for a declared load
family and `(m_S + 8) / |F|` for a declared store family, zero with neither. -/
theorem straddleValueBindStage_errBound (occ : ZicclsmOccupancy) :
    (straddleValueBindStage A TL TS occ).errBound =
      (occ.valueBindLoss : ℝ≥0∞) / Fintype.card F128 := by
  change (valueBindStageAt A TL TS occ.load occ.store).errBound + 0 = _
  rw [add_zero, valueBindStageAt_errBound]

/-- **The straddle value bind is certified**: perfectly complete and round-by-round sound from
`A.Holds` and the value identity of every declared family to the true gather sum and the store's
true increment field, with error `valueBindLoss / |F|` (`straddleValueBindStage_errBound`). -/
theorem straddleValueBindStage_cert (occ : ZicclsmOccupancy) :
    (straddleValueBindStage A TL TS occ).Cert :=
  (valueBindStageAt_cert A TL TS occ).seq (passStage_cert _) fun y d => by
    rw [valueBindStageAt_post]
    exact (valueBindOutputClaims_holds_ofNested A TL TS y d).symm

end BinaryJoltQed.Piop.Stages.Zicclsm
