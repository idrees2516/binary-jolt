import VCVio.OracleComp.Constructions.SampleableType.SchwartzZippel
import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Layer.Cube
import BinaryJoltQed.Piop.Integer.Proofs.Multilinear
import BinaryJoltQed.Piop.KeyLink.Agreement
import BinaryJoltQed.Piop.Stages.M.Bridge.Coverage
import BinaryJoltQed.Piop.Stages.SheetFoldCert

/-!
# The certificates of the M checks after `router.cycles`

The coverage check draws nothing: a passed check and a true contribution give the coverage
identity at $r_3$. The draw of $(c, \beta)$ tests a linear form: with a false pushed weight or
contribution the discrepancy is a nonzero linear form in $(c, \beta)$, which takes the value of
the residual sum with probability at most $1/|F|$; with true ones and an uncertified pointer the
residual sum is nonzero at a Boolean $\tau$. The draw of $\tau$ is a multilinear collision, with
probability at most $m/|F|$, and the draw of $\mu$ tests an affine form, with probability at most
$1/|F|$. The read coefficients test a linear form when there is a read.

## Main definitions

* `RecordView.gapVector`: the errors of the pushed weights, then of the contribution, the vector
  of coefficients of the discrepancy as a linear form in $(c, \beta)$ (a proof helper).

## Main statements

* `mCoverageCheckStage_cert`: the coverage check is certified with error zero.
* `pointerCertDrawStage_cert`, `pointerCertDrawStage_errBound`: the pointer certificate draws are
  certified with error $(m + 2)/|F|$.
* `readPlanClaimStage_cert`: the read coefficients are certified with error $[r > 0]/|F|$.
* `mChecksStage_cert`, `mChecksStage_errBound`: the M checks after `router.cycles` are certified
  with error $(m + 2 + [r > 0])/|F|$.
* `mChecksStage_keeps`: they pass on their input claims.
* `eval_mChecks`: the verifier's one check, $\mathrm{count}_M + \mathrm{Advice}(r_3) = 0$.
* `postCyclesMStage_cert`, `postCyclesMStage_errBound`: the same beside carried claims.
* `cyclesRecordView_holds`: the gather member's output claims make the pushed weights and the
  column reads of `cyclesRecordView` true.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive OracleComp CoreDefinitions
open BinaryJoltQed.Verifier.Transcript (F128)
open Integer (multilinearAt cubeWeight)
open scoped ENNReal ProbabilityTheory

namespace M

/-- **A nonzero linear form takes a given value** at a uniform point with probability at most
$1/|F|$: the affine polynomial $\sum_j e_j X_j - \kappa$ is nonzero of degree one. -/
theorem prob_linear_eq_le {k : ℕ} (e : Fin k → F128) (he : e ≠ 0) (κ : F128) :
    Pr{let c ← $ᵗ (Fin k → F128)}[∑ j, c j * e j = κ] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  classical
  let p : MvPolynomial (Fin k) F128 :=
    ∑ j, MvPolynomial.X j * MvPolynomial.C (e j) - MvPolynomial.C κ
  have heval (c : Fin k → F128) : MvPolynomial.eval c p = ∑ j, c j * e j - κ := by
    simp only [p, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  obtain ⟨j₀, hj₀⟩ : ∃ j, e j ≠ 0 := by
    by_contra h
    exact he (funext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
  have hp : p ≠ 0 := by
    intro h0
    have h1 := heval (Pi.single j₀ 1)
    have h2 := heval 0
    rw [h0, map_zero] at h1 h2
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.zero_apply, Finset.sum_const_zero, zero_sub] at h1 h2
    exact hj₀ ((sub_eq_zero.mp h1.symm).trans (neg_eq_zero.mp h2.symm))
  have hd : p.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      (MvPolynomial.totalDegree_finsetSum_le fun j _ =>
        (MvPolynomial.totalDegree_mul _ _).trans (by simp))
      (by simp))
  refine (prEvent_mono _ _ _ fun c hc => ?_).trans
    ((prEvent_eval_eq_zero_univ_le_div p hp hd).trans_eq ?_)
  · rw [heval, hc, sub_self]
  · rw [Nat.cast_one, one_div]

/-- The multilinear extension at the Boolean point of record `i` is the table's entry. -/
theorem multilinearAt_rankPoint {m : ℕ} (a : Fin (2 ^ m) → F128) (i : Fin (2 ^ m)) :
    multilinearAt (KeyLink.rankPoint m i : Fin m → F128) a = a i := by
  unfold multilinearAt
  rw [Finset.sum_eq_single i]
  · rw [show cubeWeight (KeyLink.rankPoint m i : Fin m → F128) i = 1 from
      (KeyLink.cubeWeight_rankPoint i.isLt i.isLt).trans
        (ite_eq_left_iff.mpr fun h => absurd rfl h),
      one_mul]
  · intro j _ hj
    rw [show cubeWeight (KeyLink.rankPoint m i : Fin m → F128) j = 0 from
      (KeyLink.cubeWeight_rankPoint i.isLt j.isLt).trans
        (ite_eq_right_iff.mpr fun h => absurd (Fin.ext h).symm hj),
      zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The multilinear extension of a constant table is the constant. -/
theorem multilinearAt_const {m : ℕ} (τ : Fin m → F128) (c : F128) :
    multilinearAt τ (fun _ : Fin (2 ^ m) => c) = c := by
  unfold multilinearAt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => cubeWeight τ i) (2 ^ m),
    Integer.sum_cubeWeight_eq_one, one_mul]

/-- Distinct tables have the same multilinear extension at a uniform point with probability at
most $m/|F|$. -/
theorem prob_multilinearAt_eq_le {m : ℕ} (a b : Fin (2 ^ m) → F128) (h : a ≠ b) :
    Pr{let τ ← $ᵗ (Fin m → F128)}[multilinearAt τ a = multilinearAt τ b] ≤
      (m : ℝ≥0∞) / Fintype.card F128 := by
  have bound := Integer.LayerProof.mle_collision a b h
  rw [field_card_eq_two_pow_128, ENNReal.div_eq_inv_mul, _root_.mul_comm]
  simpa only [Integer.fieldAtom, Nat.cast_pow, Nat.cast_ofNat] using bound

namespace RecordView

variable {O : OracleBundle} {I : Type} {n r : ℕ} (V : RecordView O I n r)
  (Rest : I → O.Data → Prop)

/-- The record claim is the sum the record member proves exactly when the discrepancy is the
residual sum. -/
theorem recordClaim_eq_iff (w : V.Mirrored) (d : O.Data) :
    V.recordClaim w = V.recordTotal w d ↔
      V.gap w.claims.claims d = V.mirrorSum w.claims.claims.claims.claims d w.claims.value w.value
    := by
  have hgap : V.gap w.claims.claims d = V.recordClaim w - V.recordBase w d := by
    simp only [gap, recordClaim, recordBase, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hgap, recordTotal, sub_eq_iff_eq_add']

/-- With true pushed weights and contribution, the discrepancy is zero. -/
theorem gap_eq_zero {y : Combined I n} {d : O.Data} (pushed : V.PushedHold y.claims.claims d)
    (count : y.claims.value = V.trueCount y.claims.claims d) : V.gap y d = 0 := by
  unfold gap
  rw [count, sub_self, mul_zero, add_zero]
  exact Finset.sum_eq_zero fun j _ => by rw [congrFun pushed j, sub_self, mul_zero]

/-- On a certified pointer the residual sum is zero. -/
theorem mirrorSum_eq_zero {x : I} {d : O.Data} (cert : V.Certified x d) (τ μ) :
    V.mirrorSum x d τ μ = 0 := by
  simp only [mirrorSum, multilinearAt, cert μ, mul_zero, Finset.sum_const_zero]

/-- The errors of the pushed weights, then of the contribution. -/
def gapVector (y : Counted I) (d : O.Data) : Fin (n + 1) → F128 :=
  Fin.snoc (α := fun _ => F128) (fun j => V.pushed y.claims j - V.truePushed y.claims d j)
    (y.value - V.trueCount y.claims d)

/-- The discrepancy as a linear form in $(c, \beta)$. -/
theorem gap_eq_sum (y : Counted I) (c : Fin (n + 1) → F128) (d : O.Data) :
    V.gap ⟨y, c⟩ d = ∑ j, c j * V.gapVector y d j := by
  rw [Fin.sum_univ_castSucc]
  simp only [gap, gapVector, Fin.snoc_castSucc, Fin.snoc_last]

/-- **The coverage check is certified** with error zero: a true contribution passes it from the
coverage identity, and a passed check with a true contribution and a true
$\mathrm{Advice}(r_3)$ gives the coverage identity. -/
theorem mCoverageCheckStage_cert : (mCoverageCheckStage V).Cert := by
  refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun x d pre => ?_) (fun x d => ?_)
    fun _ => Finset.sum_const_zero.le
  · have hcheck : V.trueCount x d + V.advice x = 0 := by rw [pre.advice]; exact pre.covered
    exact CompleteAt.send (v := V.trueCount x) (completeAt_finish_check (decide_eq_true hcheck)
      ⟨rfl, pre.advice, pre.reads, pre.pushed, pre.certified, rfl⟩)
  · refine SoundAt.message fun v => soundAt_done fun accept post => ?_
    have hcheck : v + V.advice x = 0 := of_decide_eq_true (accept _ (List.mem_singleton.mpr rfl))
    change V.CountedPost ⟨x, v⟩ d at post
    obtain ⟨advice, reads, pushed, cert, count⟩ := post
    refine ⟨advice, reads, pushed, cert, ?_⟩
    change V.trueCount x d + V.trueAdvice x d = 0
    rw [← count, ← advice]
    exact hcheck

/-- **The draw of $(c, \beta)$ is certified** with error $1/|F|$. -/
theorem combineDrawStage_cert : (combineDrawStage V).Cert := by
  refine drawStage_cert (fun y d c pre => ⟨pre.1, pre.2.1, fun τ μ => ?_⟩) fun y d bad => ?_
  · rw [V.gap_eq_zero pre.2.2.1 pre.2.2.2.2, V.mirrorSum_eq_zero pre.2.2.2.1]
  by_cases keep : V.AdviceHolds y.claims d ∧ V.ReadsHold y.claims d
  · by_cases true : V.PushedHold y.claims d ∧ y.value = V.trueCount y.claims d
    · have hcert : ¬ V.Certified y.claims d := fun cert =>
        bad ⟨keep.1, keep.2, true.1, cert, true.2⟩
      obtain ⟨μ, i, hne⟩ : ∃ μ i, V.residual y.claims d μ i ≠ 0 := by
        by_contra h
        exact hcert fun μ i => not_not.mp fun hi => h ⟨μ, i, hi⟩
      refine (prEvent_eq_zero_of_forall_not _ _ fun c post => hne ?_).trans_le bot_le
      have h := post.2.2 (KeyLink.rankPoint _ i) μ
      rw [V.gap_eq_zero (y := ⟨y, c⟩) true.1 true.2, mirrorSum, multilinearAt_rankPoint] at h
      exact h.symm
    · have he : V.gapVector y d ≠ 0 := by
        intro h0
        refine true ⟨funext fun j => sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
        · simpa only [gapVector, Fin.snoc_castSucc, Pi.zero_apply] using congrFun h0 j.castSucc
        · simpa only [gapVector, Fin.snoc_last, Pi.zero_apply] using congrFun h0 (Fin.last n)
      refine (prEvent_mono _ _ _ fun c post => ?_).trans
        (prob_linear_eq_le _ he (V.mirrorSum y.claims d 0 0))
      rw [← V.gap_eq_sum]
      exact post.2.2 0 0
  · exact (prEvent_eq_zero_of_forall_not _ _ fun c post => keep ⟨post.1, post.2.1⟩).trans_le
      bot_le

/-- **The draw of $\tau$ is certified** with error $m/|F|$: a discrepancy that differs from the
residual sum somewhere is a difference of two tables' multilinear extensions. -/
theorem pointDrawStage_cert : (pointDrawStage V).Cert := by
  refine drawStage_cert (fun y d τ pre => ⟨pre.1, pre.2.1, pre.2.2 τ⟩) fun y d bad => ?_
  by_cases keep : V.AdviceHolds y.claims.claims d ∧ V.ReadsHold y.claims.claims d
  · obtain ⟨τ₀, μ₀, hne⟩ : ∃ τ μ, V.gap y d ≠ V.mirrorSum y.claims.claims d τ μ := by
      by_contra h
      exact bad ⟨keep.1, keep.2, fun τ μ => not_not.mp fun hm => h ⟨τ, μ, hm⟩⟩
    have hab : V.residual y.claims.claims d μ₀ ≠ fun _ => V.gap y d := fun h =>
      hne (by rw [mirrorSum, h, multilinearAt_const])
    refine (prEvent_mono _ _ _ fun τ post => ?_).trans (prob_multilinearAt_eq_le _ _ hab)
    rw [multilinearAt_const]
    exact (post.2.2 μ₀).symm
  · exact (prEvent_eq_zero_of_forall_not _ _ fun τ post => keep ⟨post.1, post.2.1⟩).trans_le
      bot_le

/-- The residual sum is affine in the mirror coefficients. -/
theorem mirrorSum_affine (x : I) (d : O.Data)
    (τ : Fin V.logRecords → F128) :
    ∃ (A : F128) (B : Fin V.mirrors → F128), ∀ μ, V.mirrorSum x d τ μ = A + ∑ k, μ k * B k := by
  choose a b hab using V.mirror_affine x d
  refine ⟨∑ i : Fin (2 ^ V.logRecords), cubeWeight τ (i : ℕ) * a i,
    fun k => ∑ i : Fin (2 ^ V.logRecords), cubeWeight τ (i : ℕ) * b i k, fun μ => ?_⟩
  simp only [mirrorSum, multilinearAt, hab, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring)

/-- **The draw of $\mu$ is certified** with error $1/|F|$, since the residual is affine in the
mirror coefficients: a discrepancy that differs from the residual sum somewhere differs from a
nonconstant affine form, or from a constant. -/
theorem mirrorDrawStage_cert : (mirrorDrawStage V).Cert := by
  refine drawStage_cert (fun z d μ pre => ⟨pre.1, pre.2.1, ?_⟩) fun z d bad => ?_
  · exact (V.recordClaim_eq_iff _ d).mpr (pre.2.2 μ)
  by_cases keep : V.AdviceHolds z.claims.claims.claims d ∧ V.ReadsHold z.claims.claims.claims d
  · obtain ⟨μ₀, hne⟩ : ∃ μ, V.gap z.claims d ≠ V.mirrorSum z.claims.claims.claims d z.value μ := by
      by_contra h
      exact bad ⟨keep.1, keep.2, fun μ => not_not.mp fun hm => h ⟨μ, hm⟩⟩
    obtain ⟨A, B, hAB⟩ := V.mirrorSum_affine z.claims.claims.claims d z.value
    by_cases hB : B = 0
    · refine (prEvent_eq_zero_of_forall_not _ _ fun μ post => hne ?_).trans_le bot_le
      have h := (V.recordClaim_eq_iff ⟨z, μ⟩ d).mp post.2.2
      rw [hAB] at h ⊢
      simpa only [hB, Pi.zero_apply, mul_zero, Finset.sum_const_zero] using h
    · refine (prEvent_mono _ _ _ fun μ post => ?_).trans
        (prob_linear_eq_le B hB (V.gap z.claims d - A))
      have h := (V.recordClaim_eq_iff ⟨z, μ⟩ d).mp post.2.2
      change V.gap z.claims d = V.mirrorSum z.claims.claims.claims d z.value μ at h
      rw [hAB] at h
      rw [h, add_sub_cancel_left]
  · exact (prEvent_eq_zero_of_forall_not _ _ fun μ post => keep ⟨post.1, post.2.1⟩).trans_le
      bot_le

/-- **The pointer certificate draws are certified.** -/
theorem pointerCertDrawStage_cert : (pointerCertDrawStage V).Cert :=
  (V.combineDrawStage_cert.seq V.pointDrawStage_cert fun _ _ => Iff.rfl).seq
    V.mirrorDrawStage_cert fun _ _ => Iff.rfl

/-- **The error of the pointer certificate draws** is $(m + 2)/|F|$: $1/|F|$ for the linear form
in $(c, \beta)$, $m/|F|$ for $\tau$ and $1/|F|$ for $\mu$. Rust's grinding prices the phase at
$(m + 3)/|F|$, one per linear group with $c$ and $\beta$ apart
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::pointer_groups`, lines 54-67). -/
theorem pointerCertDrawStage_errBound :
    (pointerCertDrawStage V).errBound =
      ((V.logRecords + 2 : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  change (Fintype.card F128 : ℝ≥0∞)⁻¹ + (V.logRecords : ℝ≥0∞) / Fintype.card F128 +
    (Fintype.card F128 : ℝ≥0∞)⁻¹ = _
  rw [← one_div, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  congr 1
  push_cast
  ring

/-- **The read coefficients are certified** with error $[r > 0]/|F|$: false reads survive the
uniform coefficients with probability at most $1/|F|$, and without reads there is none. -/
theorem readPlanClaimStage_cert : (readPlanClaimStage V).Cert := by
  refine drawMapStage_cert (fun w d γ pre => ⟨pre.1, pre.2.2, Finset.sum_congr rfl fun k _ =>
    congrArg (γ k * ·) (congrFun pre.2.1 k)⟩) fun w d bad => ?_
  by_cases keep :
      V.AdviceHolds w.claims.claims.claims.claims d ∧ V.recordClaim w = V.recordTotal w d
  · have hreads : ¬ V.ReadsHold w.claims.claims.claims.claims d := fun h => bad ⟨keep.1, h, keep.2⟩
    have hr : r ≠ 0 := by
      rintro rfl
      exact hreads (funext fun i => i.elim0)
    simp only [readPlanError, hr, ↓reduceIte]
    have hprob := prob_dotProduct_independentGenerator_eq_zero _ (sub_ne_zero.mpr hreads)
    rw [one_div] at hprob
    refine (prEvent_mono _ _ _ fun γ post => ?_).trans hprob.le
    simp only [independentGenerator, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr post.reads
  · exact (prEvent_eq_zero_of_forall_not _ _ fun γ post => keep ⟨post.advice, post.record⟩).trans_le
      bot_le

/-- **The M checks after `router.cycles` are certified.** -/
theorem mChecksStage_cert : (mChecksStage V).Cert :=
  (V.mCoverageCheckStage_cert.seq V.pointerCertDrawStage_cert fun _ _ => Iff.rfl).seq
    V.readPlanClaimStage_cert fun _ _ => Iff.rfl

/-- **The error of the M checks after `router.cycles`** is $(m + 2 + [r > 0])/|F|$: zero for the
coverage check, $(m + 2)/|F|$ for the pointer certificate draws, $[r > 0]/|F|$ for the read
coefficients. -/
theorem mChecksStage_errBound :
    (mChecksStage V).errBound =
      ((V.logRecords + 2 + if r = 0 then 0 else 1 : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  change 0 + (pointerCertDrawStage V).errBound + readPlanError r = _
  rw [pointerCertDrawStage_errBound, zero_add, readPlanError]
  split_ifs
  · rw [add_zero, Nat.add_zero]
  · rw [← one_div, ENNReal.div_add_div_same]
    congr 1
    push_cast
    ring

/-- The coverage check makes its one check and outputs the contribution beside the input. -/
private lemma eval_mCoverageCheck (x : I) (d : O.Data) (count : F128) :
    ((mCoverageCheckStage V).script x).eval d ⟨count, ⟨⟩⟩ =
      ([⟨"advice coverage", decide (count + V.advice x = 0)⟩], ⟨x, count⟩, d) :=
  rfl

/-- **The checks of the M checks after `router.cycles`.** On the input claims `x`, the sent
coverage contribution $\mathrm{count}_M$ = `count` and the drawn coefficients $(c, \beta)$, point
$\tau$, mirror coefficients $\mu$ and read coefficients $\gamma$, the verifier makes one check,
$$\mathrm{count}_M + \mathrm{Advice}(r_3) = 0,$$
and outputs all of them beside `x`; it keeps the committed data. The record claim and the folded
column claim are not checked here: `memory.bytecode` and `reduce.cycles` reduce them.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::check_coverage` (lines 262-280) and
`RegisteredCoverage::prepare` (lines 159-191);
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim` (lines 137-169) -/
theorem eval_mChecks (x : I) (d : O.Data) (count : F128) (combine : Fin (n + 1) → F128)
    (τ : Fin V.logRecords → F128) (μ : Fin V.mirrors → F128) (γ : Fin r → F128) :
    ((mChecksStage V).script x).eval d (mChecksTranscript V count combine τ μ γ) =
      ([⟨"advice coverage", decide (count + V.advice x = 0)⟩],
        ⟨x, count, combine, τ, μ, γ⟩, d) := by
  erw [Stage.eval_seq, Stage.eval_seq, V.eval_mCoverageCheck]
  rfl

/-- The coverage check passes on its input claims. -/
private lemma mCoverageCheckStage_keeps :
    (mCoverageCheckStage V).Keeps id fun y : Counted I => y.claims := by
  rintro x d ⟨v, ⟨⟩⟩
  rfl

/-- The pointer certificate draws pass on the input claims of the coverage check. -/
private lemma pointerCertDrawStage_keeps :
    (pointerCertDrawStage V).Keeps (fun y : Counted I => y.claims)
      fun w => w.claims.claims.claims.claims :=
  Stage.Keeps.seq (input := id)
    (Stage.Keeps.seq (input := id) (drawStage_keeps fun y : Counted I => y.claims)
      (drawStage_keeps fun y : Combined I n => y.claims.claims) fun _ => rfl)
    (drawStage_keeps fun z : V.Pointed => z.claims.claims.claims) fun _ => rfl

/-- The draw of the read coefficients passes on the input claims of the coverage check. -/
private lemma readPlanClaimStage_keeps :
    (readPlanClaimStage V).Keeps (fun w => w.claims.claims.claims.claims) MChecksOutput.claims := by
  rintro w d ⟨γ, ⟨⟩⟩
  rfl

/-- **The M checks pass on their input claims**: the output's `claims` field is the input. -/
theorem mChecksStage_keeps : (mChecksStage V).Keeps id MChecksOutput.claims :=
  ((V.mCoverageCheckStage_keeps.seq V.pointerCertDrawStage_keeps fun _ => rfl).seq
    V.readPlanClaimStage_keeps) fun _ => rfl

/-- **The M checks with carried claims are certified**: `mChecksStage_cert` beside the claims
`Rest`, which the stage passes on (`mChecksStage_keeps`). -/
theorem postCyclesMStage_cert : (postCyclesMStage V Rest).Cert :=
  (V.mChecksStage_cert.besideKept V.mChecksStage_keeps Rest).mapOut
    (fun _ _ => ⟨fun h => ⟨⟨h.1.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, h.1.advice⟩, h.1.reads, h.1.pushed, h.1.certified, h.1.covered⟩⟩)
    fun _ _ => ⟨fun h => ⟨⟨h.2, h.1.advice⟩, h.1.record, h.1.reads⟩,
      fun h => ⟨⟨h.1.2, h.2.1, h.2.2⟩, h.1.1⟩⟩

/-- **The error of the M checks with carried claims** is that of `mChecksStage`,
$(m + 2 + [r > 0])/|F|$. -/
theorem postCyclesMStage_errBound :
    (postCyclesMStage V Rest).errBound =
      ((V.logRecords + 2 + if r = 0 then 0 else 1 : ℕ) : ℝ≥0∞) / Fintype.card F128 :=
  V.mChecksStage_errBound

end RecordView

/-- **The gather member's output claims make the pushed weights and the column reads of
`cyclesRecordView` true.** -/
theorem cyclesRecordView_holds {O : OracleBundle} {NOut Γ : Type} {t n : ℕ}
    (T : CycleSources O Γ t n) (advice : NOut → F128) (logRecords mirrors : ℕ)
    (trueAdvice trueCount : NOut × T.gather.Out → O.Data → F128)
    (residual : NOut × T.gather.Out → O.Data → (Fin mirrors → F128) →
      Fin (2 ^ logRecords) → F128)
    (mirror_affine : ∀ z d i, ∃ (a : F128) (b : Fin mirrors → F128), ∀ μ,
      residual z d μ i = a + ∑ k, b k * μ k) (z : NOut × T.gather.Out) (d : O.Data)
    (post : z.2.weights = T.gather.honestWeights z.2.state z.2.r₃ d ∧
      z.2.words = T.gather.honestWords z.2.state z.2.r₃ d) :
    let V := cyclesRecordView T advice logRecords mirrors trueAdvice trueCount residual
      mirror_affine
    V.PushedHold z d ∧ V.ReadsHold z d :=
  post

end M

end BinaryJoltQed.Piop.Stages
