import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.ColFoldCert
import BinaryJoltQed.Piop.Stages.Openings

/-!
# `open.columns` is certified

This file proves that `columnOpeningStage` is perfectly complete and round-by-round sound, from
the output claims of `reduce.cycles` (`CycleOutputClaims`) to nothing pending, with the error of
`columnOpeningStage_errBound`, and with no hypothesis beyond the input claims and the agreement
of the two oracles with the committed data: `ColumnOracle` answers the multilinear extension of
the committed table, and `BitsClaimOracle` the partials of the packed trace rows. Without growth
sheets an oracle of the packed committed rows is an oracle of the packed trace rows
(`BitsClaimOracle.ofCommitted`).

**Without a deferred family** the check that the endpoint is absent costs nothing and starts
the sheet fold from the claims `C_y = Trace(r₆, y)` (`sheetFoldHolds_start`). The sheet fold and
the draw of the column point charge `1 / |F|` per draw, `(s + 1) / |F|` in all, with
`s = log P_T` (`bitsFoldStage_cert`), and end with the trace claim. The oracle of the packed
trace rows answers the true partials, so the last check rejects every false trace claim and
costs nothing.

**With a deferred family** the check that the endpoint is present costs nothing. The mixed claim
minus its true value is
`ρ − β_F ∑_i γ_{F,i} ∑_z ω̂_i(r₆, z) Cells(r₆, z) + ∑_y δ_y (C_y − Trace(r₆, y))`, which is
affine in `δ`. A false column value or residual makes it a nonzero affine function, which
vanishes with probability at most `1 / |F|` (`prob_affine_zero`). The polynomial of the column
Sum-check sums over the column cube to the true value of the mixed claim
(`cubeSum_openingSummand`), so the batch's certificate (`Batch.stage_cert`) gives `1 / |F|` at
`α` and `2 / |F|` at each round. The last check against the oracle rejects every false value
`a`.

## Main definitions

* `CommittedBitsOracle`, `BitsClaimOracle.ofCommitted`: the oracle of the packed committed rows,
  and the oracle of the packed trace rows it gives without growth sheets.

## Main statements

* `checkStage_cert`, `openingCheck_cert`, `bitsClaimCheck_cert`: a one-check stage, and the
  checks against the two oracles, are certified.
* `cubeSum_openingSummand`, `eval_openingSummand`: the column Sum-check's polynomial sums to the
  true mixed claim, and its value at a point.
* `mixDraw_cert`, `columnBatch_memberFacts`: the draw of `δ` is certified, and the member of the
  column batch satisfies the member facts.
* `bitsOpeningStage_cert`, `directOpeningStage_cert`, `deferredOpeningStage_cert`,
  `columnOpeningStage_cert`: the opening of the trace claim, the two cases, and `open.columns`,
  are certified.
* `directOpeningStage_errBound`: the direct opening has error `(s + 1) / |F|`.
* `columnOpeningStage_pre`: the input claims are `CycleOutputClaims` in both cases.
* `columnOpeningStage_errBound`: the error is `(2 + 2 · log W_C) / |F|` with a deferred
  family, and `(s + 1) / |F|` without.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open scoped ENNReal

variable {L : StageLayout} {O : OracleBundle} (view : TableView L O)
  (shape : CycleBatchShape L)

/-! ## Stages of checks -/

variable {view} in
/-- **A one-check stage is certified** when true input claims pass the check and give true
output claims, and a passed check with true output claims gives true input claims. It draws no
challenge, so its error is zero. -/
theorem checkStage_cert {In Out : Type} {name : String} {test : In → Bool} {next : In → Out}
    {Pre : In → O.Data → Prop} {Post : Out → O.Data → Prop}
    (complete : ∀ x d, Pre x d → test x = true ∧ Post (next x) d)
    (sound : ∀ x d, test x = true → Post (next x) d → Pre x d) :
    (checkStage name test next Pre Post).Cert := by
  refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun x d pre => ?_) (fun x d => ?_)
    fun _ => Finset.sum_const_zero.le
  · exact completeAt_finish_check (complete x d pre).1 ⟨rfl, (complete x d pre).2⟩
  · exact soundAt_done fun accept post =>
      sound x d (accept _ (List.mem_singleton.mpr rfl)) post

/-- **The check against the oracle is certified**: true claims pass it, since the oracle answers
`A_r(u_i)`, and a passed check makes every claim true. It draws no challenge. -/
theorem openingCheck_cert (oracle : ColumnOracle view) (k : ℕ) :
    (openingCheck view oracle k).Cert := by
  refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun c d pre => ?_) (fun c d => ?_)
    fun _ => Finset.sum_const_zero.le
  · refine completeAt_finish (s := (openingCheck view oracle k).script c) rfl ?_ ?_
    · erw [eval_openingCheck]
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      exact fun i => (pre i).symm
    · erw [eval_openingCheck]
      exact ⟨rfl, trivial⟩
  · refine soundAt_done fun accept _ => ?_
    erw [eval_openingCheck] at accept
    have h := accept _ (List.mem_singleton.mpr rfl)
    simp only [decide_eq_true_eq] at h
    exact fun i => (h i).symm

/-- **The check of the trace claim is certified**: a true trace claim passes it, since the
oracle answers the true partials, and a passed check makes the trace claim true. It draws no
challenge. -/
theorem bitsClaimCheck_cert (oracle : BitsClaimOracle view) :
    (bitsClaimCheck view oracle).Cert := by
  refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun c d pre => ?_) (fun c d => ?_)
    fun _ => Finset.sum_const_zero.le
  · refine completeAt_finish (s := (bitsClaimCheck view oracle).script c) rfl ?_ ?_
    · erw [eval_bitsClaimCheck]
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      exact fun i => (pre i).symm
    · erw [eval_bitsClaimCheck]
      exact ⟨rfl, trivial⟩
  · refine soundAt_done fun accept _ => ?_
    erw [eval_bitsClaimCheck] at accept
    have h := accept _ (List.mem_singleton.mpr rfl)
    simp only [decide_eq_true_eq] at h
    exact fun i => (h i).symm

/-- **The oracle of the packed committed rows**, the table that the WHIR opening authenticates. A
query at a row point `u` of `log T + log P_C` coordinates and a coordinate `h` answers the 128
partials at `h` of the packed committed rows at `u` (`foldedCommittedColumns`).
`crates/binary-jolt-verifier/src/commitment.rs:270-276` (`BitsClaim`) and its length check
`crates/binary-jolt-verifier/src/commitment.rs:279-290` -/
structure CommittedBitsOracle where
  /-- The query at a row point and a column coordinate. -/
  query : (Fin (L.logT + view.logCommittedSheets) → F128) → F128 → O.Query
  /-- How the verifier reads the 128 partials from the oracle's answer to the query. -/
  read : ∀ q, O.spec q → Fin 128 → F128
  /-- The answer is the partials of the packed committed rows. -/
  agrees : ∀ d u h i, read (query u h) (O.answer d (query u h)) i =
    columnPartials (foldedCommittedColumns view u d) h i

variable {view} in
/-- **Without growth sheets an oracle of the committed rows is an oracle of the trace rows.**
When the trace sheets are all the committed sheets (`log P_T = log P_C`), the oracle of the
packed committed rows, queried at the same row point, answers the partials of the packed trace
rows (`foldedTrueColumns_eq_committed`). -/
def BitsClaimOracle.ofCommitted (hNoGrow : view.logTraceSheets = view.logCommittedSheets)
    (oracle : CommittedBitsOracle view) : BitsClaimOracle view where
  query u h := oracle.query (u ∘ Fin.cast (by rw [hNoGrow])) h
  read := oracle.read
  agrees d u h i := (oracle.agrees d _ h i).trans (congrArg (columnPartials · h i)
    (funext fun j => (foldedTrueColumns_eq_committed view hNoGrow u d j).symm))

/-! ## Without a deferred family -/

/-- The check that the endpoint is absent is certified when the family does not defer: the
claims before the sheet fold are the column claims of `reduce.cycles`. -/
private theorem endpointAbsent_cert (hD : familyDeferred view shape = false) :
    (endpointAbsent view shape).Cert := by
  refine checkStage_cert (fun x d pre => ⟨?_, ?_⟩) fun x d none post => ?_
  · have h := pre.deferred
    rw [hD] at h
    cases e : x.endpoint with
    | none => rfl
    | some _ => simp [e] at h
  · exact (sheetFoldHolds_start view ⟨x.point, x.columns⟩ d).mpr pre.columns
  · have e : x.endpoint = Option.none := Option.isNone_iff_eq_none.mp none
    refine ⟨(sheetFoldHolds_start view ⟨x.point, x.columns⟩ d).mp post, ?_, ?_⟩
    · rw [e, hD]
      rfl
    · intro ep h
      rw [e] at h
      exact absurd h (by simp)

/-- **The opening of the trace claim is certified**: the sheet fold and the draw of the column
point are (`bitsFoldStage_cert`), and they end with the trace claim that the check reads. -/
theorem bitsOpeningStage_cert (oracle : BitsClaimOracle view) :
    (bitsOpeningStage view oracle).Cert :=
  Stage.Cert.seq (bitsFoldStage_cert view) (bitsClaimCheck_cert view oracle) fun _ _ => Iff.rfl

/-- **The opening without a deferred family is certified**: the check that the endpoint is
absent leaves the claims of the sheet fold before its first round, which the opening of the
trace claim reads. -/
theorem directOpeningStage_cert (hD : familyDeferred view shape = false)
    (oracle : BitsClaimOracle view) : (directOpeningStage view shape oracle).Cert :=
  Stage.Cert.seq (endpointAbsent_cert view shape hD) (bitsOpeningStage_cert view oracle)
    fun y d => by
      rw [show (bitsOpeningStage view oracle).Pre = SheetFoldHolds view _ from
        drawRounds_pre _ _ _ _ _]
      rfl

/-- **The error of the opening without a deferred family** is `(s + 1) / |F|`: `1 / |F|` at
each sheet challenge `π_j` and at `ρ_col`; the two checks add none. -/
theorem directOpeningStage_errBound (oracle : BitsClaimOracle view) :
    (directOpeningStage view shape oracle).errBound =
      (view.logTraceSheets + 1) / Fintype.card F128 := by
  show 0 + ((bitsFoldStage view).errBound + 0) = _
  rw [bitsFoldStage_errBound, add_zero, zero_add]

/-! ## With a deferred family -/

/-- The check that the endpoint is present is certified when the family defers. -/
private theorem endpointPresent_cert (hD : familyDeferred view shape = true) :
    (endpointPresent view shape).Cert := by
  refine checkStage_cert (fun x d pre => ?_) fun x d some post => ?_
  · have present : x.endpoint.isSome = true := pre.deferred.trans hD
    obtain ⟨ep, e⟩ := Option.isSome_iff_exists.mp present
    refine ⟨present, pre.columns, ?_⟩
    simp only [deferredColumns, e, Option.getD_some]
    exact pre.endpoint ep e
  · obtain ⟨ep, e⟩ := Option.isSome_iff_exists.mp some
    simp only [deferredColumns, e, Option.getD_some] at post
    refine ⟨post.1, (Option.isSome_iff_exists.mpr ⟨ep, e⟩).trans hD.symm, fun ep' h => ?_⟩
    rw [e, Option.mem_def, Option.some_inj] at h
    subst h
    exact post.2

variable {view shape} in
/-- The mixed claim minus its true value. -/
private def mixGap (x : DeferredColumns view shape) (d : O.Data)
    (δ : Fin view.traceColumns → F128) : F128 :=
  mixedClaim x δ - mixedTrueValue x δ d

/-- The gap is affine in `δ`. -/
private theorem mixGap_affine (x : DeferredColumns view shape) (d : O.Data)
    (a b : Fin view.traceColumns → F128) (t : F128) :
    mixGap x d (a + t • b) = mixGap x d a + t * (mixGap x d b - mixGap x d 0) := by
  simp only [mixGap, mixedClaim, mixedTrueValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- The claims of the deferred family hold when the gap vanishes at every `δ`: `δ = 0` isolates
the residual, and a unit `δ` each column. -/
private theorem holds_of_gap (x : DeferredColumns view shape) (d : O.Data)
    (zero : ∀ δ, mixGap x d δ = 0) : x.Holds d := by
  have h0 := zero 0
  simp only [mixGap, mixedClaim, mixedTrueValue, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero] at h0
  refine ⟨fun y => ?_, sub_eq_zero.mp h0⟩
  have hy := zero (Pi.single y 1)
  simp only [mixGap, mixedClaim, mixedTrueValue, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hy
  linear_combination hy - h0

/-- **The draw of `δ` is certified** with error `1 / |F|`: true claims give the true mixed claim
at every `δ`, and from false claims the gap, affine in `δ` and not identically zero, vanishes
with probability at most `1 / |F|`. -/
theorem mixDraw_cert : (mixDraw view shape).Cert := by
  refine drawStage_cert (fun x d δ pre => ?_) fun x d bad => ?_
  · change mixedClaim x δ = mixedTrueValue x δ d
    rw [mixedClaim, mixedTrueValue, pre.2]
    simp only [pre.1]
  · exact (prEvent_mono _ _ (fun δ => mixGap x d δ = 0) fun δ h => sub_eq_zero.mpr h).trans
      (prob_affine_zero (mixGap x d) (mixGap_affine view shape x d)
        fun zero => bad (holds_of_gap view shape x d zero))

/-- The family part of `Ψ` against the committed values sums to `β_F` times the family's value. -/
private theorem family_sum (x : DeferredColumns view shape) (d : O.Data) :
    ∑ z, x.endpoint.weight * (∑ i, x.endpoint.gammas i *
        mleAt x.point (fun j => (x.endpoint.claims i).weight j z)) *
      committedValuesAt view x.point d z =
    x.endpoint.weight * familyGrowthValue view x.endpoint.claims x.endpoint.gammas x.point d := by
  simp only [familyGrowthValue, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The trace part of `Ψ` against the committed values sums to `∑_y δ_y Trace(r₆, y)`. -/
private theorem trace_sum (x : DeferredColumns view shape) (δ : Fin view.traceColumns → F128)
    (d : O.Data) :
    ∑ z, (∑ y, if view.traceColumn y = z then δ y else 0) * committedValuesAt view x.point d z =
      ∑ y, δ y * columnValuesAt view x.point d y := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- **The column Sum-check's polynomial sums to the true mixed claim**: over the column cube,
`∑_z Ψ(z) A_{r₆}(z) = β_F ∑_i γ_{F,i} ∑_z ω̂_i(r₆, z) Cells(r₆, z) + ∑_y δ_y Trace(r₆, y)`. -/
theorem cubeSum_openingSummand (x : DeferredColumns view shape)
    (δ : Fin view.traceColumns → F128) (d : O.Data) :
    Hosted.cubeSum (openingSummand x δ d) = mixedTrueValue x δ d := by
  rw [openingSummand, cubeSum_onePartProd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Fintype.sum_equiv (finCongr (openingRounds_card view))
    (fun v => psiTable x δ v * openingTable view x.point d v)
    (fun z => psiWeight x δ z * committedValuesAt view x.point d z) fun _ => rfl]
  simp only [psiWeight, add_mul, Finset.sum_add_distrib]
  rw [family_sum, trace_sum]
  rfl

/-- The column Sum-check's polynomial at a point `q` is `Ψ̃(q) · A_{r₆}(q)`. -/
theorem eval_openingSummand (x : DeferredColumns view shape) (δ : Fin view.traceColumns → F128)
    (d : O.Data) (q : Fin (openingRounds view) → F128) :
    MvPolynomial.eval q (openingSummand x δ d) =
      mleAt q (psiTable x δ) * mleAt q (openingTable view x.point d) := by
  rw [openingSummand, eval_onePartProd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- **The member of the column batch satisfies the member facts**: its polynomial has degree two
in each variable; its claim is true exactly when the mixed claim is (`cubeSum_openingSummand`);
the honest value `a = A_{r₆}(q)` makes its term `Ψ̃(q) · A_{r₆}(q)`, its value at `q`; and the
output claim holds exactly when `a` is the honest value. -/
theorem columnBatch_memberFacts : (columnBatch view shape).MemberFacts := by
  refine Batch.MemberFacts.ofHonest _ rfl (fun x d => ?_) (fun _ _ _ _ _ _ =>
    ⟨fun h _ => h, fun h => h 0⟩) (fun _ _ _ k => degreeOf_onePartProd_le _ k) fun x d r _ => ?_
  · change mixedClaim x.claims x.value = mixedTrueValue x.claims x.value d ↔ _
    rw [← cubeSum_openingSummand]
    exact ⟨fun h _ => h, fun h => h ()⟩
  · exact (eval_openingSummand view shape x.claims x.value d r).symm

/-- **The opening with a deferred family is certified**, with the error of its draws:
`1 / |F|` at `δ`, `1 / |F|` at `α` and `2 / |F|` at each round. Each `run` line of the block
`deferredOpening` passes true claims on to the next, and from false claims an accepting run of a
line ends with true claims only through a bad challenge of its own stage. -/
theorem deferredOpeningStage_cert (hD : familyDeferred view shape = true)
    (oracle : ColumnOracle view) : (deferredOpeningStage view shape oracle).Cert := by
  have c₁ := endpointPresent_cert view shape hD
  have c₂ := mixDraw_cert view shape
  have c₃ := (columnBatch view shape).stage_cert (columnBatch_memberFacts view shape)
  have c₄ := openingCheck_cert view oracle 1
  refine Stage.Cert.of_inputs (fun x d => ?_) (fun x d pre => ?_) (fun x d => ?_) fun path => ?_
  · exact eval_bind_keeps (c₁.keeps x d) fun _ => eval_bind_keeps (c₂.keeps _ d) fun _ =>
      eval_bind_keeps (c₃.keeps _ d) fun _ => eval_bind_keeps (c₄.keeps _ d) fun _ _ => rfl
  · exact c₁.bindComplete pre fun _ h₁ => c₂.bindComplete h₁ fun _ h₂ =>
      c₃.bindComplete h₂ fun _ h₃ =>
        CompleteAt.bind (c₄.completeAt h₃) fun _ _ h => completeAt_output h
  · exact c₁.bindScope (frame := True) (fun h => h.1) fun _ =>
      c₂.bindScope (frame := True) id fun _ => c₃.bindScope (frame := True) id fun claim =>
        (SoundAt.bind_of_accepts (c₄.soundAt claim d) fun _ _ => soundAt_output id).weaken
          (fun h => ⟨h, trivial⟩) fun _ _ h => h
  · exact c₁.sum_errThen_le (c₂.sum_errThen_le (c₃.sum_errThen_le c₄.sum_errThenOutput_le)) path

/-! ## `open.columns` -/

/-- **The input claims of `open.columns`** are the output claims of `reduce.cycles`, in both
cases. -/
theorem columnOpeningStage_pre (oracle : TraceOracle view) (x : CycleOutput view shape)
    (d : O.Data) :
    (columnOpeningStage view shape oracle).Pre x d ↔ CycleOutputClaims view shape x d := by
  by_cases hD : familyDeferred view shape = true
  · simp only [columnOpeningStage, hD, ↓reduceIte]; exact Iff.rfl
  · simp only [columnOpeningStage, hD, Bool.false_eq_true, ↓reduceIte]; exact Iff.rfl

/-- **`open.columns` is certified** from the output claims of `reduce.cycles`
(`CycleOutputClaims`) to nothing pending, with the error of `columnOpeningStage_errBound`: from
true claims every honest run accepts, and from false claims a run accepts only through a bad
draw: of `δ`, `α` or a challenge of the column rounds with a deferred family, and of a sheet
challenge `π_j` or of `ρ_col` without. -/
theorem columnOpeningStage_cert (oracle : TraceOracle view) :
    (columnOpeningStage view shape oracle).Cert := by
  by_cases hD : familyDeferred view shape = true
  · simp only [columnOpeningStage, hD, ↓reduceIte]
    exact deferredOpeningStage_cert view shape hD oracle.columns
  · simp only [columnOpeningStage, hD, Bool.false_eq_true, ↓reduceIte]
    exact directOpeningStage_cert view shape (Bool.eq_false_iff.mpr hD) oracle.bits

/-- **The error of `open.columns`** is `(2 + 2 · log W_C) / |F|` with a deferred family:
`1 / |F|` at `δ`, `1 / |F|` at `α` and `2 / |F|` at each of the `log W_C` rounds. Without a
deferred family it is `(s + 1) / |F|`, with `s = log P_T`: `1 / |F|` at each sheet challenge and
at `ρ_col` (`directOpeningStage_errBound`). -/
theorem columnOpeningStage_errBound (oracle : TraceOracle view) :
    (columnOpeningStage view shape oracle).errBound =
      if familyDeferred view shape then
        (2 + 2 * openingRounds view : ℝ≥0∞) / Fintype.card F128
      else (view.logTraceSheets + 1) / Fintype.card F128 := by
  by_cases hD : familyDeferred view shape = true
  · simp only [columnOpeningStage, hD, ↓reduceIte]
    have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have degree (j) : (columnBatch view shape).degree j = 2 := rfl
    have rounds : (columnBatch view shape).rounds = openingRounds view := rfl
    simp only [deferredOpeningStage, endpointPresent, checkStage, mixDraw, drawStage,
      openingCheck, Batch.stage, BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, rounds, nsmul_eq_mul, ENNReal.coe_div q, zero_add, add_zero]
    push_cast [div_eq_mul_inv]
    ring
  · simp only [columnOpeningStage, hD, Bool.false_eq_true, ↓reduceIte]
    exact directOpeningStage_errBound view shape oracle.bits

end BinaryJoltQed.Piop.Stages
