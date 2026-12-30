import BinaryJoltQed.Piop.Stages.M.Bridge.CoverageCert
import BinaryJoltQed.Piop.Stages.OpeningsCert

/-!
# The M checks after `router.cycles` for an unreserved M table

The verifier selects the coverage path by whether the M placement has a pointer, and the pointer
exists exactly when some opcode has a positive capacity
(`crates/binary-jolt-arith/src/integer/advice.rs:51-78`,
`crates/binary-jolt-arith/src/integer/placement.rs:368-371`). This file models the case of a
configuration with M whose coverage is kept but whose placement has no pointer. **Rust never takes
this path.** It keeps the registered coverage only when the statement has integer records
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:378-383`), and it builds the read
plan only from kept coverage (`crates/binary-jolt-verifier/src/verifier/lanes.rs:702-705`); a
placement without a pointer has no integer records, so the verifier drops the coverage and runs the
check of `M.absentPostCyclesStage` (`M/Bridge/Coverage/Absent.lean`) instead. Composing that
check after `router.cycles` is future work. At read count zero the error of this path,
`M.EmptyView.emptyPostCyclesMStage_errBound`, is zero, the cost of the absent check. A reserved
table with no live record has a pointer and runs the ordinary pointer checks
(`M/Bridge/Coverage/Reserved.lean`); a configuration without M runs no M check at all
(`M/Bridge/Coverage/Absent.lean`). On the modelled path the verifier
(`crates/binary-jolt-verifier/src/verifier/lanes.rs:768-774`)
1. reads no coverage contribution: `read_coverage` reads a vector of length zero and binds no
   event (`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:136-156`). `check_coverage`
   takes $\mathrm{count}_M = 0$ and checks the advice coverage equation, $0$ plus the rest of the
   advice residual equals zero, and absorbs nothing
   (`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:262-280`). Without a pointer
   `router.cycles` sends $\mathrm{Advice}(r_3)$ only for another family
   (`crates/binary-jolt-verifier/src/proof/router_cycle.rs:100-110`, `mul` is false);
2. draws no pointer certificate vector and returns no record reduction, so `memory.bytecode`
   hosts no M record member (`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:172-174`);
3. still draws one coefficient $\gamma_k$ per read of the read plan and hands
   $\sum_k \gamma_k\,\mathrm{read}_k$ to `reduce.cycles`
   (`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`,
   lines 137-169). Without reads it draws nothing.

`M.EmptyView` holds the values these two stages read and their true values. The coverage check
is a stage with no message (`M.emptyCoverageCheckStage`), and the read coefficients are one draw
(`M.emptyReadPlanStage`).

## Scope

These stages model the path where the M coverage is present and the placement has no pointer.
A reserved table with no live record has a pointer and takes the pointer path
(`reservedEmpty_coveragePre`, `Coverage/Reserved.lean`). When the coverage is absent, Rust skips
both the coverage read and the column claim and checks the advice coverage with
$\mathrm{count}_M = 0$ (`crates/binary-jolt-verifier/src/verifier/lanes.rs:768-783`); that path
has no read-plan draw and is `absentPostCyclesStage` (`Coverage/Absent.lean`). The error here,
$[r > 0]/|F|$, is the bound of this path only; `bridgeRecordView_errBound` is the bound of the path
with a pointer.

## Main definitions

* `M.EmptyView`: the column reads and the rest of the advice residual, and their true values.
* `M.emptyCoverageCheckStage`, `M.emptyReadPlanStage`: the coverage check and the read
  coefficients.
* `M.emptyPostCyclesMStage`: the two in sequence.

## Main statements

* `M.EmptyView.emptyCoverageCheckStage_cert`: the coverage check is certified with error zero.
* `M.EmptyView.emptyReadPlanStage_cert`: the read coefficients are certified with error
  $[r > 0]/|F|$.
* `M.EmptyView.emptyPostCyclesMStage_cert`, `M.EmptyView.emptyPostCyclesMStage_errBound`: the
  checks are certified with error $[r > 0]/|F|$, against $(m + 2 + [r > 0])/|F|$ for the
  pointer checks of a reserved table (`M.RecordView.postCyclesMStage_errBound`).

## Implementation notes

The read count $r$ is a parameter: this file does not derive it from the read plan of an
unreserved table, and `router.cycles` registers no M gather without a pointer
(`crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs:265-273`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive OracleComp CoreDefinitions
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal ProbabilityTheory

namespace M

/-- **The values the M checks after `router.cycles` read for an unreserved M table**, for `r`
column reads, from input claims of type `I`: the column reads and the rest of the advice residual
(the port flag counts plus $\mathrm{Advice}(r_3)$ when sent) that the input carries, and their
true values.
`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs:142-152` -/
structure EmptyView (O : OracleBundle) (I : Type) (r : ℕ) where
  /-- The column reads, in read-plan order. -/
  reads : I → Fin r → F128
  /-- The rest $a$ of the advice residual. -/
  advice : I → F128
  /-- The true column reads. -/
  trueReads : I → O.Data → Fin r → F128
  /-- The true rest $\bar a$ of the advice residual. -/
  trueAdvice : I → O.Data → F128

namespace EmptyView

variable {O : OracleBundle} {I : Type} {r : ℕ} (V : EmptyView O I r)
  (Rest : I → O.Data → Prop)

/-- **The claims every stage passes on**: the claims `Rest` of other components and a true
rest of the advice residual. -/
def Keep (x : I) (d : O.Data) : Prop := Rest x d ∧ V.advice x = V.trueAdvice x d

/-- **The column reads are true.** -/
def ReadsHold (x : I) (d : O.Data) : Prop := V.reads x = V.trueReads x d

/-- **The input claims**: the carried claims, true column reads and the coverage identity
$0 + \bar a = 0$ with no M contribution. -/
def CoveragePre (x : I) (d : O.Data) : Prop :=
  V.Keep Rest x d ∧ V.ReadsHold x d ∧ 0 + V.trueAdvice x d = 0

/-- **The claims after the coverage check**: the coverage identity is checked and dropped. -/
def CheckedPost (x : I) (d : O.Data) : Prop := V.Keep Rest x d ∧ V.ReadsHold x d

/-- **The output claims**: the carried claims and the folded column claim
$\sum_k \gamma_k\,\mathrm{read}_k = \sum_k \gamma_k\,\overline{\mathrm{read}}_k$ that
`reduce.cycles` reduces. -/
def FoldedPost (u : WithValue I (Fin r → F128)) (d : O.Data) : Prop :=
  V.Keep Rest u.claims d ∧
    ∑ k, u.value k * V.reads u.claims k = ∑ k, u.value k * V.trueReads u.claims d k

end EmptyView

open EmptyView

variable {O : OracleBundle} {I : Type} {r : ℕ} (V : EmptyView O I r)
  (Rest : I → O.Data → Prop)

/-- **The coverage check of an unreserved M table.** The prover sends nothing; the verifier checks
$0 + a = 0$ and passes the input claims on. It draws nothing.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::read_coverage`
(lines 136-156) and `check_coverage` (lines 262-280) -/
def emptyCoverageCheckStage : Stage O I I :=
  checkStage "advice coverage" (fun x => decide (0 + V.advice x = 0)) id (V.CoveragePre Rest)
    (V.CheckedPost Rest)

/-- **The draw of the read coefficients** $\gamma_k$ of an unreserved M table, which fold the column
reads into one claim for `reduce.cycles`.
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim` (lines 137-169) -/
def emptyReadPlanStage : Stage O I (WithValue I (Fin r → F128)) :=
  drawStage (Fin r → F128) (V.CheckedPost Rest) (V.FoldedPost Rest) (readPlanError r)

/-- **The M checks after `router.cycles` for an unreserved M table**: the coverage check, then the
read coefficients.
`crates/binary-jolt-verifier/src/verifier/lanes.rs:768-774` -/
def emptyPostCyclesMStage : Stage O I (WithValue I (Fin r → F128)) :=
  (emptyCoverageCheckStage V Rest).seq (emptyReadPlanStage V Rest) id

namespace EmptyView

/-- **The coverage check of an unreserved M table is certified** with error zero: a true
rest $a$ passes it from the coverage identity, and a passed check with a true rest $a$
gives the coverage identity. -/
theorem emptyCoverageCheckStage_cert : (emptyCoverageCheckStage V Rest).Cert :=
  checkStage_cert
    (fun _ _ pre => ⟨decide_eq_true (by rw [pre.1.2]; exact pre.2.2), pre.1, pre.2.1⟩)
    fun _ _ accept post =>
      ⟨post.1, post.2, (congrArg (0 + ·) post.1.2).symm.trans (of_decide_eq_true accept)⟩

/-- **The read coefficients of an unreserved M table are certified** with error $[r > 0]/|F|$: false
reads survive the uniform coefficients with probability at most $1/|F|$, and without reads there
is none. -/
theorem emptyReadPlanStage_cert : (emptyReadPlanStage V Rest).Cert := by
  refine drawStage_cert (fun x d γ pre => ⟨pre.1, by rw [pre.2]⟩) fun x d bad => ?_
  by_cases keep : V.Keep Rest x d
  · have hreads : ¬ V.ReadsHold x d := fun h => bad ⟨keep, h⟩
    have hr : r ≠ 0 := by
      rintro rfl
      exact hreads (funext fun i => i.elim0)
    simp only [readPlanError, hr, ↓reduceIte]
    have hprob := prob_dotProduct_independentGenerator_eq_zero _ (sub_ne_zero.mpr hreads)
    rw [one_div] at hprob
    refine (prEvent_mono _ _ _ fun γ post => ?_).trans hprob.le
    simp only [independentGenerator, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr post.2
  · exact (prEvent_eq_zero_of_forall_not _ _ fun γ post => keep post.1).trans_le bot_le

/-- **The M checks after `router.cycles` for an unreserved M table are certified.** -/
theorem emptyPostCyclesMStage_cert : (emptyPostCyclesMStage V Rest).Cert :=
  (V.emptyCoverageCheckStage_cert Rest).seq (V.emptyReadPlanStage_cert Rest) fun _ _ => Iff.rfl

/-- **The error of the M checks after `router.cycles` for an unreserved M table** is
$[r > 0]/|F|$: zero for the coverage check and $[r > 0]/|F|$ for the read coefficients. -/
theorem emptyPostCyclesMStage_errBound :
    (emptyPostCyclesMStage V Rest).errBound = readPlanError r := by
  change 0 + readPlanError r = _
  rw [zero_add]

end EmptyView

end M

end BinaryJoltQed.Piop.Stages
