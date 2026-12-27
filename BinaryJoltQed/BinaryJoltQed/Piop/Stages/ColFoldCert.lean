import BinaryJoltQed.Piop.Stages.ColFold
import BinaryJoltQed.Piop.Stages.SheetFoldCert

/-!
# The column point and the direct opening up to its trace claim are certified

The draw of the column point (`colFoldStage`, `ColFold.lean`) maps the 256 folded columns to the
128 partials at `ρ_7`, which is a halving at `ρ_7` (`columnPartials_eq_halve`). True columns give
true partials at every `ρ_col`, and false columns give true partials with probability at most
`1 / |F|` (`prob_halve_eq_le`, with the challenge read as coordinate 7 of a uniform `ρ_col`). With
the sheet fold before it, the direct opening up to its trace claim (`bitsFoldStage`) is certified
with error `(s + 1) / |F|`.

The trace claim speaks of the packed trace rows. The WHIR opening checks it against the
committed table at a row point of `log T + log P_C` coordinates
(`crates/binary-jolt-verifier/src/commitment.rs:279-290`, `BitsClaim::validate_geometry`). On the
direct path no growth family is present and the trace sheets are all the committed sheets
(`log P_T = log P_C`); under that premise the packed trace rows are the packed committed rows
(`foldedTrueColumns_eq_committed`).

## Main definitions

* `packedCommittedColumn`, `foldedCommittedColumns`: the packed rows of the committed table.

## Main statements

* `colFoldStage_cert`, `colFoldStage_errBound`: the draw of the column point is certified with
  error `1 / |F|`.
* `bitsFoldStage_cert`, `bitsFoldStage_errBound`: the sheet fold followed by the draw is
  certified with error `(s + 1) / |F|`.
* `bitsFoldStage_pre`: its input claims at the start state are those of `reduce.cycles`.
* `foldedTrueColumns_eq_committed`: without growth sheets, the packed trace rows are the packed
  committed rows. `BitsClaimOracle.ofCommitted` (`OpeningsCert.lean`) uses it to build the oracle
  of the packed trace rows from an oracle of the packed committed rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open scoped ENNReal

variable {L : StageLayout} {O : OracleBundle} (view : TableView L O)

/-- **The trace claim of `ρ_col` holds** exactly when the halving at `ρ_7` of the columns is that
of the packed trace rows at the row point. -/
private theorem holds_bitsClaimOf (x : SheetFoldState L 0) (d : O.Data)
    (ρ : Fin 8 → F128) :
    (bitsClaimOf view x ρ).Holds d ↔ ∀ i, halve (n := 7) (ρ 7) x.columns i =
      halve (n := 7) (ρ 7) (foldedTrueColumns view (sheetRowPoint view x) d) i := by
  simp only [BitsClaim.Holds, bitsClaimOf, columnPartials_eq_halve]
  rfl

/-- **The draw of the column point is certified.** True columns give true partials at every
`ρ_col`. From a false column, the partials at a uniform `ρ_col` are all true with probability at
most `1 / |F|`: they are the halving at `ρ_7`, and `ρ_7` is uniform. -/
theorem colFoldStage_cert : (colFoldStage view).Cert := by
  refine drawMapStage_cert (fun x d ρ pre => ?_) fun x d bad => ?_
  · refine (holds_bitsClaimOf view x d ρ).mpr fun i => ?_
    rw [show x.columns = _ from funext pre]
  · have ne : x.columns ≠ foldedTrueColumns view (sheetRowPoint view x) d :=
      fun e => bad (congrFun e)
    have key := prob_halve_eq_le (V := Fin 8 → F128) (n := 7) (fun v => v 7)
      (fun a b t => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
      (fun v => ⟨fun _ => v, rfl⟩) ne
    exact (prEvent_mono _ _ _ fun ρ h => (holds_bitsClaimOf view x d ρ).mp h).trans key

/-- **The error of the draw of the column point** is `1 / |F|`. -/
theorem colFoldStage_errBound :
    (colFoldStage view).errBound = 1 / Fintype.card F128 :=
  (one_div _).symm

/-- **The direct opening up to its trace claim is certified**: the sheet fold and the draw of the
column point are, and the claims after the last round of the fold are those the draw reads. -/
theorem bitsFoldStage_cert : (bitsFoldStage view).Cert :=
  Stage.Cert.seq (sheetFoldStage_cert view) (colFoldStage_cert view) fun y d => by
    rw [show (sheetFoldStage view).Post = SheetFoldHolds view 0 from drawRounds_post _ _ _ _ _]
    exact sheetFoldHolds_zero view y d

/-- **The error of the direct opening up to its trace claim** is `(s + 1) / |F|`. -/
theorem bitsFoldStage_errBound :
    (bitsFoldStage view).errBound = (view.logTraceSheets + 1) / Fintype.card F128 := by
  show (sheetFoldStage view).errBound + (colFoldStage view).errBound = _
  rw [sheetFoldStage_errBound, colFoldStage_errBound, ENNReal.div_add_div_same]

/-- **The input claims at the start are those of `reduce.cycles`**: the fold starts from true
claims exactly when `C_y = Trace(r₆, y)` for every trace column `y`. -/
theorem bitsFoldStage_pre (x : SheetFoldInput view) (d : O.Data) :
    (bitsFoldStage view).Pre x.start d ↔ SheetFoldPre view x d := by
  show (sheetFoldStage view).Pre x.start d ↔ _
  rw [sheetFoldStage, drawRounds_pre]
  exact sheetFoldHolds_start view x d

/-! ## The committed table -/

/-- Bit column `i` of committed sheet `v`: committed column `i + 256 v`. -/
def packedCommittedColumn (i : Fin 256) (v : Fin (2 ^ view.logCommittedSheets)) :
    Fin (256 * 2 ^ view.logCommittedSheets) :=
  ⟨i + 256 * v, by
    have hi := i.isLt
    have hv := v.isLt
    omega⟩

/-- **The packed committed rows at a row point**: at a row point `u` of `log T + log P_C`
coordinates, bit column `i` is `∑_{j, v} eq(u, (j, v)) Cells(j, i + 256 v)`. This is the
multilinear extension of the committed table that the WHIR opening authenticates.
`crates/binary-jolt-verifier/src/commitment.rs:260-269` (`BitsOpening`) -/
def foldedCommittedColumns (row : Fin (L.logT + view.logCommittedSheets) → F128)
    (d : O.Data) (i : Fin 256) : F128 :=
  mleAt row fun j => view.cells d (Tables.slice j 0 L.logT)
    (packedCommittedColumn view i (Tables.slice j L.logT view.logCommittedSheets))

/-- **Without growth sheets the trace claim speaks of the committed table.** When the trace
sheets are all the committed sheets (`log P_T = log P_C`, the case without a growth family), the
packed trace rows at a row point are the packed committed rows at the same point. Rust folds
`layout.log_sheets()` sheet bits and requires the row point to have `log_rows` coordinates
(`crates/binary-jolt-verifier/src/verifier/sheet_fold.rs:40`,
`crates/binary-jolt-verifier/src/commitment.rs:279-290`); this premise is what makes the two
counts agree. -/
theorem foldedTrueColumns_eq_committed (hNoGrow : view.logTraceSheets = view.logCommittedSheets)
    (row : Fin (L.logT + view.logTraceSheets) → F128) (d : O.Data) (i : Fin 256) :
    foldedTrueColumns view row d i =
      foldedCommittedColumns view (row ∘ Fin.cast (by rw [hNoGrow])) d i := by
  obtain ⟨s, c, hle, cells⟩ := view
  dsimp only at hNoGrow
  subst hNoGrow
  rfl

end BinaryJoltQed.Piop.Stages
