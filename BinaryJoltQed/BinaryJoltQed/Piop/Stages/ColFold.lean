import BinaryJoltQed.Piop.Stages.SheetFold

/-!
# The column point of the direct opening and its trace claim

After the sheet fold (`SheetFold.lean`) the verifier holds the row point `u = r₆ ‖ rev π` and
256 column values `c_0, …, c_255` that it claims are the packed trace rows at `u`. It then draws
the column point `ρ_col` of eight coordinates
(`crates/binary-jolt-verifier/src/verifier/openings.rs:145-150`, `LOG_SHEET_COLUMNS = 8`) and
derives the trace claim that the WHIR opening checks: the 128 partials
`s_i = c_i + ρ_7 (c_i + c_{128+i})`, which bind the highest column bit to the last coordinate
`ρ_7` (`crates/binary-jolt-verifier/src/whir/bridge.rs:12-53`, `slice_claims`, called from
`BitsOpening::claim`, `crates/binary-jolt-verifier/src/commitment.rs:294-318`). Only `ρ_7` enters
the partials, but the verifier draws all eight coordinates, and the transcript has all eight.

The block `bitsFold` runs the sheet fold and then this draw:

```
protocol
  input x
  run y ← fun _ => (sheetFoldStage view).script x
  run c, oracles o ← fun _ => (colFoldStage view).script y
  output c, oracles o
```

* `x` is the state before the fold: `r₆` and the trace column values `C`
  (`SheetFoldInput.start`).
* The first `run` draws `π_0, …, π_{s-1}` and folds `C` to 256 columns at the row point.
* The second `run` draws `ρ_col` and outputs the trace claim `BitsClaim`: the row point, the
  column point and the 128 partials.

## Main definitions

* `columnPartials`: the 128 partials of 256 column values at `ρ_7`, as `slice_claims` computes
  them.
* `BitsClaim`, `BitsClaim.Holds`: the trace claim and its truth: each partial is the partial of
  the packed trace rows at the row point.
* `bitsClaimOf`, `colFoldStage`: the claim the verifier derives from `ρ_col`, and the draw as a
  stage.
* `bitsFoldStage`, `bitsFold`, `bitsFoldTranscript`: the sheet fold followed by the draw, its
  block and its transcript.

## Main statements

* `columnPartials_eq_halve`: the partials are the halving at `ρ_7` of the 256 columns.
* `eval_colFold`: on `ρ_col` the draw checks nothing and outputs `bitsClaimOf x ρ_col`.
* `eval_bitsFold`: on `π_0, …, π_{s-1}, ρ_col` the block checks nothing and outputs the trace
  claim `(r₆ ‖ rev π, ρ_col, columnPartials (foldColumns π C) ρ_7)`.

`ColFoldCert.lean` proves the certificates, the error bounds `1 / |F|` and `(s + 1) / |F|`, and
the reading of the trace claim on the committed table.

## Implementation notes

Rust's record `BitsClaim` keeps only `ρ_7` (`column_point_high`,
`crates/binary-jolt-verifier/src/commitment.rs:270-276`); the record here keeps all eight
coordinates, and its claims read coordinate 7. The claims stop at the 128 partials, which are
what the WHIR opening receives (`crates/binary-jolt-verifier/src/whir/bridge.rs:58`, `tau`), not
at the scalar `BitsOpening::value` (`crates/binary-jolt-verifier/src/commitment.rs:321-330`),
which is not used to verify the opening.

The stage is general in the number `s` of trace sheet bits. Rust's layout check caps `s` at one
(`MAX_LOG_SHEETS`, `crates/binary-jolt-arith/src/layout.rs:31`; the check at
`crates/binary-jolt-arith/src/layout.rs:571-579`). On plain RV64I the verifier builds its layout
with `Layout::new_with_configuration` (`crates/binary-jolt-verifier/src/statement.rs:587-611`),
whose chunk counts must fit in one sheet (`chunk_counts`,
`crates/binary-jolt-arith/src/layout.rs:94-133`), so there `s = 0` and the fold draws nothing.
`Admitted.admissible` (`Protocol.Layout.Admissible`) states the same one-sheet condition on the
chunk widths. A layout of two sheets can arise only from the constructors that take chosen chunk
widths, `Layout::with_read_address_counts` and `Layout::from_admitted_widths`
(`crates/binary-jolt-arith/src/layout.rs:483-531`). `TableView` does not tie `s` to the admitted
widths, so the headline (`rv64iStage_errBound`) keeps `s` general and charges `s / |F|` for the
fold.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open scoped ENNReal Interactive.Choreo.ProtocolNotation

/-- **The 128 partials** of the 256 column values `v` at `h`: `s_i = v_i + h (v_i + v_{128+i})`,
which binds the highest column bit to `h`.
`crates/binary-jolt-verifier/src/whir/bridge.rs:44-51` (`slice_claims`) -/
def columnPartials (v : Fin 256 → F128) (h : F128) : Fin 128 → F128 :=
  fun i => v (Fin.castAdd 128 i) + h * (v (Fin.castAdd 128 i) + v (Fin.natAdd 128 i))

/-- The partials are the halving of the columns at `h`. -/
theorem columnPartials_eq_halve (v : Fin 256 → F128) (h : F128) (i : Fin 128) :
    columnPartials v h i = halve (n := 7) h v i := by
  have low : v (Fin.castAdd 128 i) = v (⟨i, by omega⟩ : Fin (2 ^ (7 + 1))) := rfl
  have high : v (Fin.natAdd 128 i) = v (⟨i + 2 ^ 7, by omega⟩ : Fin (2 ^ (7 + 1))) :=
    congrArg v (Fin.ext (by simp only [Fin.val_natAdd]; omega))
  rw [columnPartials, low, high, halve]
  ring

variable {L : StageLayout} {O : OracleBundle} (view : TableView L O)

/-- **The trace claim** that the WHIR opening checks: a row point of `log T + s` coordinates,
cycle bits first, a column point of eight coordinates, and 128 partials.
`crates/binary-jolt-verifier/src/commitment.rs:270-276` -/
structure BitsClaim where
  /-- The row point `r₆ ‖ rev π`. -/
  rowPoint : Fin (L.logT + view.logTraceSheets) → F128
  /-- The column point `ρ_col`. -/
  columnPoint : Fin 8 → F128
  /-- The 128 partials `s_i`. -/
  partials : Fin 128 → F128

variable {view} in
/-- **The trace claim holds** of the committed data `d` when each partial is the partial at `ρ_7`
of the packed trace rows at the row point. -/
def BitsClaim.Holds (c : BitsClaim view) (d : O.Data) : Prop :=
  ∀ i, c.partials i =
    columnPartials (foldedTrueColumns view c.rowPoint d) (c.columnPoint 7) i

/-- **The trace claim of the column point `ρ_col`**, from the state after the sheet fold: its row
point, `ρ_col`, and the partials of its 256 columns at `ρ_7`.
`crates/binary-jolt-verifier/src/commitment.rs:294-318` (`BitsOpening::claim`) -/
def bitsClaimOf (x : SheetFoldState L 0) (ρ : Fin 8 → F128) : BitsClaim view :=
  ⟨sheetRowPoint view x, ρ, columnPartials x.columns (ρ 7)⟩

/-- **The draw of the column point.**

1. The verifier draws `ρ_col = (ρ_0, …, ρ_7)`.
2. It outputs the trace claim: the row point, `ρ_col` and the partials
   `s_i = c_i + ρ_7 (c_i + c_{128+i})` of the 256 folded columns `c`.

The prover sends nothing and the verifier checks nothing. The draw charges `1 / |F|`: if some
column is false, the partials at a uniform `ρ_7` are all true with probability at most `1 / |F|`.
Input claims: `SheetFoldPost`. Output claims: `BitsClaim.Holds`.
`crates/binary-jolt-verifier/src/verifier/openings.rs:145-150` -/
def colFoldStage : Stage O (SheetFoldState L 0) (BitsClaim view) :=
  drawMapStage (Fin 8 → F128) (bitsClaimOf view) (SheetFoldPost view) BitsClaim.Holds
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The verifier's checks in the draw of the column point**: on its one challenge `ρ_col`,
none; it outputs `bitsClaimOf x ρ_col` and keeps the committed data. -/
theorem eval_colFold (x : SheetFoldState L 0) (d : O.Data) (ρ : Fin 8 → F128) :
    ((colFoldStage view).script x).eval d ⟨ρ, ⟨⟩⟩ = ([], bitsClaimOf view x ρ, d) :=
  rfl

/-! ## The sheet fold and the column point -/

/-- **The direct opening up to its trace claim**: the sheet fold, then the draw of the column
point on its output. Its error bound is `(s + 1) / |F|` (`bitsFoldStage_errBound`). Input
claims: `SheetFoldHolds view s`, which at `x.start` are those of `reduce.cycles`
(`bitsFoldStage_pre`). Output claims: `BitsClaim.Holds`.
`crates/binary-jolt-verifier/src/verifier/openings.rs:137-150` -/
def bitsFoldStage : Stage O (SheetFoldState L view.logTraceSheets) (BitsClaim view) :=
  (sheetFoldStage view).seq (colFoldStage view) id

/-- **The block of the direct opening up to its trace claim**: the sheet fold, then the draw of
the column point. -/
def bitsFold : Choreo.OracleScript (SheetFoldState L view.logTraceSheets) O
    (BitsClaim view) O (bitsFoldStage view).spec Unit Unit :=
  protocol
    input x
    run y ← fun _ => (sheetFoldStage view).script x
    run c, oracles o ← fun _ => (colFoldStage view).script y
    output c, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem bitsFold_eq_script : bitsFold view = (bitsFoldStage view).script :=
  rfl

/-- **The transcript of the direct opening up to its trace claim**: `π_0, …, π_{s-1}`, then
`ρ_col`. -/
def bitsFoldTranscript (π : Fin view.logTraceSheets → F128) (ρ : Fin 8 → F128) :
    OracleTranscript (bitsFoldStage view).spec :=
  (sheetFoldStage view).seqTranscript (colFoldStage view) (sheetFoldTranscript view π) ⟨ρ, ⟨⟩⟩

/-- **The verifier's checks in the direct opening up to its trace claim**: on the challenges
`π_0, …, π_{s-1}` and `ρ_col`, none. It outputs the trace claim with the row point
`r₆ ‖ rev π`, the column point `ρ_col` and the partials at `ρ_7` of the columns
`foldColumns π C`, and keeps the committed data. -/
theorem eval_bitsFold (x : SheetFoldState L view.logTraceSheets) (d : O.Data)
    (π : Fin view.logTraceSheets → F128) (ρ : Fin 8 → F128) :
    ((bitsFoldStage view).script x).eval d (bitsFoldTranscript view π ρ) =
      ([], ⟨Fin.append x.cyclePoint (π ∘ Fin.rev), ρ,
        columnPartials (foldColumns π x.columns) (ρ 7)⟩, d) := by
  erw [Stage.eval_seq, eval_sheetFold]
  dsimp only
  erw [eval_colFold]
  refine Prod.ext rfl (Prod.ext (congrArg (BitsClaim.mk · ρ _) ?_) rfl)
  show Fin.append x.cyclePoint (fun j => reversedPoint π x.sheetPoint j) = _
  congr
  funext j
  simp only [reversedPoint, dite_eq_left j.isLt, Function.comp_apply]

end BinaryJoltQed.Piop.Stages
