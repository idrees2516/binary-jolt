import BinaryJoltQed.Piop.Stages.Cycles.Defs

/-!
# The sheet fold of the direct opening

`reduce.cycles` ends with the values `C_y = Trace(r₆, y)` of the `W_T = 256 · 2^s` trace columns
at the final cycle point `r₆`, where `s = log P_T` is the number of sheet bits of the trace
(`SizedTable.logTraceSheets`). Trace column `y = column + 256 · sheet` holds bit column `column`
of sheet `sheet`. When no family member defers, Rust does not open each column: it folds the
sheets of `C` into the 256 bit columns of one packed row, and the commitment is then opened at a
row point of `log T + s` coordinates. This file models that fold as a stage. Its first section
defines the generic stage of draws in sequence, `drawRounds`, which `ColFold.lean` also uses.

The fold has `s` rounds. In each round the verifier draws a scalar `π` and halves the column
vector: the lower half is replaced by `(1 + π) · low + π · high` (`halve`). The highest remaining
sheet variable is bound first, so the first challenge `π_0` binds sheet bit `s - 1` and the last
binds sheet bit `0`. The row point names the lowest variable first: it is `r₆ ‖ rev π`, the cycle
point followed by the challenges in reverse order of drawing
(`crates/binary-jolt-verifier/src/verifier/sheet_fold.rs:28-62`, called from
`crates/binary-jolt-verifier/src/verifier/openings.rs:130-136`). The stage `sheetFoldStage` is

```
protocol
  input x
  run x₁ ← fun _ => (sheetFoldRound view (s - 1)).script x
  …
  run xₛ ← fun _ => (sheetFoldRound view 0).script xₛ₋₁
  run y, oracles o ← fun _ => (passStage (SheetFoldHolds view 0)).script xₛ
  output y, oracles o
```

where `sheetFoldRound view k` draws `π_{s-1-k}`, binds sheet bit `k` to it and halves the
`2^{8+k+1}` columns to `2^{8+k}`, and the empty stage `passStage` outputs `xₛ` unchanged. Round
`k` is named by the sheet bit it binds. It is draw number `s - 1 - k`, counting from zero, and
the rounds run from `k = s - 1` down to `k = 0`. The stage is the generic combinator
`drawRounds` of `s` draws in sequence, each a `drawMapStage` that draws a challenge and updates
the claims. The script is `drawRounds` unrolled: `drawRounds_succ_eq_sheetFoldRound` checks by
`rfl` that `k + 1` rounds are `sheetFoldRound view k` followed by `k` rounds, and zero rounds are
`passStage` by definition.

The claims after round `k` (`SheetFoldHolds k`) say that each remaining column `i` is the true
column value with the bound sheet bits at their challenges and the `k` free ones Boolean:
`columns_i = ∑_v eq(p_{k:s}, v) Trace(r₆, i + 2^{8+k} v)` (`foldedAt`). After the last round they
say that each of the 256 columns is the multilinear extension of the packed trace rows at the
row point (`foldedTrueColumns`, `SheetFoldPost`).

## Main definitions

* `drawMapStage`: a stage that draws one challenge and maps the claims with it.
* `passStage`: the stage that draws and checks nothing.
* `drawRounds`, `drawRoundsTranscript`, `runRounds`: `n` draws in sequence, their transcript, and
  the claims after them.
* `halve`, `foldColumns`: one round of the fold and all of them, as Rust computes them.
* `SheetFoldInput`, `SheetFoldInput.start`: the cycle point and the trace columns from
  `reduce.cycles`, and the state before the first round.
* `SheetFoldState`, `foldStep`: the claims between rounds and one round on them.
* `sheetFoldRound`: one round as a stage.
* `traceAt`, `foldedAt`, `SheetFoldHolds`: the true values the claims name, and the claims.
* `packedColumn`, `foldedTrueColumns`, `sheetRowPoint`, `SheetFoldPre`, `SheetFoldPost`: the
  packed row of the trace, the row point, and the claims before and after the fold.
* `sheetFoldStage`, `sheetFoldTranscript`: the fold as a stage and its transcript.
* `reversedPoint`: the sheet point after the draws, with coordinate `j` equal to `π_{s-1-j}`.

## Main statements

* `eval_drawRounds`: the verifier makes no check in `n` draws and outputs the claims after them.
* `drawRounds_succ_eq_sheetFoldRound`: `k + 1` rounds of the fold are one round, then `k`.
* `runRounds_foldStep`, `sheetRowPoint_runRounds`: the claims after the rounds, and the row point
  `r₆ ‖ rev π`.
* `eval_sheetFold`: on the transcript `π_0, …, π_{s-1}` the fold makes no check, outputs the row
  point `r₆ ‖ rev π` and the columns `foldColumns π C`, and keeps the committed data.

`SheetFoldCert.lean` proves the certificate and the error bound `s / |F|`.

## Implementation notes

Rust checks `columns.len() == layout.columns()` before the first draw
(`crates/binary-jolt-verifier/src/verifier/sheet_fold.rs:35-37`); here the type
`Fin view.traceColumns → F128` fixes the length. The state keeps the sheet point as a function on
all of `ℕ`, of which round `k` sets coordinate `k`, so that the state of every round has the same
type for the point; only coordinates below `s` are read. The fold reads only the trace sheets.
Rust folds `layout.log_sheets()` variables and opens the commitment at a row point of
`log_rows` coordinates, so the opening needs the trace sheets to be all the committed sheets
(`crates/binary-jolt-verifier/src/verifier/openings.rs:138`,
`crates/binary-jolt-verifier/src/commitment.rs::BitsClaim::validate_geometry`); this holds when
no growth family is present, and `foldedTrueColumns_eq_committed` (`ColFoldCert.lean`) uses it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

/-! ## Draws in sequence -/

section Rounds

variable {O : OracleBundle} {In Out : Type}

/-- **The draw-and-map stage.** The verifier draws a challenge `c` from `C` and outputs the
claims `next x c`; it checks nothing, keeps the committed data and charges `ε` at the draw.
`Pre` and `Post` are the input and output claims. A
round of the sheet fold, which draws `π` and halves the columns, and the draw of the column point
`ρ_col`, which computes the 128 partials, are such stages. -/
def drawMapStage (C : Type) [SampleableType C] (next : In → C → Out) (Pre : In → O.Data → Prop)
    (Post : Out → O.Data → Prop) (ε : ℝ≥0∞) : Stage O In Out where
  spec := OracleProtocolSpec.challenge C OracleProtocolSpec.done
  script :=
    protocol
      input x, oracles o
      verifier sends challenge c : C
      output (next x c), oracles o
  Pre := Pre
  Post := Post
  err _ := ε
  errBound := ε

/-- **The empty stage**: it passes the claims on, draws and checks nothing, and its error is
zero. It is the fold with no sheet variable, `s = 0`. -/
def passStage (Holds : In → O.Data → Prop) : Stage O In In where
  spec := OracleProtocolSpec.done
  script x := outputLine x
  Pre := Holds
  Post := Holds
  err _ := 0
  errBound := 0

variable {State : ℕ → Type} (C : Type) [SampleableType C]
  (Holds : ∀ k, State k → O.Data → Prop) (next : ∀ k, State (k + 1) → C → State k) (ε : ℝ≥0∞)

/-- **`n` draws in sequence.** The claims of type `State k` hold when `Holds k` does. From claims
`State n` the verifier draws `n` challenges `c_0, …, c_{n-1}` one at a time; draw `c_j` maps the
claims of type `State (n - j)` to `next (n - j - 1) x c_j`. Each draw charges `ε`, so the error
bound is `n ε` (`drawRounds_errBound`). With `n = 0` the stage is `passStage`. -/
def drawRounds : ∀ n, Stage O (State n) (State 0)
  | 0 => passStage (Holds 0)
  | k + 1 => (drawMapStage C (next k) (Holds (k + 1)) (Holds k) ε).seq (drawRounds k) id

/-- **The transcript of `n` draws**: the challenges `c_0, …, c_{n-1}` in the order of drawing. -/
def drawRoundsTranscript : ∀ n, (Fin n → C) → OracleTranscript (drawRounds C Holds next ε n).spec
  | 0, _ => ⟨⟩
  | k + 1, c => (drawMapStage C (next k) (Holds (k + 1)) (Holds k) ε).seqTranscript
      (drawRounds C Holds next ε k) ⟨c 0, ⟨⟩⟩ (drawRoundsTranscript k (Fin.tail c))

variable {C} in
/-- **The claims after `n` draws** of the challenges `c_0, …, c_{n-1}`, from the claims `x`. -/
def runRounds : ∀ n, State n → (Fin n → C) → State 0
  | 0, x, _ => x
  | k + 1, x, c => runRounds k (next k x (c 0)) (Fin.tail c)

/-- The input claims of `n` draws are `Holds n`. -/
theorem drawRounds_pre : ∀ n, (drawRounds C Holds next ε n).Pre = Holds n
  | 0 => rfl
  | _ + 1 => rfl

/-- The output claims of `n` draws are `Holds 0`. -/
theorem drawRounds_post : ∀ n, (drawRounds C Holds next ε n).Post = Holds 0
  | 0 => rfl
  | k + 1 => drawRounds_post k

/-- **The verifier's checks in `n` draws**: on the challenges `c`, none; the output claims are
those after the draws, and the committed data is kept. -/
theorem eval_drawRounds : ∀ n (x : State n) (d : O.Data) (c : Fin n → C),
    ((drawRounds C Holds next ε n).script x).eval d (drawRoundsTranscript C Holds next ε n c) =
      ([], runRounds next n x c, d)
  | 0, _, _, _ => rfl
  | k + 1, x, d, c => by
    erw [Stage.eval_seq]
    erw [show ((drawMapStage C (next k) (Holds (k + 1)) (Holds k) ε).script x).eval d
      ⟨c 0, ⟨⟩⟩ = ([], next k x (c 0), d) from rfl]
    dsimp only
    erw [eval_drawRounds k]
    rfl

end Rounds

/-! ## The halving of the columns -/

/-- **One round of the fold**: the lower half of the `2^{n+1}` values `v` becomes
`(1 + x) · v_i + x · v_{i + 2^n}`, which binds the highest index bit to `x`.
`crates/binary-jolt-verifier/src/verifier/sheet_fold.rs:44-52` -/
def halve {n : ℕ} (x : F128) (v : Fin (2 ^ (n + 1)) → F128) (i : Fin (2 ^ n)) : F128 :=
  (1 + x) * v ⟨i, by have := i.isLt; rw [pow_succ]; omega⟩ +
    x * v ⟨i + 2 ^ n, by have := i.isLt; rw [pow_succ]; omega⟩

/-- **All rounds of the fold**, in the order of drawing: `π_0` halves the `2^{8+s}` columns, and
each later challenge halves the result, down to 256 columns.
`crates/binary-jolt-verifier/src/verifier/sheet_fold.rs:40-53` -/
def foldColumns : ∀ {s : ℕ}, (Fin s → F128) → (Fin (2 ^ (8 + s)) → F128) → Fin (2 ^ 8) → F128
  | 0, _, v => v
  | s + 1, π, v => foldColumns (Fin.tail π) (halve (n := 8 + s) (π 0) v)

/-! ## The claims of the fold -/

variable {L : StageLayout} {O : OracleBundle} (view : TableView L O)

/-- `2^{8+s} = W_T`: the columns of the trace are the vertices of a cube of `8 + s` variables. -/
theorem sheetCube_card : 2 ^ (8 + view.logTraceSheets) = view.traceColumns := by
  rw [pow_add]
  rfl

/-- **The input of the fold**, from `reduce.cycles`: the final cycle point `r₆` and the claimed
trace column values `C`. -/
structure SheetFoldInput where
  /-- The final cycle point `r₆`. -/
  point : Fin L.logT → F128
  /-- The claimed values `C_y` of the `W_T` trace columns at `r₆`. -/
  columns : Fin view.traceColumns → F128

/-- **The claims between two rounds**, with `2^{8+k}` columns left: the cycle point, the sheet
point (round `j` sets coordinate `j`, so after round `k` the coordinates `k, …, s - 1` are bound),
and the folded column values. -/
structure SheetFoldState (L : StageLayout) (k : ℕ) where
  /-- The cycle point `r₆`. -/
  cyclePoint : Fin L.logT → F128
  /-- The sheet point; coordinate `j` is the challenge that bound sheet bit `j`. -/
  sheetPoint : ℕ → F128
  /-- The folded column values. -/
  columns : Fin (2 ^ (8 + k)) → F128

variable {view} in
/-- The state before the first round: the trace columns, with no sheet bit bound. -/
def SheetFoldInput.start (x : SheetFoldInput view) : SheetFoldState L view.logTraceSheets :=
  ⟨x.point, fun _ => 0, fun i => x.columns (Fin.cast (sheetCube_card view) i)⟩

/-- **Round `k` of the fold** on the claims with `2^{8+k+1}` columns: it binds sheet bit `k` to
the challenge `π` and halves the columns. -/
def foldStep (k : ℕ) (x : SheetFoldState L (k + 1)) (π : F128) : SheetFoldState L k :=
  ⟨x.cyclePoint, Function.update x.sheetPoint k π, halve (n := 8 + k) π x.columns⟩

/-- The true value of trace column `n` at the cycle point `r`, `Trace(r, n)`, and zero past the
last trace column. -/
def traceAt (r : Fin L.logT → F128) (d : O.Data) (n : ℕ) : F128 :=
  if h : n < view.traceColumns then columnValuesAt view r d ⟨n, h⟩ else 0

/-- **The true value of a folded column**: with `2^{8+k}` columns left and the `m` sheet bits
`k, …, k + m - 1` bound to `p_k, …, p_{k+m-1}`, column `i` is
`∑_v eq(p_{k:k+m}, v) T(i + 2^{8+k} v)`. -/
def foldedAt (m k : ℕ) (p : ℕ → F128) (T : ℕ → F128) (i : Fin (2 ^ (8 + k))) : F128 :=
  mleAt (fun j : Fin m => p (k + j)) fun v => T (i + 2 ^ (8 + k) * v)

/-- **The claims of the fold with `2^{8+k}` columns left**: each column is its true folded value
at the bound sheet bits `k, …, s - 1`. -/
def SheetFoldHolds (k : ℕ) (x : SheetFoldState L k) (d : O.Data) : Prop :=
  ∀ i, x.columns i =
    foldedAt (view.logTraceSheets - k) k x.sheetPoint (traceAt view x.cyclePoint d) i

/-- Bit column `i` of sheet `v`: trace column `i + 256 v`. -/
def packedColumn (i : Fin 256) (v : Fin (2 ^ view.logTraceSheets)) : Fin view.traceColumns :=
  ⟨i + 256 * v, by
    have hi := i.isLt
    have hv := v.isLt
    show _ < 256 * 2 ^ view.logTraceSheets
    omega⟩

/-- **The packed trace rows at a row point.** Row `j + 2^{log T} v` of the packed table is sheet
`v` of cycle `j`, so its 256 entries are the trace columns `i + 256 v`. At a row point `u` of
`log T + s` coordinates, cycle bits first and both low first, bit column `i` is
`∑_{j, v} eq(u, (j, v)) Trace(j, i + 256 v)`.
`crates/binary-jolt-verifier/src/commitment.rs:260-269` (`BitsOpening`) -/
def foldedTrueColumns (row : Fin (L.logT + view.logTraceSheets) → F128) (d : O.Data)
    (i : Fin 256) : F128 :=
  mleAt row fun j => view.traceRow d (Tables.slice j 0 L.logT)
    (packedColumn view i (Tables.slice j L.logT view.logTraceSheets))

/-- **The row point** after the fold: the cycle point, then the sheet bits, low first.
`crates/binary-jolt-verifier/src/verifier/sheet_fold.rs:54-59` -/
def sheetRowPoint (x : SheetFoldState L 0) :
    Fin (L.logT + view.logTraceSheets) → F128 :=
  Fin.append x.cyclePoint fun j => x.sheetPoint j

/-- **The claims before the fold**: `C_y = Trace(r₆, y)` for every trace column `y`. -/
def SheetFoldPre (x : SheetFoldInput view) (d : O.Data) : Prop :=
  ∀ y, x.columns y = columnValuesAt view x.point d y

/-- **The claims after the fold**: each of the 256 columns is the packed trace rows at the row
point. -/
def SheetFoldPost (x : SheetFoldState L 0) (d : O.Data) : Prop :=
  ∀ i : Fin 256, x.columns i = foldedTrueColumns view (sheetRowPoint view x) d i

/-! ## The stage -/

/-- **Round `k` of the sheet fold**, the draw of `π_{s-1-k}`: the verifier draws `π`, binds
sheet bit `k` to it and halves the `2^{8+k+1}` columns to `2^{8+k}` (`foldStep`). From false
claims a uniform `π` makes the halved claims true with probability at most `1 / |F|`.
`crates/binary-jolt-verifier/src/verifier/sheet_fold.rs:41-52` -/
def sheetFoldRound (k : ℕ) :
    Stage O (SheetFoldState L (k + 1)) (SheetFoldState L k) :=
  drawMapStage F128 (foldStep k) (SheetFoldHolds view (k + 1)) (SheetFoldHolds view k)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **`k + 1` rounds of the fold are one round, then `k` rounds**, by definition. -/
theorem drawRounds_succ_eq_sheetFoldRound (k : ℕ) :
    drawRounds F128 (SheetFoldHolds view) foldStep (Fintype.card F128 : ℝ≥0∞)⁻¹ (k + 1) =
      (sheetFoldRound view k).seq
        (drawRounds F128 (SheetFoldHolds view) foldStep (Fintype.card F128 : ℝ≥0∞)⁻¹ k) id :=
  rfl

/-- **The sheet fold.**

1. For `j = 0, …, s - 1`, the verifier draws `π_j`, binds sheet bit `s - 1 - j` to it and halves
   the columns.
2. It outputs the row point `r₆ ‖ (π_{s-1}, …, π_0)` and the 256 folded columns.

Input claims: `SheetFoldHolds view s`. At the start state `x.start` they say `C_y = Trace(r₆, y)`
for every trace column `y` (`SheetFoldPre`, by `sheetFoldHolds_start`). Output claims:
`SheetFoldHolds view 0`, which say that each of the 256 columns is the packed trace rows at the
row point `r₆ ‖ rev π` (`SheetFoldPost`, by `sheetFoldHolds_zero`).

The prover sends nothing and the verifier checks nothing. Each draw charges `1 / |F|`: from false
claims, a halving with a uniform `π` makes them true with probability at most `1 / |F|`.
`crates/binary-jolt-verifier/src/verifier/sheet_fold.rs:28-62` -/
def sheetFoldStage :
    Stage O (SheetFoldState L view.logTraceSheets) (SheetFoldState L 0) :=
  drawRounds F128 (SheetFoldHolds view) foldStep (Fintype.card F128 : ℝ≥0∞)⁻¹ view.logTraceSheets

/-- **The transcript of the sheet fold**: the challenges `π_0, …, π_{s-1}` in the order of
drawing. -/
def sheetFoldTranscript (π : Fin view.logTraceSheets → F128) :
    OracleTranscript (sheetFoldStage view).spec :=
  drawRoundsTranscript F128 (SheetFoldHolds view) foldStep _ _ π

/-! ## The verifier's checks -/

/-- The sheet point after the draws `π_0, …, π_{n-1}`: coordinate `j < n` is `π_{n-1-j}`, and
the coordinates from `n` on are those of `rest`. -/
def reversedPoint {n : ℕ} (π : Fin n → F128) (rest : ℕ → F128) (j : ℕ) : F128 :=
  if h : j < n then π (Fin.rev ⟨j, h⟩) else rest j

/-- Binding `π_0` at coordinate `k` and then reading `Fin.tail π` in reverse gives the same sheet
point as reading all of `π` in reverse. -/
private theorem reversedPoint_succ {k : ℕ} (π : Fin (k + 1) → F128) (rest : ℕ → F128) :
    reversedPoint (Fin.tail π) (Function.update rest k (π 0)) = reversedPoint π rest := by
  funext j
  simp only [reversedPoint]
  by_cases hj : j < k
  · rw [dite_eq_left hj, dite_eq_left (by omega), Fin.tail]
    congr 1
    ext
    simp only [Fin.val_succ, Fin.val_rev]
    omega
  · rw [dite_eq_right hj]
    by_cases hk : j = k
    · subst hk
      rw [Function.update_self, dite_eq_left (by omega)]
      congr 1
      ext
      simp only [Fin.val_rev, Fin.val_zero]
      omega
    · rw [Function.update_of_ne hk, dite_eq_right (by omega)]

/-- **The claims after the rounds**: the cycle point is kept, the sheet point is the reversed
challenges, and the columns are folded in the order of drawing. -/
theorem runRounds_foldStep : ∀ n (x : SheetFoldState L n) (π : Fin n → F128),
    runRounds foldStep n x π =
      ⟨x.cyclePoint, reversedPoint π x.sheetPoint, foldColumns π x.columns⟩
  | 0, x, π => by
    show x = _
    congr
  | k + 1, x, π => by
    rw [runRounds, runRounds_foldStep k]
    simp only [foldStep, reversedPoint_succ]
    rfl

/-- **The row point is `r₆ ‖ rev π`**: the cycle point, then the challenges in reverse order of
drawing. -/
theorem sheetRowPoint_runRounds (x : SheetFoldState L view.logTraceSheets)
    (π : Fin view.logTraceSheets → F128) :
    sheetRowPoint view (runRounds foldStep _ x π) = Fin.append x.cyclePoint (π ∘ Fin.rev) := by
  rw [runRounds_foldStep, sheetRowPoint]
  congr
  funext j
  simp only [reversedPoint, dite_eq_left j.isLt, Function.comp_apply]

/-- **The verifier's checks in the sheet fold**: on the challenges `π_0, …, π_{s-1}`, none. The
output claims are the cycle point `r₆`, the sheet point whose coordinates below `s` give the row
point `r₆ ‖ rev π` (`sheetRowPoint_runRounds`), and the columns `foldColumns π C`; the committed
data is kept. -/
theorem eval_sheetFold (x : SheetFoldState L view.logTraceSheets) (d : O.Data)
    (π : Fin view.logTraceSheets → F128) :
    ((sheetFoldStage view).script x).eval d (sheetFoldTranscript view π) =
      ([], ⟨x.cyclePoint, reversedPoint π x.sheetPoint, foldColumns π x.columns⟩, d) := by
  exact (eval_drawRounds F128 (SheetFoldHolds view) foldStep _ _ x d π).trans
    (by rw [runRounds_foldStep])

end BinaryJoltQed.Piop.Stages
