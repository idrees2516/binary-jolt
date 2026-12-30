import BinaryJoltQed.Piop.Stages.ColFold
import BinaryJoltQed.Piop.Stages.Cycles.Reduce

/-!
# The column opening `open.columns`

`reduce.cycles` ends with the claims `CycleOutputClaims` about the committed table: the trace
column values `C` at the final cycle point `r₆` are `C_y = Trace(r₆, y)`, and, when the family
member defers (`familyDeferred`), the residual `ρ` of its endpoint is
`β_F ∑_i γ_{F,i} ∑_z ω̂_i(r₆, z) Cells(r₆, z)`, where `z` ranges over all `W_C` committed
columns (the `256` columns of each of the `P_C = 2^{log P_C}` committed sheets, growth sheets
included) and `ω̂_i(r₆, z) = ∑_j eq(r₆, j) ω_i(j, z)`. The column opening closes these claims
against the committed table, which the verifier reads through two ideal oracles that stand for
the opening of the trace commitment (`TraceOracle`).

The public shape selects one of two blocks (`columnOpeningStage`), as Rust selects it from the
presence of the deferred member
(`crates/binary-jolt-verifier/src/verifier/openings.rs::finish_stages`, lines 145-169).

**Without a deferred family** the verifier folds the sheets of `C`, draws the column point and
checks the resulting trace claim against the oracle of the packed rows (`BitsClaimOracle`). The
block `directOpening` is

```
protocol
  input x
  run y ← fun _ => (endpointAbsent view shape).script x
  run u, oracles o ← fun _ => (bitsOpeningStage view oracle).script y
  output u, oracles o
```

and the block `bitsOpening` of `bitsOpeningStage` is

```
protocol
  input y
  run c ← fun _ => (bitsFoldStage view).script y
  run u, oracles o ← fun _ => (bitsClaimCheck view oracle).script c
  output u, oracles o
```

* `x` is the output of `reduce.cycles`: `r₆`, `C` and the optional family endpoint.
* The first `run` checks that the endpoint is absent and starts the sheet fold from `r₆` and `C`
  (`sheetFoldStart`).
* `bitsFoldStage` (`ColFold.lean`) draws `π_0, …, π_{s-1}`, where `s = log P_T` is the number of
  sheet bits of the trace, and folds `C` to the 256 columns of one packed row at the row point
  `r₆ ‖ rev π`. It then draws `ρ_col = (ρ_0, …, ρ_7)` and outputs the trace claim `BitsClaim`:
  the row point, `ρ_col` and the 128 partials at its last coordinate `ρ_7`.
* `bitsClaimCheck` queries the oracle at the row point and `ρ_7` and checks that its 128 answers
  are the claimed partials. Nothing is sent.

**With a deferred family** the verifier cannot evaluate the family's weights against the growth
sheets from `C`, so it reduces both claims by a quadratic Sum-check over the column and sheet
variables (`openingRounds`) to one query of the oracle of the committed table (`ColumnOracle`).
A query at a point `u` of the `log W_C` column and sheet variables and a cycle point `r` answers
the multilinear extension of the committed cells, `A_r(u) = ∑_z eq(u, z) Cells(r, z)`. The block
`deferredOpening` is

```
protocol
  input x
  run cols ← fun _ => (endpointPresent view shape).script x
  run mixed ← fun _ => (mixDraw view shape).script cols
  run claim ← fun _ => (columnBatch view shape).stage.script mixed
  run u, oracles o ← fun _ => (openingCheck view oracle 1).script claim
  output u, oracles o
```

* The first `run` checks that the endpoint is present and outputs `r₆`, `C` and the endpoint.
* The second `run` draws one coefficient `δ_y` per trace column; the mixed claim is
  `h = ρ + ∑_y δ_y C_y` (`mixedClaim`).
* The third `run` draws the scale `α` and runs the `log W_C` rounds of degree two from `α · h`,
  column variables before sheet variables, low first. In each round the prover sends the round
  polynomial and the verifier draws a challenge; the challenges are the point `q`, and the last
  target is the final value `v'`. The summand is `α · Ψ(z) · A_{r₆}(z)` with the column weight
  `Ψ(z) = β_F ∑_i γ_{F,i} ω̂_i(r₆, z) + δ_z`, where `δ_z = δ_y` when `z` is trace column `y` and
  `0` otherwise (`psiWeight`). The prover then sends the value `a` that it claims for
  `A_{r₆}(q)`, and the verifier checks `v' = α · Ψ̃(q) · a`, with `Ψ̃` the multilinear extension
  of `Ψ` (`columnBatch`).
* The fourth `run` queries the oracle at `(q, r₆)` and checks the answer against `a`.

## Main definitions

* `openingRounds`, `openingColumn`, `openingTable`: the column and sheet variables, the committed
  column at a vertex of their cube, and the committed values at a cycle point on that cube.
* `ColumnOracle`, `ColumnOracle.valueAt`: the oracle of the committed table and its query.
* `ColumnClaims`, `openingCheck`: claimed values of the committed table at points, and the stage
  that checks them against the oracle.
* `checkStage`: a stage that makes one check and passes its input on.
* `BitsClaimOracle`, `BitsClaimOracle.partialsAt`, `bitsClaimCheck`: the oracle of the packed
  trace rows, its query, and the stage that checks a trace claim against it.
* `TraceOracle`: the two oracles of the trace commitment, one per case.
* `sheetFoldStart`, `endpointAbsent`, `bitsOpeningStage`, `bitsOpening`, `directOpeningStage`,
  `directOpening`: the opening without a deferred family.
* `DeferredColumns`, `zeroEndpoint`, `deferredColumns`, `endpointPresent`, `mixedClaim`,
  `mixedTrueValue`, `MixedClaimHolds`, `mixDraw`, `psiWeight`, `psiTable`, `openingSummand`,
  `columnBatch`, `deferredOpeningSpec`, `deferredOpening`, `deferredOpeningStage`: the opening
  with a deferred family. `deferredColumns` reads the claims of the deferred family off the
  output of `reduce.cycles`, with the endpoint `zeroEndpoint` when it is absent, and
  `deferredOpeningSpec` lists the messages and challenges of the block.
* `columnOpeningStage`: the opening selected by the shape.
* `directOpeningTranscript`, `deferredOpeningTranscript`, `columnOpeningTranscript`: the
  transcripts of the three.

## Main statements

* `openingRounds_card`: the column cube has one vertex per committed column.
* `directOpening_eq_script`, `bitsOpening_eq_script`: the block of the direct opening and the
  block of the opening of the trace claim are the scripts of their stages, each a `Stage.seq`.
* `deferredOpening_eq_bind`: the block of the opening with a deferred family runs each of its
  four stages on the output of the one before and ends with the output line.
  `deferredOpening_eq_script` holds by the definition of `deferredOpeningStage`.
* `eval_openingCheck`, `eval_bitsClaimCheck`, `eval_checkStage`: the checks of the two oracle
  checks and of a one-check stage.
* `eval_directOpening`, `eval_deferredOpening`, `eval_columnOpeningStage`: the verifier's checks
  on a full transcript, in transcript order.

`OpeningsCert.lean` proves the certificate and the error bound.

## Implementation notes

The direct opening is built as `Stage.seq` of `endpointAbsent` and `bitsOpeningStage`, itself a
`Stage.seq`, and its block is proved equal to it, so its certificate is `Stage.Cert.seq`. The
deferred opening is built from its block, as `sumcheckThenCyclesStage` is: three nested
`Stage.seq` would not be `rfl`-equal to the four-line block, because each `Stage.seq` adds its
own output line, so `deferredOpening_eq_bind` expands the block instead and `eval_fourRuns`
gives its checks.

The two oracles stand for the opening of the trace commitment. The compiler that replaces them
by the WHIR commitment and its opening proof is outside this model. In particular:

* Without a deferred family, the model runs every draw Rust makes up to the trace claim: the
  sheet challenges `π` and `ρ_col` (`crates/binary-jolt-verifier/src/verifier/openings.rs:155-168`).
  The WHIR opening then checks the 128 partials against the committed table at a row point of
  `log_rows` coordinates (`openings.rs:169-197`), where `log_rows = log T + log P_C` when a
  family is present and `log T + log P_T` otherwise
  (`crates/binary-jolt-verifier/src/verifier/commitments.rs:28-32`). `BitsClaimOracle` answers
  the partials of the packed trace rows at the `log T + log P_T` coordinates of the fold
  (`crates/binary-jolt-verifier/src/verifier/sheet_fold.rs:40`). Without growth sheets
  (`log P_T = log P_C`) the packed trace rows are the packed committed rows
  (`foldedTrueColumns_eq_committed`, used by `BitsClaimOracle.ofCommitted`). With growth sheets
  the hosted member, when present, defers its columns, so Rust takes the other branch
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:175-178`); with another
  family present a row point of the fold fails the length check of the opening
  (`crates/binary-jolt-verifier/src/whir/bridge.rs:24`;
  `crates/binary-jolt-verifier/src/commitment.rs::BitsClaim::validate_geometry`, lines
  279-290). Either way the model accepts every run that Rust accepts.
* With a deferred family, Rust's prover sends the column partials after the rounds and the
  verifier computes `A_{r₆}(q)` from them
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs:303-314`, which call
  `bits_at_in`); the WHIR opening then proves the partials. Here the prover sends the value `a`
  itself, and the oracle query checks it.
* The verifier here computes `Ψ̃(q)` as the multilinear extension of the Boolean weights `Ψ`.
  Rust computes it at `crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs:311-313`:
  `ColumnEquality::new` forms the equality tables of `q`, `FamilyMember::evaluate_column_weights`
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:229-238`) evaluates
  the family terminal with `TerminalOutput::Growth` on them, and
  `ColumnEquality::psi`
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs:246-248`) adds `β_F` times
  that value to the `δ` part. It also multiplies by `zero_bits`
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs:226`), which is 1 here:
  `ColumnEquality::new` gets `W_C = 256 · P_C` valid columns
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:160-163`), so `q` has
  no coordinates above the highest column index. The
  step that is not proved here is that `evaluate_column_weights(r₆, eq-tables of q)` equals
  `∑_i γ_{F,i} ∑_z eq(q, z) ω̂_i(r₆, z)`. (`columns.rs::psi_at`, lines 176-208, computes the
  formula used here from the Boolean weights, but only tests call it.)
* `CycleOutput` carries the endpoint as an option, and the verifier checks that it is present
  exactly when the family defers. Rust has no separate check: its endpoint exists exactly when
  the deferred member does (`crates/binary-jolt-verifier/src/verifier/openings.rs:145`), and
  `columns.rs::verify_stream` rejects a member that does not defer its columns
  (`columns.rs:283-285`) and a cycle point or column vector of the wrong length
  (`columns.rs:286-290`). Here the types fix the lengths.
* Rust's `open` stage (`crates/binary-jolt-verifier/src/verifier/openings.rs::open`,
  lines 250-324) also puts the static faces of `memory.bytecode` and of the memory image into the
  same opening request (line 250, `request` at lines 344-357), and then runs the auxiliary
  opening (lines 274-297) and the advice opening (lines 298-324). This stage models only the
  trace columns.

## References

* `crates/binary-jolt-verifier/src/verifier/openings.rs::finish_stages` (lines 145-169).
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::verify_stream`
  (lines 271-323).
-/
noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {L : StageLayout} {O : OracleBundle} (view : TableView L O)
  (shape : CycleBatchShape L)

/-! ## The oracle of the committed table -/

/-- `log W_C = 8 + log P_C`, the column variables within a sheet and then the sheet variables,
low first: the number of rounds of the column Sum-check.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::round_count` (lines 35-37) -/
abbrev openingRounds : ℕ := 8 + view.logCommittedSheets

/-- The column cube has one vertex per committed column. -/
theorem openingRounds_card : 2 ^ openingRounds view = 256 * 2 ^ view.logCommittedSheets := by
  show 2 ^ (8 + view.logCommittedSheets) = _
  rw [pow_add]
  rfl

/-- The committed column at a vertex of the column cube: its low eight bits select the column in
its sheet, the others the sheet. -/
def openingColumn (v : Fin (2 ^ openingRounds view)) : Fin (256 * 2 ^ view.logCommittedSheets) :=
  Fin.cast (openingRounds_card view) v

/-- **The committed values at the cycle point `r`** on the column cube:
`A_r(z) = Cells(r, z) = ∑_j eq(r, j) Cells(j, z)`. -/
def openingTable (r : Fin L.logT → F128) (d : O.Data) :
    Fin (2 ^ openingRounds view) → F128 :=
  fun v => committedValuesAt view r d (openingColumn view v)

/-- **The oracle of the committed table.** A query at a point `u` of the column and sheet
variables and a cycle point `r` answers `A_r(u) = ∑_z eq(u, z) Cells(r, z)`, the multilinear
extension of the committed cells, first in the cycle variables and then in the column variables.
The bundle may hold other oracles, so the query selects the trace table. The oracle stands for
the opening of the trace commitment; the WHIR opening that replaces it is outside the model.
The opening with a deferred family queries it; the direct opening queries `BitsClaimOracle`.
`crates/binary-jolt-verifier/src/verifier/openings.rs::open` (lines 261-268) -/
structure ColumnOracle where
  /-- The query at a column point and a cycle point. -/
  query : (Fin (openingRounds view) → F128) → (Fin L.logT → F128) → O.Query
  /-- How the verifier reads `A_r(u)` from the oracle's answer to the query. -/
  read : ∀ q, O.spec q → F128
  /-- The answer is the multilinear extension of the committed cells. -/
  agrees : ∀ d u r, read (query u r) (O.answer d (query u r)) = mleAt u (openingTable view r d)

variable {view} in
/-- The verifier's query to the oracle through the handle `table`, at the column point `u` and
the cycle point `r`. -/
def ColumnOracle.valueAt (oracle : ColumnOracle view) {scope : Choreo.OracleScope}
    (table : OracleMap scope.bundle O) (u : Fin (openingRounds view) → F128)
    (r : Fin L.logT → F128) : Choreo.VerifierComp scope F128 :=
  .queryThen (o := ⟨O.Data, O.toInterface⟩) table (oracle.query u r) fun answer =>
    .pure (oracle.read (oracle.query u r) answer)

/-- **Claims about the committed table at `k` points**: at the cycle point `r` and the column
points `u_i`, the claimed values `a_i`. -/
structure ColumnClaims (k : ℕ) where
  /-- The cycle point `r`. -/
  cyclePoint : Fin L.logT → F128
  /-- The column points `u_i`. -/
  points : Fin k → Fin (openingRounds view) → F128
  /-- The claimed values `a_i`. -/
  values : Fin k → F128

variable {view} in
/-- The claims hold of the committed data `d`: `a_i = A_r(u_i)` for every `i`. -/
def ColumnClaims.Holds {k : ℕ} (c : ColumnClaims view k) (d : O.Data) : Prop :=
  ∀ i, c.values i = mleAt (c.points i) (openingTable view c.cyclePoint d)

/-- **The check against the oracle**: the verifier queries the oracle at each point `(u_i, r)`
and checks that every answer is the claimed value `a_i`. It draws nothing, and the claims after
it say nothing (`True`): a false claim fails the check. -/
def openingCheck (oracle : ColumnOracle view) (k : ℕ) : Stage O (ColumnClaims view k) Unit where
  spec := OracleProtocolSpec.done
  script :=
    protocol
      input c, oracles table
      verifier runs answers := Choreo.VerifierComp.ofFn k (β := fun _ => F128)
        fun i => oracle.valueAt table (c.points i) c.cyclePoint
      verifier checks "column openings" : ∀ i, answers i = c.values i
      output (), oracles table
  Pre := ColumnClaims.Holds
  Post _ _ := True
  err _ := 0
  errBound := 0

/-- **A stage of one check.** The verifier checks `test x` under the name `name` and outputs
`next x`; it draws nothing and keeps the committed data. The caller supplies the input claims
`Pre` and the output claims `Post`, and `checkStage_cert` asks for the two implications between
them. -/
def checkStage {In Out : Type} (name : String) (test : In → Bool) (next : In → Out)
    (Pre : In → O.Data → Prop) (Post : Out → O.Data → Prop) : Stage O In Out where
  spec := OracleProtocolSpec.done
  script x := checkThenOutput name (test x) (next x)
  Pre := Pre
  Post := Post
  err _ := 0
  errBound := 0

/-! ## The oracle of the packed trace rows -/

/-- **The oracle of the packed trace rows**, which the WHIR opening of the trace commitment
stands for on the direct path. A query at a row point `u` of `log T + s` coordinates, cycle bits
first, and a coordinate `h` answers the 128 partials `t_i + h (t_i + t_{128+i})` of the 256 packed
columns `t_i = ∑_{j, v} eq(u, (j, v)) Trace(j, i + 256 v)` (`foldedTrueColumns`), where
`s = log P_T` is the number of sheet bits of the trace. The trace claim that Rust's opening
derives from the 256 folded columns (`BitsOpening::claim`,
`crates/binary-jolt-verifier/src/commitment.rs:296-318`) carries the same data: the row point,
the last column coordinate and the 128 partials (`commitment.rs:270-276`), which
`S::verify_trace_stream` checks (`crates/binary-jolt-verifier/src/verifier/openings.rs:263-270`).
The answers are those of the packed trace rows, not of the packed committed rows that the WHIR
opening authenticates. Without growth sheets the two agree, and `BitsClaimOracle.ofCommitted`
(`OpeningsCert.lean`) builds this oracle from an oracle of the packed committed rows
(`CommittedBitsOracle`). -/
structure BitsClaimOracle where
  /-- The query at a row point and a column coordinate. -/
  query : (Fin (L.logT + view.logTraceSheets) → F128) → F128 → O.Query
  /-- How the verifier reads the 128 partials from the oracle's answer to the query. -/
  read : ∀ q, O.spec q → Fin 128 → F128
  /-- The answer is the partials of the packed trace rows. -/
  agrees : ∀ d u h i, read (query u h) (O.answer d (query u h)) i =
    columnPartials (foldedTrueColumns view u d) h i

variable {view} in
/-- The verifier's query to the oracle of the packed trace rows through the handle `table`, at
the row point `u` and the column coordinate `h`. -/
def BitsClaimOracle.partialsAt (oracle : BitsClaimOracle view) {scope : Choreo.OracleScope}
    (table : OracleMap scope.bundle O) (u : Fin (L.logT + view.logTraceSheets) → F128)
    (h : F128) : Choreo.VerifierComp scope (Fin 128 → F128) :=
  .queryThen (o := ⟨O.Data, O.toInterface⟩) table (oracle.query u h) fun answer =>
    .pure (oracle.read (oracle.query u h) answer)

/-- **The check of the trace claim**: the verifier queries the oracle of the packed trace rows
at the row point `u` and `ρ_7` and checks that the 128 answers are the claimed partials `s_i`.
It draws nothing, and the claims after it say nothing (`True`): a false trace claim fails the
check. Input claims: `BitsClaim.Holds`. Output claims: none. -/
def bitsClaimCheck (oracle : BitsClaimOracle view) : Stage O (BitsClaim view) Unit where
  spec := OracleProtocolSpec.done
  script :=
    protocol
      input c, oracles table
      verifier runs answers := oracle.partialsAt table c.rowPoint (c.columnPoint 7)
      verifier checks "trace opening" : ∀ i, answers i = c.partials i
      output (), oracles table
  Pre := BitsClaim.Holds
  Post _ _ := True
  err _ := 0
  errBound := 0

/-- **The oracles of the trace commitment**: the oracle of the committed table, which the
opening with a deferred family queries, and the oracle of the packed trace rows, which the
direct opening queries. The two paths open the trace commitment at different kinds of point, so
the model has one oracle per path. On each path Rust opens the commitment once
(`crates/binary-jolt-verifier/src/verifier/openings.rs:244-272`), and the oracle of that path
stands for that opening. -/
structure TraceOracle where
  /-- The oracle of the committed table. -/
  columns : ColumnOracle view
  /-- The oracle of the packed trace rows. -/
  bits : BitsClaimOracle view

/-! ## Without a deferred family -/

/-- The state before the sheet fold: the cycle point `r₆` and the trace column values `C`, with
no sheet bit bound. -/
def sheetFoldStart (x : CycleOutput view shape) : SheetFoldState L view.logTraceSheets :=
  SheetFoldInput.start (view := view) ⟨x.point, x.columns⟩

/-- **The check that no family endpoint is present**, from the output claims of `reduce.cycles`
to the claims of the sheet fold before its first round, `C_y = Trace(r₆, y)`. -/
def endpointAbsent :
    Stage O (CycleOutput view shape) (SheetFoldState L view.logTraceSheets) :=
  checkStage "no family endpoint" (fun x => x.endpoint.isNone) (sheetFoldStart view shape)
    (CycleOutputClaims view shape) (SheetFoldHolds view view.logTraceSheets)

/-- **The opening of the trace claim**: the sheet fold, the draw of the column point and the
check of the trace claim against the oracle of the packed trace rows.

1. For `j = 0, …, s - 1`, with `s = log P_T` the number of sheet bits of the trace, the verifier
   draws `π_j` and halves the columns; the row point is `r₆ ‖ rev π`.
2. It draws `ρ_col = (ρ_0, …, ρ_7)` and computes the 128 partials
   `s_i = c_i + ρ_7 (c_i + c_{128+i})` of the 256 folded columns `c`.
3. It queries the oracle at the row point and `ρ_7` and checks that the answers are the partials
   `s_i`.

Input claims: `SheetFoldHolds view s`. Output claims: none. Its error is `(s + 1) / |F|`.
`crates/binary-jolt-verifier/src/verifier/openings.rs:155-168` (steps 1 and 2) and
`openings.rs:169-197` (step 3) -/
def bitsOpeningStage (oracle : BitsClaimOracle view) :
    Stage O (SheetFoldState L view.logTraceSheets) Unit :=
  (bitsFoldStage view).seq (bitsClaimCheck view oracle) id

/-- **The block of the opening of the trace claim**: the sheet fold and the draw of the column
point, then the check of the trace claim. -/
def bitsOpening (oracle : BitsClaimOracle view) :
    Choreo.OracleScript (SheetFoldState L view.logTraceSheets) O Unit O
      (bitsOpeningStage view oracle).spec Unit Unit :=
  protocol
    input y
    run c ← fun _ => (bitsFoldStage view).script y
    run u, oracles o ← fun _ => (bitsClaimCheck view oracle).script c
    output u, oracles o

/-- **The block is the script of the stage**, by definition: the two differ only in that the
stage passes the trace claim on through `id`. -/
theorem bitsOpening_eq_script (oracle : BitsClaimOracle view) :
    bitsOpening view oracle = (bitsOpeningStage view oracle).script := by
  unfold bitsOpening bitsOpeningStage Stage.seq
  dsimp only [id_eq]

/-- **The opening without a deferred family.**

1. The verifier checks that no family endpoint is present.
2. For `j = 0, …, s - 1`, with `s = log P_T`, it draws the sheet challenge `π_j` and halves the
   column values `C` that `reduce.cycles` sent, down to the 256 columns `c` of one packed row at
   the row point `r₆ ‖ rev π`.
3. It draws the column point `ρ_col = (ρ_0, …, ρ_7)` and checks, against the oracle of the packed
   trace rows at the row point and `ρ_7`, that the 128 partials are
   `c_i + ρ_7 (c_i + c_{128+i})`.

Steps 2 and 3 are `bitsOpeningStage`. Input claims: the output claims of `reduce.cycles`
(`CycleOutputClaims`). Output claims: none. Its error is `(s + 1) / |F|`, one `1 / |F|` per draw
(`directOpeningStage_errBound`).
`crates/binary-jolt-verifier/src/verifier/openings.rs::finish_stages`, lines 155-169, and
`open`, lines 242-270 -/
def directOpeningStage (oracle : BitsClaimOracle view) : Stage O (CycleOutput view shape) Unit :=
  (endpointAbsent view shape).seq (bitsOpeningStage view oracle) id

/-- **The block of the opening without a deferred family**: the check that the endpoint is
absent, then the opening of the trace claim. -/
def directOpening (oracle : BitsClaimOracle view) : Choreo.OracleScript (CycleOutput view shape)
    O Unit O (directOpeningStage view shape oracle).spec Unit Unit :=
  protocol
    input x
    run y ← fun _ => (endpointAbsent view shape).script x
    run u, oracles o ← fun _ => (bitsOpeningStage view oracle).script y
    output u, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem directOpening_eq_script (oracle : BitsClaimOracle view) :
    directOpening view shape oracle = (directOpeningStage view shape oracle).script :=
  rfl

/-! ## With a deferred family -/

/-- **The claims of a deferred family**: the cycle point `r₆`, the trace column values `C` and
the family endpoint. -/
structure DeferredColumns where
  /-- The cycle point `r₆`. -/
  point : Fin L.logT → F128
  /-- The trace column values `C` claimed at `r₆`. -/
  columns : Fin view.traceColumns → F128
  /-- The family endpoint: the tensor claims, `γ_F`, `β_F` and the residual `ρ`. -/
  endpoint : CycleFamilyEndpoint view (familySize shape)

variable {view shape} in
/-- The claims of a deferred family hold of the committed data `d`: `C_y = Trace(r₆, y)` for
every trace column, and `ρ = β_F ∑_i γ_{F,i} ∑_z ω̂_i(r₆, z) Cells(r₆, z)`. -/
def DeferredColumns.Holds (x : DeferredColumns view shape) (d : O.Data) : Prop :=
  (∀ y, x.columns y = columnValuesAt view x.point d y) ∧
    x.endpoint.residual = x.endpoint.weight *
      familyGrowthValue view x.endpoint.claims x.endpoint.gammas x.point d

/-- The endpoint with no tensor weight, read when the endpoint is absent, where the check
`endpointPresent` fails. -/
def zeroEndpoint (count : ℕ) : CycleFamilyEndpoint view count :=
  ⟨fun _ => ⟨fun _ _ => 0, 0⟩, fun _ => 0, 0, 0⟩

/-- The claims of a deferred family from the output claims of `reduce.cycles`. -/
def deferredColumns (x : CycleOutput view shape) : DeferredColumns view shape :=
  ⟨x.point, x.columns, x.endpoint.getD (zeroEndpoint view _)⟩

/-- **The check that the family endpoint is present**, from the output claims of
`reduce.cycles` to the claims of the deferred family. -/
def endpointPresent : Stage O (CycleOutput view shape) (DeferredColumns view shape) :=
  checkStage "family endpoint" (fun x => x.endpoint.isSome) (deferredColumns view shape)
    (CycleOutputClaims view shape) DeferredColumns.Holds

variable {view shape} in
/-- **The mixed claim** `h = ρ + ∑_y δ_y C_y`, which the verifier fixes before it draws `α`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::ColumnMix::draw`
(lines 149-172) -/
def mixedClaim (x : DeferredColumns view shape) (δ : Fin view.traceColumns → F128) : F128 :=
  x.endpoint.residual + ∑ y, δ y * x.columns y

variable {view shape} in
/-- **The true value of the mixed claim**:
`β_F ∑_i γ_{F,i} ∑_z ω̂_i(r₆, z) Cells(r₆, z) + ∑_y δ_y Trace(r₆, y)`. -/
def mixedTrueValue (x : DeferredColumns view shape) (δ : Fin view.traceColumns → F128)
    (d : O.Data) : F128 :=
  x.endpoint.weight * familyGrowthValue view x.endpoint.claims x.endpoint.gammas x.point d +
    ∑ y, δ y * columnValuesAt view x.point d y

/-- The mixed claim holds of the committed data: `h` is its true value. -/
def MixedClaimHolds (y : WithValue (DeferredColumns view shape) (Fin view.traceColumns → F128))
    (d : O.Data) : Prop :=
  mixedClaim y.claims y.value = mixedTrueValue y.claims y.value d

/-- **The draw of `δ`**, one coefficient per trace column, from the claims of the deferred
family to the mixed claim, at error `1 / |F|`. The prover sends nothing and the verifier
checks nothing. -/
def mixDraw : Stage O (DeferredColumns view shape)
    (WithValue (DeferredColumns view shape) (Fin view.traceColumns → F128)) :=
  drawStage (Fin view.traceColumns → F128) DeferredColumns.Holds (MixedClaimHolds view shape)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

variable {view shape} in
/-- **The column weight** `Ψ(z) = β_F ∑_i γ_{F,i} ω̂_i(r₆, z) + δ_z` at the committed column
`z`, where `ω̂_i(r₆, z) = ∑_j eq(r₆, j) ω_i(j, z)`; only a trace column receives a `δ`. The
verifier needs `Ψ̃(q)`, its multilinear extension at the point `q` of the rounds; Rust computes
that value from the equality tables of `q` without forming `Ψ`
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs:311-313`), and that the two
agree is not proved here (module docstring). -/
def psiWeight (x : DeferredColumns view shape) (δ : Fin view.traceColumns → F128)
    (z : Fin (256 * 2 ^ view.logCommittedSheets)) : F128 :=
  x.endpoint.weight * ∑ i, x.endpoint.gammas i *
      mleAt x.point (fun j => (x.endpoint.claims i).weight j z) +
    ∑ y, if view.traceColumn y = z then δ y else 0

variable {view shape} in
/-- The column weight `Ψ` on the column cube. -/
def psiTable (x : DeferredColumns view shape) (δ : Fin view.traceColumns → F128) :
    Fin (2 ^ openingRounds view) → F128 :=
  fun v => psiWeight x δ (openingColumn view v)

variable {view shape} in
/-- **The polynomial of the column Sum-check**, `Ψ(z) · A_{r₆}(z)` on the column cube: the
product of the multilinear extensions of the two tables, of degree two in each variable. -/
def openingSummand (x : DeferredColumns view shape) (δ : Fin view.traceColumns → F128)
    (d : O.Data) : MvPolynomial (Fin (openingRounds view)) F128 :=
  onePartProd [psiTable x δ, openingTable view x.point d]

/-- **The column Sum-check as a one-member batch.** The batching coefficient of the one member
is the scale `α`; the combined claim is `α · h`. The `log W_C` rounds have degree two and
bind the column variables before the sheet variables. In each round the prover sends the round
polynomial and the verifier draws a challenge; the challenges are the point `q` and the last
target is the final value `v'`. The prover then sends the value `a` that it claims for
`A_{r₆}(q)`, and the terminal check is `v' = α · Ψ̃(q) · a`, with `Ψ̃` the multilinear extension
of `Ψ`. The output is the claim `a = A_{r₆}(q)`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::verify_stream`
(lines 301-321) -/
def columnBatch : Batch O (WithValue (DeferredColumns view shape) (Fin view.traceColumns → F128))
    (ColumnClaims view 1) where
  Member := Unit
  rounds := openingRounds view
  window _ := .full
  degree _ := 2
  degree_pos _ := one_le_two
  deferred := none
  Points := Fin (openingRounds view) → F128
  SentOut := F128
  points _ q := q
  claim x _ := mixedClaim x.claims x.value
  term x q a _ := mleAt q (psiTable x.claims x.value) * a
  makeOutput x q _ a _ := ⟨x.claims.point, fun _ => q, fun _ => a⟩
  summand x d _ := openingSummand x.claims x.value d
  honestSent x q d := mleAt q (openingTable view x.claims.point d)
  Pre := MixedClaimHolds view shape
  Post := ColumnClaims.Holds

/-- The messages and challenges of the opening with a deferred family: those of its four
stages in order, then the `output` line. -/
abbrev deferredOpeningSpec (oracle : ColumnOracle view) : OracleProtocolSpec :=
  (endpointPresent view shape).spec.append fun _ => (mixDraw view shape).spec.append fun _ =>
    (columnBatch view shape).stage.spec.append fun _ => (openingCheck view oracle 1).specThenOutput

/-- **The block of the opening with a deferred family**: the check that the endpoint is present,
the draw of `δ`, the column Sum-check, and the check against the oracle at `(q, r₆)`. -/
def deferredOpening (oracle : ColumnOracle view) : Choreo.OracleScript (CycleOutput view shape)
    O Unit O (deferredOpeningSpec view shape oracle) Unit Unit :=
  protocol
    input x
    run cols ← fun _ => (endpointPresent view shape).script x
    run mixed ← fun _ => (mixDraw view shape).script cols
    run claim ← fun _ => (columnBatch view shape).stage.script mixed
    run u, oracles o ← fun _ => (openingCheck view oracle 1).script claim
    output u, oracles o

/-- **The opening with a deferred family**, run by the block `deferredOpening`, from the output
claims of `reduce.cycles` (`CycleOutputClaims`) to nothing pending (`True`).

1. The verifier checks that the family endpoint is present (`endpointPresent`).
2. It draws `δ`, one coefficient per trace column, and forms `h = ρ + ∑_y δ_y C_y` (`mixDraw`).
3. It draws `α` and runs the `log W_C` quadratic rounds from `α · h` over
   `α · Ψ(z) · A_{r₆}(z)`; the prover sends `a`, and the verifier checks
   `v' = α · Ψ̃(q) · a` at the point `q` of the rounds (`columnBatch`).
4. It queries the oracle at `(q, r₆)` and checks the answer against `a` (`openingCheck`).

Each challenge is charged by the stage that draws it.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::verify_stream`
(lines 271-323) -/
def deferredOpeningStage (oracle : ColumnOracle view) : Stage O (CycleOutput view shape) Unit where
  spec := deferredOpeningSpec view shape oracle
  script := deferredOpening view shape oracle
  Pre := CycleOutputClaims view shape
  Post _ _ := True
  err := (endpointPresent view shape).errThen ((mixDraw view shape).errThen
    ((columnBatch view shape).stage.errThen (openingCheck view oracle 1).errThenOutput))
  errBound := (endpointPresent view shape).errBound + ((mixDraw view shape).errBound +
    ((columnBatch view shape).stage.errBound + (openingCheck view oracle 1).errBound))

/-- **The block is the script of the stage**, by the definition of `deferredOpeningStage`. -/
theorem deferredOpening_eq_script (oracle : ColumnOracle view) :
    deferredOpening view shape oracle = (deferredOpeningStage view shape oracle).script :=
  rfl

/-- **The block is the four stages in order, then the output line**, by definition: the presence
check runs on the output `x` of `reduce.cycles`, the draw of `δ` on the claims `cols` of the
deferred family, the column Sum-check on the mixed claim `mixed`, the check against the oracle
on the column claim `claim`, and the output line passes the last output `u` on. -/
theorem deferredOpening_eq_bind (oracle : ColumnOracle view) (x : CycleOutput view shape) :
    deferredOpening view shape oracle x =
      ((endpointPresent view shape).script x).bind fun cols =>
        ((mixDraw view shape).script cols).bind fun mixed =>
          ((columnBatch view shape).stage.script mixed).bind fun claim =>
            ((openingCheck view oracle 1).script claim).bind fun u => outputLine u :=
  rfl

/-- **`open.columns`**, from the output claims of `reduce.cycles` (`CycleOutputClaims`) to
nothing pending. The public shape selects one of two openings (`familyDeferred`), so the prover
cannot choose it.

* **The family does not defer** (`directOpeningStage`; the plain RV64I shape has no family): the
  verifier checks that no family endpoint is present, draws the sheet
  challenges `π_0, …, π_{s-1}` and halves the column values `C` of `reduce.cycles` down to the
  256 columns `c` of one packed row at `r₆ ‖ rev π`, draws `ρ_col = (ρ_0, …, ρ_7)`, and checks
  against the oracle of the packed trace rows that the partials are
  `c_i + ρ_7 (c_i + c_{128+i})`. It queries only `oracle.bits`.
* **A deferred family** (`deferredOpeningStage`): the verifier checks that the family endpoint
  is present, draws `δ` and the scale `α`, runs the column Sum-check from `α (ρ + ∑_y δ_y C_y)`
  to the point `q` and the value `v'`, receives `a`, checks `v' = α · Ψ̃(q) · a`, and checks
  `A_{r₆}(q) = a` against the oracle of the committed table. It queries only `oracle.columns`.

`crates/binary-jolt-verifier/src/verifier/openings.rs::finish_stages` (lines 145-169) -/
def columnOpeningStage (oracle : TraceOracle view) : Stage O (CycleOutput view shape) Unit :=
  if familyDeferred view shape then deferredOpeningStage view shape oracle.columns
  else directOpeningStage view shape oracle.bits

/-! ## The checks -/

/-- **The check against the oracle**: on its one transcript the verifier makes the check
`A_r(u_i) = a_i` for every `i`, outputs nothing and keeps the committed data. -/
theorem eval_openingCheck (oracle : ColumnOracle view) {k : ℕ} (c : ColumnClaims view k)
    (d : O.Data) :
    ((openingCheck view oracle k).script c).eval d ⟨⟩ =
      ([⟨"column openings", decide (∀ i,
        mleAt (c.points i) (openingTable view c.cyclePoint d) = c.values i)⟩], (), d) := by
  simp only [openingCheck, Choreo.withInputOracles, Choreo.eval,
    Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_check,
    Choreo.VerifierComp.eval_monadPure]
  erw [Choreo.VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ (fun _ => rfl)]
  simp only [ColumnOracle.valueAt, Choreo.VerifierComp.eval, List.nil_append, List.append_nil,
    ← oracle.agrees d]
  rfl

/-- **The check of the trace claim**: on its one transcript the verifier checks that each of
the 128 partials of the packed trace rows at the row point and `ρ_7` is the claimed partial,
outputs nothing and keeps the committed data. -/
theorem eval_bitsClaimCheck (oracle : BitsClaimOracle view) (c : BitsClaim view) (d : O.Data) :
    ((bitsClaimCheck view oracle).script c).eval d ⟨⟩ =
      ([⟨"trace opening", decide (∀ i, columnPartials (foldedTrueColumns view c.rowPoint d)
        (c.columnPoint 7) i = c.partials i)⟩], (), d) := by
  simp only [bitsClaimCheck, Choreo.withInputOracles, Choreo.eval,
    Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_check,
    Choreo.VerifierComp.eval_monadPure]
  simp only [BitsClaimOracle.partialsAt, Choreo.VerifierComp.eval, List.nil_append,
    List.append_nil, ← oracle.agrees d]
  exact Prod.ext (List.cons_eq_cons.mpr ⟨congrArg _ (decide_eq_decide.mpr Iff.rfl), rfl⟩) rfl

/-- **The check of a one-check stage**: on its one transcript the verifier makes the check
`test x`, outputs `next x` and keeps the committed data. -/
theorem eval_checkStage {In Out : Type} (name : String) (test : In → Bool) (next : In → Out)
    (Pre : In → O.Data → Prop) (Post : Out → O.Data → Prop) (x : In) (d : O.Data) :
    ((checkStage name test next Pre Post).script x).eval d ⟨⟩ = ([⟨name, test x⟩], next x, d) :=
  rfl

/-- **The transcript of the opening without a deferred family**: the sheet challenges
`π_0, …, π_{s-1}`, then `ρ_col`. -/
def directOpeningTranscript (oracle : BitsClaimOracle view) (π : Fin view.logTraceSheets → F128)
    (ρ : Fin 8 → F128) : OracleTranscript (directOpeningStage view shape oracle).spec :=
  (endpointAbsent view shape).seqTranscript (bitsOpeningStage view oracle) ⟨⟩
    ((bitsFoldStage view).seqTranscript (bitsClaimCheck view oracle) (bitsFoldTranscript view π ρ)
      ⟨⟩)

/-- **The verifier's checks without a deferred family**, on the challenges `π` and `ρ_col`: that
the endpoint is absent, then that the partials at `ρ_7` of the packed trace rows at the row point
`r₆ ‖ rev π` are those of the folded columns `foldColumns π C`, where `C` is read on the sheet
cube (`sheetFoldStart`). It outputs nothing and keeps the committed data. -/
theorem eval_directOpening (oracle : BitsClaimOracle view) (x : CycleOutput view shape)
    (d : O.Data) (π : Fin view.logTraceSheets → F128) (ρ : Fin 8 → F128) :
    (directOpening view shape oracle x).eval d (directOpeningTranscript view shape oracle π ρ) =
      ([⟨"no family endpoint", x.endpoint.isNone⟩,
        ⟨"trace opening", decide (∀ i, columnPartials
          (foldedTrueColumns view (Fin.append x.point (π ∘ Fin.rev)) d) (ρ 7) i =
          columnPartials (foldColumns π (sheetFoldStart view shape x).columns) (ρ 7) i)⟩],
        (), d) := by
  rw [directOpening_eq_script]
  refine (Stage.eval_seq (endpointAbsent view shape) (bitsOpeningStage view oracle) id x d ⟨⟩
    _).trans ?_
  dsimp only
  erw [eval_checkStage, Stage.eval_seq, eval_bitsFold]
  dsimp only
  erw [eval_bitsClaimCheck]
  exact Prod.ext (congrArg (_ :: ·) (List.cons_eq_cons.mpr
    ⟨congrArg _ (decide_eq_decide.mpr Iff.rfl), rfl⟩)) rfl

/-- **The transcript of the opening with a deferred family**, in transcript order: `δ`, the
scale `α`, the rounds of the column Sum-check and the value `a` that the prover sends. -/
def deferredOpeningTranscript (oracle : ColumnOracle view) (δ : Fin view.traceColumns → F128)
    (α : F128) (rounds : OracleTranscript (columnBatch view shape).roundsSpec) (a : F128) :
    OracleTranscript (deferredOpeningSpec view shape oracle) :=
  Generic.Transcript.append _ (fun _ => _) ⟨⟩ (Generic.Transcript.append _ (fun _ => _) ⟨δ, ⟨⟩⟩
    (Generic.Transcript.append _ (fun _ => _)
      ((columnBatch view shape).transcript (fun _ => α) rounds a)
      (Generic.Transcript.append _ (fun _ => _) ⟨⟩ ⟨⟩)))

/-- **The verifier's checks with a deferred family** (steps 1-4 of `deferredOpeningStage`), in
transcript order. On `δ`, `α`, the rounds and `a`, with the claims `y` of the deferred family
(`r₆`, `C` and the endpoint), the mixed claim `h = ρ + ∑_y δ_y C_y`, the decoded rounds from
`α · h`, their point `q` and their final value `v'`, the verifier checks that the endpoint is
present, makes the round checks, then the terminal check `v' = α · Ψ̃(q) · a`, then the check
`A_{r₆}(q) = a` against the oracle. It outputs nothing and keeps the committed data. The round
checks pass on every transcript (`roundChecks_decodeRounds`), so the tests are the presence
check, the terminal check and the oracle check.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::verify_stream`
(lines 271-323) -/
theorem eval_deferredOpening (oracle : ColumnOracle view) (x : CycleOutput view shape)
    (d : O.Data) (δ : Fin view.traceColumns → F128) (α : F128)
    (rounds : OracleTranscript (columnBatch view shape).roundsSpec) (a : F128) :
    (deferredOpening view shape oracle x).eval d
        (deferredOpeningTranscript view shape oracle δ α rounds a) =
      let B := columnBatch view shape
      let y := deferredColumns view shape x
      let h := mixedClaim y δ
      let tr := B.decode (α * h) rounds
      let q := B.point tr
      let v' := B.finalValue (α * h) tr
      ([⟨"family endpoint", x.endpoint.isSome⟩] ++ B.roundChecks (α * h) tr ++
        [⟨"terminal", decide (v' = α * mleAt q (psiTable y δ) * a)⟩,
          ⟨"column openings", decide (mleAt q (openingTable view x.point d) = a)⟩], (), d) := by
  have sumMember (f : (columnBatch view shape).Member → F128) : ∑ m, f m = f () :=
    Fintype.sum_unique (ι := Unit) f
  have deferred : (columnBatch view shape).deferred = none := rfl
  have window : (columnBatch view shape).window () = .full := rfl
  have claim : (columnBatch view shape).claim ⟨deferredColumns view shape x, δ⟩ () =
      mixedClaim (deferredColumns view shape x) δ :=
    rfl
  have points (q : Fin (columnBatch view shape).rounds → F128) :
      (columnBatch view shape).points ⟨deferredColumns view shape x, δ⟩ q = q :=
    rfl
  have term (q : Fin (columnBatch view shape).rounds → F128) :
      (columnBatch view shape).term ⟨deferredColumns view shape x, δ⟩ q a () =
        mleAt q (psiTable (deferredColumns view shape x) δ) * a :=
    rfl
  have output (q : Fin (columnBatch view shape).rounds → F128)
      (β : (columnBatch view shape).Member → F128) (res : Option F128) :
      (columnBatch view shape).makeOutput ⟨deferredColumns view shape x, δ⟩ q β a res =
        ⟨x.point, fun _ => q, fun _ => a⟩ :=
    rfl
  have present : ((endpointPresent view shape).script x).eval d ⟨⟩ =
      ([⟨"family endpoint", x.endpoint.isSome⟩], deferredColumns view shape x, d) :=
    rfl
  have mix : ((mixDraw view shape).script (deferredColumns view shape x)).eval d ⟨δ, ⟨⟩⟩ =
      ([], ⟨deferredColumns view shape x, δ⟩, d) :=
    rfl
  rw [deferredOpening_eq_bind]
  refine (eval_fourRuns present mix (Batch.eval_stage _ _ d (fun _ => α) rounds a)
    (eval_openingCheck view oracle _ d)).trans ?_
  simp only [BatchSpec.combinedClaim, sumMember, deferred, window, MemberWindow.idleScale_full,
    claim, points, term, output, one_mul, ne_eq, not_true_eq_false, false_or, reduceCtorEq,
    ↓reduceIte, mul_assoc, Fin.forall_fin_one, List.nil_append, List.append_assoc, List.cons_append]
  exact Prod.ext (congrArg (_ :: ·) (congrArg (_ ++ ·) (List.cons_eq_cons.mpr
    ⟨congrArg _ (decide_eq_decide.mpr Iff.rfl), List.cons_eq_cons.mpr
      ⟨congrArg _ (decide_eq_decide.mpr Iff.rfl), rfl⟩⟩))) rfl

/-- **The transcript of `open.columns`**: that of the opening with a deferred family when the
family defers, and the sheet challenges `π` and `ρ_col` of the direct opening otherwise. -/
def columnOpeningTranscript (oracle : TraceOracle view) (δ : Fin view.traceColumns → F128)
    (α : F128) (rounds : OracleTranscript (columnBatch view shape).roundsSpec) (a : F128)
    (π : Fin view.logTraceSheets → F128) (ρ : Fin 8 → F128) :
    OracleTranscript (columnOpeningStage view shape oracle).spec :=
  match (motive := ∀ b : Bool, OracleTranscript
      (if b then deferredOpeningStage view shape oracle.columns
        else directOpeningStage view shape oracle.bits).spec) familyDeferred view shape with
  | true => deferredOpeningTranscript view shape oracle.columns δ α rounds a
  | false => directOpeningTranscript view shape oracle.bits π ρ

/-- **The verifier's checks in `open.columns`**: with a deferred family, those of
`eval_deferredOpening`; without one, those of `eval_directOpening`. -/
theorem eval_columnOpeningStage (oracle : TraceOracle view) (x : CycleOutput view shape)
    (d : O.Data) (δ : Fin view.traceColumns → F128) (α : F128)
    (rounds : OracleTranscript (columnBatch view shape).roundsSpec) (a : F128)
    (π : Fin view.logTraceSheets → F128) (ρ : Fin 8 → F128) :
    ((columnOpeningStage view shape oracle).script x).eval d
        (columnOpeningTranscript view shape oracle δ α rounds a π ρ) =
      if familyDeferred view shape then
        (deferredOpening view shape oracle.columns x).eval d
          (deferredOpeningTranscript view shape oracle.columns δ α rounds a)
      else
        (directOpening view shape oracle.bits x).eval d
          (directOpeningTranscript view shape oracle.bits π ρ) := by
  unfold columnOpeningTranscript columnOpeningStage
  cases familyDeferred view shape <;> rfl

end BinaryJoltQed.Piop.Stages
