import BinaryJoltQed.Piop.Stages.ColFold
import BinaryJoltQed.Piop.Stages.Static.Table

/-!
# The face claims of the static table and their openings

In committed mode two stages end with 256 claimed columns of a face of the static table at a
row point: `memory.image` on the image face (`finish`,
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs:245-274`) and `memory.bytecode` on
the bytecode face (`verify`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1107-1127`). After its batch is
accepted, each draws a column point `ρ_col` of eight coordinates (`static_columns`,
`crates/binary-jolt-verifier/src/transcript.rs:169-174`, `challenge_vector(LOG_SHEET_COLUMNS)`,
called at `image/verify.rs:266` and `bytecode/verify.rs:1116-1118`) and records the face claim.
The opening checks the claim against the static commitment
(`crates/binary-jolt-verifier/src/verifier/openings.rs:180-199`, with the face claims gathered
by `request`, `openings.rs:271-284`): it receives the 128 partials
`s_i = c_i + ρ_7 (c_i + c_{128+i})` of the claimed columns (`StaticGeometry::face_slices`,
`crates/binary-jolt-verifier/src/commitment.rs:189-203`, through `slice_claims`,
`crates/binary-jolt-verifier/src/whir/bridge.rs:12-53`). Only `ρ_7` enters the partials.

The draw for one face is the block

```
protocol
  input x, oracles o
  verifier sends challenge ρ : Fin 8 → F128
  output (staticFaceClaimOf x ρ), oracles o
```

and the check for one face is the block

```
protocol
  input c, oracles table
  verifier runs answers := oracle.partialsAt table face c.rowPoint (c.columnPoint 7)
  verifier checks "static opening" : ∀ i, answers i = c.partials i
  output (), oracles table
```

* `x` holds the row point `u` and the 256 claimed columns `x.columns`.
* The draw outputs the face claim `(u, ρ_col, columnPartials x.columns ρ_7)`.
* In the check, `c` is that face claim. The verifier queries the oracle of the face at
  `(u, ρ_7)`, with `u = c.rowPoint` and `ρ_7 = c.columnPoint 7`, and compares the 128 answers
  with the claimed partials `c.partials`.

## Main definitions

* `StaticColumnsClaim`, `StaticColumnsClaim.Holds`: the 256 claimed columns of a face at a row
  point, and their truth.
* `StaticFaceClaim`, `StaticFaceClaim.Holds`: the face claim that the opening checks, and its
  truth.
* `staticFaceClaimOf`, `staticFaceDrawStage`: the draw of the column point as a stage.
* `StaticFaceOracle`, `StaticFaceOracle.partialsAt`: the oracle of the faces of the static table.
* `staticFaceCheckStage`: the check of a face claim against the oracle.

## Main statements

* `staticFaceDraw_eq_script`, `staticFaceCheck_eq_script`: the blocks above are the scripts.
* `eval_staticFaceDraw`: on `ρ_col` the draw checks nothing and outputs the face claim.
* `eval_staticFaceCheck`: on its one transcript the check compares the true partials with the
  claimed ones.

`Static/OpeningsCert.lean` proves the certificates and the error bounds `1 / |F|` and `0`.

## Implementation notes

The oracle stands for the WHIR opening of the static commitment at the embedded point
`[ρ_7, u, 0, …, 0, role]` (`StaticGeometry::embed`,
`crates/binary-jolt-verifier/src/commitment.rs:150-186`). Rust opens the two faces and the trace
jointly; here each face is one query, as the trace claim is one query of `BitsClaimOracle`
(`Piop/Stages/Openings.lean`). The oracle is a projection of the same bundle `O` as the trace
oracle: the static table is read through `staticOf : O.Data → StaticTable shape`, which is
constant when the key is fixed. The claims stop at the 128 partials, which are what the opening
receives.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {O : OracleBundle} {shape : StaticShape}

/-! ## The claims -/

/-- **The claimed columns of a face**: a row point `u` of the face and the 256 values `c_ℓ` that
the prover claims are the face's columns at `u`. `memory.image` and `memory.bytecode` end with
such a claim. `crates/binary-jolt-verifier/src/commitment.rs:335-339` (`FaceClaim`) -/
structure StaticColumnsClaim (shape : StaticShape) (face : StaticFace) where
  /-- The row point `u`. -/
  rowPoint : Fin (shape.rowBits face) → F128
  /-- The claimed columns `c_ℓ`. -/
  columns : Fin 256 → F128

/-- **The claimed columns hold** of the committed data `d` when each `c_ℓ` is column `ℓ` of the
face of `staticOf d` at `u`. -/
def StaticColumnsClaim.Holds (staticOf : O.Data → StaticTable shape) {face : StaticFace}
    (x : StaticColumnsClaim shape face) (d : O.Data) : Prop :=
  ∀ ℓ, x.columns ℓ = staticFaceColumns (staticOf d) face x.rowPoint ℓ

/-- **The face claim** that the opening checks: the row point, the column point `ρ_col` and the
128 partials `s_i`. -/
structure StaticFaceClaim (shape : StaticShape) (face : StaticFace) where
  /-- The row point `u`. -/
  rowPoint : Fin (shape.rowBits face) → F128
  /-- The column point `ρ_col`. -/
  columnPoint : Fin 8 → F128
  /-- The 128 partials `s_i`. -/
  partials : Fin 128 → F128

/-- **The face claim holds** of the committed data `d` when each partial is the partial at `ρ_7`
of the face's true columns at the row point. -/
def StaticFaceClaim.Holds (staticOf : O.Data → StaticTable shape) {face : StaticFace}
    (c : StaticFaceClaim shape face) (d : O.Data) : Prop :=
  ∀ i, c.partials i =
    columnPartials (staticFaceColumns (staticOf d) face c.rowPoint) (c.columnPoint 7) i

/-! ## The draw of the column point -/

/-- **The face claim of the column point `ρ_col`**: the row point, `ρ_col` and the partials of the
claimed columns at `ρ_7`. `crates/binary-jolt-verifier/src/commitment.rs:189-203`
(`face_slices`) -/
def staticFaceClaimOf {face : StaticFace} (x : StaticColumnsClaim shape face)
    (ρ : Fin 8 → F128) : StaticFaceClaim shape face :=
  ⟨x.rowPoint, ρ, columnPartials x.columns (ρ 7)⟩

/-- **The draw of the column point of a face.**

1. The verifier draws `ρ_col = (ρ_0, …, ρ_7)`.
2. It outputs the face claim: the row point, `ρ_col` and the partials
   `s_i = c_i + ρ_7 (c_i + c_{128+i})` of the claimed columns `c`.

The prover sends nothing and the verifier checks nothing. The draw charges `1 / |F|`: if some
claimed column is false, the partials at a uniform `ρ_7` are all true with probability at most
`1 / |F|`. Input claims: `StaticColumnsClaim.Holds`. Output claims: `StaticFaceClaim.Holds`.
`crates/binary-jolt-verifier/src/transcript.rs:169-174` (`static_columns`), called at
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs:266` and
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1117` -/
def staticFaceDrawStage (staticOf : O.Data → StaticTable shape) (face : StaticFace) :
    Stage O (StaticColumnsClaim shape face) (StaticFaceClaim shape face) :=
  drawMapStage (Fin 8 → F128) staticFaceClaimOf (StaticColumnsClaim.Holds staticOf)
    (StaticFaceClaim.Holds staticOf) (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The block of the draw of the column point of a face.** -/
def staticFaceDraw (staticOf : O.Data → StaticTable shape) (face : StaticFace) :
    Choreo.OracleScript (StaticColumnsClaim shape face) O (StaticFaceClaim shape face) O
      (staticFaceDrawStage staticOf face).spec Unit Unit :=
  protocol
    input x, oracles o
    verifier sends challenge ρ : Fin 8 → F128
    output (staticFaceClaimOf x ρ), oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem staticFaceDraw_eq_script (staticOf : O.Data → StaticTable shape) (face : StaticFace) :
    staticFaceDraw staticOf face = (staticFaceDrawStage staticOf face).script :=
  rfl

/-- **The verifier's checks in the draw of the column point of a face**: on its one challenge
`ρ_col`, none; it outputs `staticFaceClaimOf x ρ_col` and keeps the committed data. -/
theorem eval_staticFaceDraw (staticOf : O.Data → StaticTable shape) {face : StaticFace}
    (x : StaticColumnsClaim shape face) (d : O.Data) (ρ : Fin 8 → F128) :
    ((staticFaceDrawStage staticOf face).script x).eval d ⟨ρ, ⟨⟩⟩ =
      ([], ⟨x.rowPoint, ρ, columnPartials x.columns (ρ 7)⟩, d) :=
  rfl

/-! ## The oracle of the static table and the check -/

/-- **The oracle of the faces of the static table**, which the WHIR opening of the static
commitment stands for. A query at a face, a row point `u` of the face and a coordinate `h`
answers the 128 partials `t_i + h (t_i + t_{128+i})` of the face's 256 columns
`t_ℓ = ∑_k eq(u, k) T_face(k, ℓ)` (`staticFaceColumns`). The bundle may hold other oracles, so
the query selects the static table. `crates/binary-jolt-verifier/src/verifier/openings.rs:180-199`
`crates/binary-jolt-verifier/src/commitment.rs:189-203` (`face_slices`) -/
structure StaticFaceOracle (staticOf : O.Data → StaticTable shape) where
  /-- The query at a face, a row point and a column coordinate. -/
  query : (face : StaticFace) → (Fin (shape.rowBits face) → F128) → F128 → O.Query
  /-- How the verifier reads the 128 partials from the oracle's answer to the query. -/
  read : ∀ q, O.spec q → Fin 128 → F128
  /-- The answer is the partials of the face's columns of the table `staticOf d`. -/
  agrees : ∀ d face u h i, read (query face u h) (O.answer d (query face u h)) i =
    columnPartials (staticFaceColumns (staticOf d) face u) h i

/-- The verifier's query to the static oracle through the handle `table`, at the face `face`,
the row point `u` and the column coordinate `h`. -/
def StaticFaceOracle.partialsAt {staticOf : O.Data → StaticTable shape}
    (oracle : StaticFaceOracle staticOf) {scope : Choreo.OracleScope}
    (table : OracleMap scope.bundle O) (face : StaticFace) (u : Fin (shape.rowBits face) → F128)
    (h : F128) : Choreo.VerifierComp scope (Fin 128 → F128) :=
  .queryThen (o := ⟨O.Data, O.toInterface⟩) table (oracle.query face u h) fun answer =>
    .pure (oracle.read (oracle.query face u h) answer)

/-- **The check of a face claim**: the verifier queries the static oracle at the face, the row
point `u` and `ρ_7`, and checks that the 128 answers are the claimed partials `s_i`. It draws
nothing, and the claims after it say nothing (`True`): a false face claim fails the check.
Input claims: `StaticFaceClaim.Holds`. Output claims: none.
`crates/binary-jolt-verifier/src/verifier/openings.rs:180-199` -/
def staticFaceCheckStage {staticOf : O.Data → StaticTable shape}
    (oracle : StaticFaceOracle staticOf) (face : StaticFace) :
    Stage O (StaticFaceClaim shape face) Unit where
  spec := OracleProtocolSpec.done
  script :=
    protocol
      input c, oracles table
      verifier runs answers := oracle.partialsAt table face c.rowPoint (c.columnPoint 7)
      verifier checks "static opening" : ∀ i, answers i = c.partials i
      output (), oracles table
  Pre := StaticFaceClaim.Holds staticOf
  Post _ _ := True
  err _ := 0
  errBound := 0

/-- **The block of the check of a face claim.** -/
def staticFaceCheck {staticOf : O.Data → StaticTable shape} (oracle : StaticFaceOracle staticOf)
    (face : StaticFace) :
    Choreo.OracleScript (StaticFaceClaim shape face) O Unit O
      (staticFaceCheckStage oracle face).spec Unit Unit :=
  protocol
    input c, oracles table
    verifier runs answers := oracle.partialsAt table face c.rowPoint (c.columnPoint 7)
    verifier checks "static opening" : ∀ i, answers i = c.partials i
    output (), oracles table

/-- **The block is the script of the stage**, by definition. -/
theorem staticFaceCheck_eq_script {staticOf : O.Data → StaticTable shape}
    (oracle : StaticFaceOracle staticOf) (face : StaticFace) :
    staticFaceCheck oracle face = (staticFaceCheckStage oracle face).script :=
  rfl

/-- **The check of a face claim**: on its one transcript the verifier checks that each of the
128 partials of the face's true columns at the row point and `ρ_7` is the claimed partial,
outputs nothing and keeps the committed data. -/
theorem eval_staticFaceCheck {staticOf : O.Data → StaticTable shape}
    (oracle : StaticFaceOracle staticOf) {face : StaticFace} (c : StaticFaceClaim shape face)
    (d : O.Data) :
    ((staticFaceCheckStage oracle face).script c).eval d ⟨⟩ =
      ([⟨"static opening", decide (∀ i, columnPartials
        (staticFaceColumns (staticOf d) face c.rowPoint) (c.columnPoint 7) i = c.partials i)⟩],
        (), d) := by
  simp only [staticFaceCheckStage, Choreo.withInputOracles, Choreo.eval,
    Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_check,
    Choreo.VerifierComp.eval_monadPure]
  simp only [StaticFaceOracle.partialsAt, Choreo.VerifierComp.eval, List.nil_append,
    List.append_nil, ← oracle.agrees d]
  exact Prod.ext (List.cons_eq_cons.mpr ⟨congrArg _ (decide_eq_decide.mpr Iff.rfl), rfl⟩) rfl

end BinaryJoltQed.Piop.Stages
