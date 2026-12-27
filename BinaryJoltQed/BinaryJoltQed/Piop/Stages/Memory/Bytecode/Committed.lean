import BinaryJoltQed.Exec.PcGeometry
import BinaryJoltQed.Piop.Stages.Memory.Bytecode
import BinaryJoltQed.Piop.Stages.Memory.Bytecode.Halt
import BinaryJoltQed.Piop.Stages.Static.Openings

/-!
# The bytecode stage `memory.bytecode` for a committed program

With a committed program the verifier reads no bytecode row. `memory.bytecode` then differs from
the public stage (`Memory/Bytecode.lean`) in three places:

* there is no halt check: the membership term tests the halt (`Memory/Bytecode/Halt.lean`);
* the prover sends, besides `z_bc`, the 256 static bytecode columns `c` at the address point
  `a_bc`, and the terminal check reads the halt term of `c`,
  `v' = β (z_bc + γ_κ eq(f, a_bc) H(c))` (`committedHaltTerm`);
* the verifier computes the folds `h_e` from the sent columns (`foldsFromColumnsMeta`), and the
  stage ends with the draw of the column point `ρ_col` of the bytecode face, which turns the sent
  columns into a face claim of the static table (`staticFaceClaimOf`).

The block `memoryBytecodeCommitted` is the address reduction (the draw of `γ` and the batch,
`bytecodeCommittedAddressStage`) and then the draw of `ρ_col`:

```
protocol
  input x
  run sent ← fun _ => (bytecodeCommittedAddressStage admitted bitsOf staticOf).script x
  run y, oracles o ← fun _ => (bytecodeStaticColDrawStage admitted bitsOf staticOf).script sent
  output y, oracles o
```

and the address reduction `bytecodeCommittedAddressStage` is the draw and then the batch:

```
protocol
  input x
  run drawn ← fun _ => (bytecodeCommittedDraw admitted bitsOf staticOf).script x
  run y, oracles o ← fun _ =>
    (bytecodeCommittedBatch admitted bitsOf staticOf).stage.script drawn
  output y, oracles o
```

The batch runs with its mirror side (`Batch.stageWithSide`), which adds no message and no check.
The first display is the script of `memoryBytecodeCommittedStage` and the second is the script of
`bytecodeCommittedAddressStage`, both by `rfl` (`memoryBytecodeCommitted_eq_script`,
`bytecodeCommittedAddress_eq_script`).

* `x` is the input record `BytecodeInput`, `o` the committed data and `y` the output
  `BytecodeCommittedOutput`.
* The membership term `κ` has the halt table `H(T_k)` of the static rows `T_k` in place of the
  lane sum (`staticHaltRow`), and its claimed value is `1`. Its true value is `H(T_f)` at the
  final row `f`; when the table is the honest key of the program (`StaticEncodes`) it is one
  exactly when the final row halts (`bytecodeCommittedInputHolds_iff`,
  `committedHaltTerm_eq_one_iff_halts`).
* The batch's output claim (`BytecodeCommittedBatchPost`) is that `z_bc` is the true address
  claim and the sent columns are the bytecode face's columns at `a_bc`. A prover that sends
  false columns and shifts `z_bc` to pass the terminal check makes this claim false.
* The draw of `ρ_col` outputs the folds from the sent columns and the face claim. Its output
  claim (`BytecodeCommittedPost`) is that `z_bc` is `∑_e h_e R̃_e(a_bc)` with these folds, that the
  face claim holds and that the bytecode mirror residuals vanish at `a_bc`.

The error is `(2b + 3) / |F|`: `1 / |F|` at `γ`, `1 / |F|` at `β`, `2 / |F|` at each of the `b`
rounds and `1 / |F|` at `ρ_col` (`memoryBytecodeCommittedStage_errBound`).

The verifier's formulas read only the committed metadata (`CommittedMeta`): the final row `f`
(`CommittedMeta.finalRow`), the panic bit, the PC base and the lowest address. The honest values
of the batch read the admitted rows; they are the prover's.

## Main definitions

* `CommittedMeta.finalRow`, `eqFinalMeta`: the final row of the metadata and `eq(f, ·)`.
* `staticHaltRow`, `committedTermTable`, `committedTrueValue`, `BytecodeCommittedInputHolds`:
  the halt table, the terms' tables and true values, and the true input claims.
* `committedSummand`, `BytecodeCommittedSumHolds`: the polynomial and the claim after the draw.
* `foldsFromColumnsMeta`: the folds from the sent columns.
* `BytecodeCommittedBatchOut`, `BytecodeCommittedBatchPost`: the batch's output and its claim.
* `BytecodeCommittedOutput`, `addressClaimWithFolds`, `BytecodeCommittedPost`: the stage's output
  and its claim.
* `bytecodeCommittedDraw`, `bytecodeCommittedBatch`, `bytecodeCommittedMirror`,
  `bytecodeStaticColDrawStage`, `memoryBytecodeCommittedStage`: the stages.
* `bytecodeColumnOutput`: the output of the draw of `ρ_col`.
* `bytecodeCommittedAddress`, `memoryBytecodeCommitted`: the blocks in the `protocol` notation.
* `bytecodeCommittedAddressTranscript`, `bytecodeCommittedTranscript`: full transcripts, for the
  `eval_` theorems.

## Main statements

* `memoryBytecodeCommittedStage_errBound`: the error is `(2b + 3) / |F|`.
* `memoryBytecodeCommitted_eq_script`, `bytecodeCommittedAddress_eq_script`: each block is the
  script of its stage, by `rfl`.
* `eval_bytecodeCommittedAddressStage`, `eval_memoryBytecodeCommitted`: the verifier's checks on
  a full transcript of the address reduction and of the block.
* `eval_bytecodeStaticColDrawStage`: the draw of `ρ_col` checks nothing.

`Memory/Bytecode/CommittedCert.lean` certifies the stage.

## References

* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points`
  (lines 270-321) builds the batch with `with_halt_check`
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:173-176`).
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::expected_in`
  (lines 308-340): the membership term at the address point.
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::finish` (lines 467-501)
  computes the folds from the sent columns (lines 485-486).
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify` (lines 1107-1128)
  draws the column point of the bytecode face (line 1110).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (C)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup ofBool)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

/-! ## The final row of the metadata -/

/-- **The final row of the committed metadata**, `f = (final_pc − pc_base) / 4`, which
`check_final_pc` admits (`CommittedMeta.finalChecked`).
`crates/binary-jolt-verifier/src/statement.rs::check_final_pc` (lines 553-585) -/
def CommittedMeta.finalRow (cm : CommittedMeta) : Fin (2 ^ Tables.logKBytecode cm.widths) :=
  ⟨(cm.finalPc.toNat - cm.pcBase.toNat) / 4, cm.finalChecked.2.2⟩

/-- `eq(f, u)` at the final row `f` of the metadata.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::eq_final` -/
def eqFinalMeta (cm : CommittedMeta) (u : Fin (Tables.logKBytecode cm.widths) → F128) : F128 :=
  eq (bits cm.finalRow) u

/-- The final row of the admitted rows is the final row of the metadata. -/
theorem finalRow_committedMeta (admitted : Admitted) :
    admitted.pub.finalRow = some admitted.committedMeta.finalRow := by
  have h := admitted.committedMeta.finalChecked
  unfold Tables.PublicRows.finalRow
  exact dite_eq_left h

/-- **`eqFinalMeta` is `eqFinalAt`** for an admitted program. -/
theorem eqFinalMeta_committedMeta {admitted : Admitted} (u : Fin admitted.logKBytecode → F128) :
    eqFinalMeta admitted.committedMeta u = eqFinalAt u := by
  rw [eqFinalAt, finalRow_committedMeta]
  rfl

/-! ## The input claims -/

variable {admitted : Admitted}

/-- **The halt table of the static rows**: `H(T_k)` on bytecode row `k` of the table, the
membership table of a committed program. -/
def staticHaltRow (tbl : StaticTable admitted.committedMeta.shape)
    (k : Fin (2 ^ admitted.logKBytecode)) : F128 :=
  committedHaltTerm admitted.committedMeta.panic fun c => ofBool (tbl.bytecode k c)

/-- **The witness table of each term**: the weighted bytecode table of its group, and the halt
table for the membership term. -/
def committedTermTable (x : BytecodeInput admitted) (bits : BitTable admitted)
    (tbl : StaticTable admitted.committedMeta.shape) (t : BytecodeTerm) :
    Fin (2 ^ admitted.logKBytecode) → F128 :=
  match t.group with
  | some e => bytecodeReadTable x bits e
  | none => staticHaltRow tbl

/-- **The true value of term `t`**, `∑_k ρ_t(k) A_t(k)`; for `κ` it is `H(T_f)`. -/
def committedTrueValue (x : BytecodeInput admitted) (bits : BitTable admitted)
    (tbl : StaticTable admitted.committedMeta.shape) (t : BytecodeTerm) : F128 :=
  ∑ k, termRow x t k * committedTermTable x bits tbl t k

/-- **The input claims hold** for the witness `bits` and the static table `tbl`: every term's
claimed value is its true value. The claims other than `κ` are those of the public stage; the
claim of `κ` is `H(T_f) = 1`, which on the honest key is the halt
(`bytecodeCommittedInputHolds_iff`). -/
def BytecodeCommittedInputHolds (x : BytecodeInput admitted) (bits : BitTable admitted)
    (tbl : StaticTable admitted.committedMeta.shape) : Prop :=
  ∀ t, claimedValue x t = committedTrueValue x bits tbl t

/-- **The polynomial of the batch**, `g = ∑_t γ_t ρ̃_t Ã_t` with the halt table for `κ`. -/
def committedSummand (x : BytecodeInput admitted) (γ : BytecodeTerm → F128)
    (bits : BitTable admitted) (tbl : StaticTable admitted.committedMeta.shape) :
    MvPolynomial (Fin admitted.logKBytecode) F128 :=
  ∑ t, C (γ t) * onePartProd [termRow x t, committedTermTable x bits tbl t]

/-- **The claim after the draw**: the combined claim is the sum of `g` over the rows. -/
def BytecodeCommittedSumHolds (x : WithValue (BytecodeInput admitted) (BytecodeTerm → F128))
    (bits : BitTable admitted) (tbl : StaticTable admitted.committedMeta.shape) : Prop :=
  inputClaim x.claims x.value = Hosted.cubeSum (committedSummand x.claims x.value bits tbl)

/-! ## The folds from the sent columns -/

/-- `∑_j w_j c_j`, a weighted sum of `n` column readings. -/
def weightedReading {n : ℕ} (w c : Fin n → F128) : F128 :=
  ∑ j, w j * c j

/-- **The five folds from the 256 sent columns `c` at `a_bc`**, from the metadata only. Each
field of a term is a linear reading of the packed lanes (`SheetReading`) at the term's point, as
in `termRow`: `x` is the slot point of `router.slots` (`BytecodeInput.x`); the word fields `imm`
and `pc_plus_imm` are weighted by `eq(x_{0:6}, j)`, the variant by `eq(x_{10:16}, j)`, the kinds
by `eq` at their slices of `x` (shift `x_{12:15}`, access `x_{11:15}`, key `x_{14:17}`), and the
register fields by `eq` at the register point, the top five coordinates of `a_ram`. The PC and
the fall-through PC at `x_{0:6}` come from the carry recurrence over `a_bc` (`Exec.pcLift`). On
the true columns these are the folds `bytecodeFold` (`foldsFromColumnsMeta_eq_bytecodeFold`).
`crates/binary-jolt-verifier/src/public/bytecode.rs:631-761` (`fold_columns_in`) -/
def foldsFromColumnsMeta (cm : CommittedMeta) (x : Fin 17 → F128)
    (aRam : Fin (Tables.logKRam cm.widths) → F128) (γ : BytecodeTerm → F128)
    (aBc : Fin (Tables.logKBytecode cm.widths) → F128) (cols : Fin 256 → F128) :
    BytecodeGroup → F128 :=
  let wP : Fin 64 → F128 := fun j => eq (slice x 0 6) (bits j)
  let aReg := slice aRam (Tables.logKRam cm.widths - 5) 5
  let pc := Exec.pcLift wP (Array.ofFn aBc) cm.pcBase.toBitVec
  let ft := Exec.pcLift wP (Array.ofFn aBc) (cm.pcBase.toBitVec + 4#64)
  let kind {n : ℕ} (l : ℕ) (digit : Bytecode.Variant → Option ℕ) :=
    weightedReading (n := 2 ^ n) (fun j => eq (slice x l n) (bits j))
      fun j => SheetReading.kind digit cols j.val
  let reg (start : ℕ) :=
    weightedReading (fun j => eq aReg (bits j)) (SheetReading.register start cols)
  fun
  | .router => γ .imm * weightedReading wP (SheetReading.imm cm.lowestAddress.toBitVec cols) +
      γ .fallThroughPC * ft +
      γ .pcPlusImm * weightedReading wP (SheetReading.pcImm cm.pcBase.toBitVec cols) +
      γ .pc * pc +
      γ .variant * weightedReading (fun j => eq (slice x 10 6) (bits j))
        (SheetReading.variant cols) +
      γ .shiftKind * kind (n := 3) 12 shiftDigit + γ .accessKind * kind (n := 4) 11 accessDigit +
      γ .keyKind * kind (n := 3) 14 keyDigit + γ .branch * SheetReading.flag isBranch cols
  | .read => γ .rs1Ra * reg 45 + γ .rs2Ra * reg 76 + γ .rdWaRead * reg 107
  | .value => γ .rdWaWrite * reg 107 + γ .store * SheetReading.flag isStore cols
  | .entry => γ .entry * pc
  | .next => γ .next * pc

/-! ## The outputs -/

variable (admitted)

/-- **The output of the batch**: the input record, `γ`, the address point `a_bc`, the address
claim `z_bc` and the 256 sent columns.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:903-911` counts the columns
that the batch sends, and `outputs` (lines 995-1003 of the same file) reads `z_bc` and the
columns. -/
structure BytecodeCommittedBatchOut where
  /-- The input record. -/
  input : BytecodeInput admitted
  /-- The coefficients `γ`. -/
  γ : BytecodeTerm → F128
  /-- The address point `a_bc`. -/
  aBc : Fin admitted.logKBytecode → F128
  /-- The address claim `z_bc`. -/
  zBc : F128
  /-- The sent columns `c` at `a_bc`. -/
  columns : Fin 256 → F128

/-- **The output of committed `memory.bytecode`**: the input record, `γ`, `a_bc`, `z_bc`, the folds
that the verifier computes from the sent columns and the face claim of the bytecode face.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Output` (lines 50-59) -/
structure BytecodeCommittedOutput where
  /-- The input record. -/
  input : BytecodeInput admitted
  /-- The coefficients `γ`. -/
  γ : BytecodeTerm → F128
  /-- The address point `a_bc`. -/
  aBc : Fin admitted.logKBytecode → F128
  /-- The address claim `z_bc`. -/
  zBc : F128
  /-- The folds `h_e` from the sent columns. -/
  folds : BytecodeGroup → F128
  /-- The face claim of the bytecode face at `a_bc`. -/
  opening : StaticFaceClaim admitted.committedMeta.shape .bytecode

variable {admitted}

/-- **The true output claims of the batch**: `z_bc` is the true address claim at `a_bc` and the
sent columns are the bytecode face's columns at `a_bc`. -/
def BytecodeCommittedBatchPost (y : BytecodeCommittedBatchOut admitted) (bits : BitTable admitted)
    (tbl : StaticTable admitted.committedMeta.shape) : Prop :=
  y.zBc = trueAddressClaim y.input y.γ y.aBc bits ∧
    y.columns = staticFaceColumns tbl .bytecode y.aBc

/-- **The address claim with given folds** `∑_e h_e R̃_e(a)`. -/
def addressClaimWithFolds (x : BytecodeInput admitted) (a : Fin admitted.logKBytecode → F128)
    (folds : BytecodeGroup → F128) (bits : BitTable admitted) : F128 :=
  ∑ e, folds e * mleAt a (bytecodeReadTable x bits e)

variable {O : OracleBundle}

/-- **The true output claims of committed `memory.bytecode`**: `z_bc` is the address claim with
the output folds, the face claim holds and the bytecode mirror residuals vanish at `a_bc`. -/
def BytecodeCommittedPost (bitsOf : O.Data → BitTable admitted)
    (staticOf : O.Data → StaticTable admitted.committedMeta.shape)
    (y : BytecodeCommittedOutput admitted) (d : O.Data) : Prop :=
  y.zBc = addressClaimWithFolds y.input y.aBc y.folds (bitsOf d) ∧ y.opening.Holds staticOf d ∧
    BytecodeMirrorPending admitted y.input.r₃ y.aBc (bitsOf d)

/-! ## The stages -/

variable (admitted) (bitsOf : O.Data → BitTable admitted)
  (staticOf : O.Data → StaticTable admitted.committedMeta.shape)

/-- **The draw of `γ`**, from the input claims and the mirror claim to the claim after the draw
and the mirror claim. The claim after the draw is affine in `γ`, so from false input claims it
is true with probability at most `1 / |F|`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::draw_host_challenges`
(lines 354-363) -/
def bytecodeCommittedDraw : Stage O (BytecodeInput admitted)
    (WithValue (BytecodeInput admitted) (BytecodeTerm → F128)) :=
  drawStage (BytecodeTerm → F128)
    (fun x d => BytecodeCommittedInputHolds x (bitsOf d) (staticOf d) ∧
      BytecodeMirrorRestricted admitted x.r₃ (bitsOf d))
    (fun x d => BytecodeCommittedSumHolds x (bitsOf d) (staticOf d) ∧
      BytecodeMirrorRestricted admitted x.claims.r₃ (bitsOf d))
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The batch of committed `memory.bytecode`**: one member over the `b` address rounds of
degree two. The prover sends `z_bc` and the 256 columns `c`, and the term is
`z_bc + γ_κ eq(f, a) H(c)`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::native_terminal`
(lines 1039-1055) computes the term with
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::expected_in`
(lines 308-340), which sums the halt term through
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::membership`
(lines 513-526) -/
def bytecodeCommittedBatch : Batch O (WithValue (BytecodeInput admitted) (BytecodeTerm → F128))
    (BytecodeCommittedBatchOut admitted) where
  Member := Unit
  rounds := admitted.logKBytecode
  window _ := .full
  degree _ := 2
  degree_pos _ := by omega
  deferred := none
  Points := Fin admitted.logKBytecode → F128
  SentOut := F128 × (Fin 256 → F128)
  points _ r := r
  claim x _ := inputClaim x.claims x.value
  term x a s _ := s.1 + x.value .kappa * eqFinalMeta admitted.committedMeta a *
    committedHaltTerm admitted.committedMeta.panic s.2
  makeOutput x a _ s _ := ⟨x.claims, x.value, a, s.1, s.2⟩
  summand x d _ := committedSummand x.claims x.value (bitsOf d) (staticOf d)
  honestSent x a d :=
    (trueAddressClaim x.claims x.value a (bitsOf d), staticFaceColumns (staticOf d) .bytecode a)
  Pre x d := BytecodeCommittedSumHolds x (bitsOf d) (staticOf d)
  Post y d := BytecodeCommittedBatchPost y (bitsOf d) (staticOf d)

/-- **The bytecode mirror claim as a side family of the batch**, as in the public stage. -/
def bytecodeCommittedMirror : (bytecodeCommittedBatch admitted bitsOf staticOf).Side
    {c // c ∈ bytecodeMirrorChunks admitted} where
  poly x d := bytecodeMirrorPoly admitted x.claims.r₃ (bitsOf d)
  degree_le _ _ := degreeOf_bytecodeMirrorPoly_le admitted _ _
  post y d := BytecodeMirrorPending admitted y.input.r₃ y.aBc (bitsOf d)
  post_iff x d r _ _ _ :=
    (bytecodeMirrorPoly_eval_eq_zero_iff admitted x.claims.r₃ (bitsOf d) r).symm

/-- **The output of the draw of `ρ_col`**: the folds from the sent columns and the face claim of
the sent columns at `ρ_col`. -/
def bytecodeColumnOutput (y : BytecodeCommittedBatchOut admitted) (ρ : Fin 8 → F128) :
    BytecodeCommittedOutput admitted :=
  ⟨y.input, y.γ, y.aBc, y.zBc,
    foldsFromColumnsMeta admitted.committedMeta y.input.x y.input.aRam y.γ y.aBc y.columns,
    staticFaceClaimOf ⟨y.aBc, y.columns⟩ ρ⟩

/-- **The draw of the column point `ρ_col` of the bytecode face.**

1. The verifier draws `ρ_col`.
2. It outputs the folds from the sent columns (`foldsFromColumnsMeta`) and the face claim of the
   sent columns at `ρ_col` (`staticFaceClaimOf`).

It checks nothing. From true batch claims the output claims hold at every `ρ_col`. A false
column makes the face claim true with probability at most `1 / |F|`; with true columns a false
`z_bc` is not the address claim with the true folds.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify` (lines 1107-1128),
which draws `ρ_col` at line 1110 -/
def bytecodeStaticColDrawStage :
    Stage O (BytecodeCommittedBatchOut admitted) (BytecodeCommittedOutput admitted) :=
  drawMapStage (Fin 8 → F128) (bytecodeColumnOutput admitted)
    (fun y d => BytecodeCommittedBatchPost y (bitsOf d) (staticOf d) ∧
      BytecodeMirrorPending admitted y.input.r₃ y.aBc (bitsOf d))
    (BytecodeCommittedPost bitsOf staticOf) (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The address reduction of committed `memory.bytecode`**: the draw of `γ`, then the batch
with its mirror side. -/
def bytecodeCommittedAddressStage :
    Stage O (BytecodeInput admitted) (BytecodeCommittedBatchOut admitted) :=
  (bytecodeCommittedDraw admitted bitsOf staticOf).seq
    ((bytecodeCommittedBatch admitted bitsOf staticOf).stageWithSide
      (bytecodeCommittedMirror admitted bitsOf staticOf)) id

/-- **`memory.bytecode` for a committed RV64I program**, from the input claims
(`BytecodeCommittedInputHolds`) and `BytecodeMirrorRestricted` to `BytecodeCommittedPost`:

1. The verifier draws `γ` (`bytecodeCommittedDraw`).
2. It draws the batching coefficient `β`.
3. The `b` rounds of degree two run from `β c_in`, ending at `a_bc` with the final value `v'`;
   `c_in = ∑_t γ_t c_t` is the combined input claim (`inputClaim`), `c_t` being the claimed value
   of term `t`. In each round the prover sends the round polynomial without its coefficient of
   `X`, which the verifier recovers from the round's target, so the round checks hold by
   construction and the terminal check of step 5 is the test.
4. The prover sends `z_bc` and the 256 columns `c`.
5. The verifier checks `v' = β (z_bc + γ_κ eq(f, a_bc) H(c))`.
6. It draws `ρ_col` and outputs the folds from `c` and the face claim of `c` at `ρ_col`.

There is no halt check: the claimed value of `κ` is `1`, and on the honest key (`StaticEncodes`)
that claim is the halt (`bytecodeCommittedInputHolds_iff`). The error is
`(2b + 3) / |F|` (`memoryBytecodeCommittedStage_errBound`). -/
def memoryBytecodeCommittedStage :
    Stage O (BytecodeInput admitted) (BytecodeCommittedOutput admitted) :=
  (bytecodeCommittedAddressStage admitted bitsOf staticOf).seq
    (bytecodeStaticColDrawStage admitted bitsOf staticOf) id

/-- **The error of committed `memory.bytecode`** is `(2b + 3) / |F|`: `1 / |F|` at `γ`,
`1 / |F|` at `β`, `2 / |F|` at each of the `b` rounds and `1 / |F|` at `ρ_col`. -/
theorem memoryBytecodeCommittedStage_errBound :
    (memoryBytecodeCommittedStage admitted bitsOf staticOf).errBound =
      (2 * admitted.logKBytecode + 3 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (bytecodeCommittedBatch admitted bitsOf staticOf).degree j = 2 := rfl
  have rounds : (bytecodeCommittedBatch admitted bitsOf staticOf).rounds =
    admitted.logKBytecode := rfl
  simp only [memoryBytecodeCommittedStage, bytecodeCommittedAddressStage,
    bytecodeStaticColDrawStage, drawMapStage, Stage.seq, bytecodeCommittedDraw, drawStage,
    Batch.stageWithSide, BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, rounds, nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-- **The block of committed `memory.bytecode`**: the draw of `γ`, the batch and the draw of
`ρ_col`. The mirror side of the batch adds no message and no check. -/
def memoryBytecodeCommitted :
    Choreo.OracleScript (BytecodeInput admitted) O (BytecodeCommittedOutput admitted) O
      (memoryBytecodeCommittedStage admitted bitsOf staticOf).spec Unit Unit :=
  protocol
    input x
    run sent ← fun _ => (bytecodeCommittedAddressStage admitted bitsOf staticOf).script x
    run y, oracles o ← fun _ => (bytecodeStaticColDrawStage admitted bitsOf staticOf).script sent
    output y, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem memoryBytecodeCommitted_eq_script :
    memoryBytecodeCommitted admitted bitsOf staticOf =
      (memoryBytecodeCommittedStage admitted bitsOf staticOf).script :=
  rfl

/-- **The block of the committed address reduction**: the draw of `γ`, then the batch. The mirror
side of the batch adds no message and no check, so the batch's script stands for it. -/
def bytecodeCommittedAddress :
    Choreo.OracleScript (BytecodeInput admitted) O (BytecodeCommittedBatchOut admitted) O
      (bytecodeCommittedAddressStage admitted bitsOf staticOf).spec Unit Unit :=
  protocol
    input x
    run drawn ← fun _ => (bytecodeCommittedDraw admitted bitsOf staticOf).script x
    run y, oracles o ← fun _ =>
      (bytecodeCommittedBatch admitted bitsOf staticOf).stage.script drawn
    output y, oracles o

/-- **The block of the committed address reduction is the script of its stage**, by definition. -/
theorem bytecodeCommittedAddress_eq_script :
    bytecodeCommittedAddress admitted bitsOf staticOf =
      (bytecodeCommittedAddressStage admitted bitsOf staticOf).script :=
  rfl

/-- **The draw of `ρ_col` checks nothing**: on its one challenge it outputs the folds from the
sent columns and the face claim, and keeps the committed data. -/
theorem eval_bytecodeStaticColDrawStage (y : BytecodeCommittedBatchOut admitted) (d : O.Data)
    (ρ : Fin 8 → F128) :
    ((bytecodeStaticColDrawStage admitted bitsOf staticOf).script y).eval d ⟨ρ, ⟨⟩⟩ =
      ([], bytecodeColumnOutput admitted y ρ, d) :=
  rfl

/-- **The transcript of the address reduction**: `γ`, `β`, the rounds, `z_bc` and the 256 columns
`c`. -/
def bytecodeCommittedAddressTranscript (γ : BytecodeTerm → F128) (β : Unit → F128)
    (rounds : OracleTranscript (bytecodeCommittedBatch admitted bitsOf staticOf).roundsSpec)
    (z : F128) (c : Fin 256 → F128) :
    OracleTranscript (bytecodeCommittedAddressStage admitted bitsOf staticOf).spec :=
  (bytecodeCommittedDraw admitted bitsOf staticOf).seqTranscript (input := id)
    (bytecodeCommittedBatch admitted bitsOf staticOf).stage ⟨γ, ⟨⟩⟩
    ((bytecodeCommittedBatch admitted bitsOf staticOf).transcript β rounds (z, c))

/-- **The transcript of committed `memory.bytecode`**: `γ`, `β`, the rounds, `z_bc`, the 256
columns `c` and `ρ_col`. -/
def bytecodeCommittedTranscript (γ : BytecodeTerm → F128) (β : Unit → F128)
    (rounds : OracleTranscript (bytecodeCommittedBatch admitted bitsOf staticOf).roundsSpec)
    (z : F128) (c : Fin 256 → F128) (ρ : Fin 8 → F128) :
    OracleTranscript (memoryBytecodeCommittedStage admitted bitsOf staticOf).spec :=
  (bytecodeCommittedAddressStage admitted bitsOf staticOf).seqTranscript (input := id)
    (bytecodeStaticColDrawStage admitted bitsOf staticOf)
    (bytecodeCommittedAddressTranscript admitted bitsOf staticOf γ β rounds z c) ⟨ρ, ⟨⟩⟩

/-- **The verifier's checks of the committed address reduction**, in transcript order (steps 1-5
of `memoryBytecodeCommittedStage`): the round checks of the rounds from `β c_in`, with each
coefficient of `X` recovered from its target (`decode`), which give `a_bc` and `v'`, then the
terminal check with the halt term of the sent columns, and the output `(x, γ, a_bc, z_bc, c)`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::native_terminal`
(lines 1039-1055) makes the terminal check with
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::expected_in`
(lines 308-340). -/
theorem eval_bytecodeCommittedAddressStage (x : BytecodeInput admitted) (d : O.Data)
    (γ : BytecodeTerm → F128) (β : Unit → F128)
    (rounds : OracleTranscript (bytecodeCommittedBatch admitted bitsOf staticOf).roundsSpec)
    (z : F128) (c : Fin 256 → F128) :
    ((bytecodeCommittedAddressStage admitted bitsOf staticOf).script x).eval d
        (bytecodeCommittedAddressTranscript admitted bitsOf staticOf γ β rounds z c) =
      let B := bytecodeCommittedBatch admitted bitsOf staticOf
      let claim := β () * inputClaim x γ
      let tr := B.decode claim rounds
      let a := B.point tr
      let v' := B.finalValue claim tr
      (B.roundChecks claim tr ++
          [⟨"terminal", decide (v' = β () * (z + γ .kappa * eqFinalMeta admitted.committedMeta a *
            committedHaltTerm admitted.committedMeta.panic c))⟩],
        ⟨x, γ, a, z, c⟩, d) := by
  dsimp -zeta only [bytecodeCommittedAddressStage, bytecodeCommittedDraw,
    bytecodeCommittedAddressTranscript]
  refine (eval_drawStage_seq (bytecodeCommittedBatch admitted bitsOf staticOf) _ x d γ β rounds
    (z, c)).trans ?_
  have one (f : (bytecodeCommittedBatch admitted bitsOf staticOf).Member → F128) :
      ∑ m, f m = f () :=
    Fintype.sum_unique (ι := Unit) f
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, one,
    show (bytecodeCommittedBatch admitted bitsOf staticOf).deferred = none from rfl,
    ne_eq, not_true_eq_false, false_or, Option.map_none]
  erw [BatchSpec.expected_of_full _ (fun _ => rfl) rfl, one]
  rfl

/-- **The verifier's checks of committed `memory.bytecode`**, in transcript order (steps 1-6 of
`memoryBytecodeCommittedStage`): the round checks of the rounds from `β c_in`, which give `a_bc`
and `v'`, then the terminal check `v' = β (z_bc + γ_κ eq(f, a_bc) H(c))`, and the output: the folds
from `c` and the face claim of `c` at `ρ_col` (`bytecodeColumnOutput`). There is no halt check.
Because each coefficient of `X` is recovered from the target, the round checks pass on every
transcript (`roundChecks_decodeRounds`), so the terminal check is the test. -/
theorem eval_memoryBytecodeCommitted (x : BytecodeInput admitted) (d : O.Data)
    (γ : BytecodeTerm → F128) (β : Unit → F128)
    (rounds : OracleTranscript (bytecodeCommittedBatch admitted bitsOf staticOf).roundsSpec)
    (z : F128) (c : Fin 256 → F128) (ρ : Fin 8 → F128) :
    (memoryBytecodeCommitted admitted bitsOf staticOf x).eval d
        (bytecodeCommittedTranscript admitted bitsOf staticOf γ β rounds z c ρ) =
      let B := bytecodeCommittedBatch admitted bitsOf staticOf
      let claim := β () * inputClaim x γ
      let tr := B.decode claim rounds
      let a := B.point tr
      let v' := B.finalValue claim tr
      (B.roundChecks claim tr ++
          [⟨"terminal", decide (v' = β () * (z + γ .kappa * eqFinalMeta admitted.committedMeta a *
            committedHaltTerm admitted.committedMeta.panic c))⟩],
        bytecodeColumnOutput admitted ⟨x, γ, a, z, c⟩ ρ, d) := by
  rw [memoryBytecodeCommitted_eq_script]
  refine (Stage.eval_seq (bytecodeCommittedAddressStage admitted bitsOf staticOf)
    (bytecodeStaticColDrawStage admitted bitsOf staticOf) id x d
    (bytecodeCommittedAddressTranscript admitted bitsOf staticOf γ β rounds z c)
    ⟨ρ, ⟨⟩⟩).trans ?_
  rw [eval_bytecodeCommittedAddressStage]
  exact Prod.ext (List.append_nil _) rfl

end BinaryJoltQed.Piop.Stages
