import BinaryJoltQed.Piop.Stages.Memory.Bytecode.Committed
import BinaryJoltQed.Verifier.Stages.Memory.Bytecode.Folds

/-!
# The folds from the bytecode columns are the true folds

The verifier of committed `memory.bytecode` computes the five folds `h_e` from the 256 columns
that the prover sends (`foldsFromColumnsMeta`). This file shows that on the true columns of the
honest key (`StaticEncodes`) these are the folds `bytecodeFold` of the public stage
(`foldsFromColumnsMeta_eq_bytecodeFold`).

Each field that a term reads is a linear reading of the packed lanes (`Protocol.SheetReading`),
so its extension at `a_bc` is the reading of the columns at `a_bc`; on an encoded row the reading
is the field (`sheetReading_imm` and the like). The PC and the fall-through PC come from the
carry recurrence (`Exec.pcLift_eq`). The proof uses the linearity lemmas of the sheet readings of
`Verifier/Stages/Memory/Bytecode/Folds.lean`, restated here because they are private there.

## Main statements

* `foldsFromColumnsMeta_eq_bytecodeFold`: on the true columns the folds are `bytecodeFold`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice coord)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup ofBool)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ### Linearity of the sheet readings

The extension at a row point commutes with each linear sheet reading. These restate the
private lemmas of `Verifier/Stages/Memory/Bytecode/Folds.lean`. -/

section Linearity

variable {F : Type} [Field F]

private theorem colMle_add {n : Nat} (u : Fin n → F) (f g : Fin (2 ^ n) → F) :
    EvalContext.mleAt u (fun k => f k + g k) =
      EvalContext.mleAt u f + EvalContext.mleAt u g := by
  simp only [EvalContext.mleAt, mul_add, Finset.sum_add_distrib]

private theorem colMle_scale {n : Nat} (u : Fin n → F) (c : F) (f : Fin (2 ^ n) → F) :
    EvalContext.mleAt u (fun k => c * f k) = c * EvalContext.mleAt u f := by
  simp only [EvalContext.mleAt, Finset.mul_sum, mul_left_comm]

private theorem colMle_zero {n : Nat} (u : Fin n → F) :
    EvalContext.mleAt u (fun _ => 0) = 0 := by
  simp [EvalContext.mleAt]

private theorem colMle_ite {n : Nat} (u : Fin n → F) (p : Prop) [Decidable p]
    (f g : Fin (2 ^ n) → F) :
    EvalContext.mleAt u (fun k => if p then f k else g k) =
      if p then EvalContext.mleAt u f else EvalContext.mleAt u g := by
  by_cases h : p
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

private theorem colMle_sum {n m : Nat} (u : Fin n → F) (f : Fin m → Fin (2 ^ n) → F) :
    EvalContext.mleAt u (fun k => ∑ i, f i k) = ∑ i, EvalContext.mleAt u (f i) := by
  simp only [EvalContext.mleAt, Finset.mul_sum]
  exact Finset.sum_comm

variable {b : Nat} (u : Fin b → F) (row : Fin (2 ^ b) → Fin 256 → F)

private theorem colMle_sheet_lane (j : Nat) :
    EvalContext.mleAt u (fun k => SheetReading.lane (row k) j) =
      SheetReading.lane (fun y => EvalContext.mleAt u (fun k => row k y)) j := by
  by_cases h : j < 256
  · simp only [SheetReading.lane, dite_eq_left h]
  · simp only [SheetReading.lane, dite_eq_right h, colMle_zero]

/-- A column evaluation commutes with each linear sheet reading. -/
private theorem colMle_sheet_imm (lowest : BitVec 64) (j : Fin 64) :
    EvalContext.mleAt u (fun k => SheetReading.imm lowest (row k) j) =
      SheetReading.imm lowest (fun y => EvalContext.mleAt u (fun k => row k y)) j := by
  simp only [SheetReading.imm, SheetReading.Configured.imm, SheetReading.Configured.flag,
    colMle_sheet_lane, colMle_add, colMle_scale,
    colMle_sum, colMle_ite, colMle_zero]

private theorem colMle_sheet_pcImm (base : BitVec 64) (j : Fin 64) :
    EvalContext.mleAt u (fun k => SheetReading.pcImm base (row k) j) =
      SheetReading.pcImm base (fun y => EvalContext.mleAt u (fun k => row k y)) j := by
  simp only [SheetReading.pcImm, SheetReading.Configured.pcImm, SheetReading.Configured.valid,
    colMle_sheet_lane, colMle_add, colMle_scale,
    colMle_sum, colMle_ite]

private theorem colMle_sheet_variant (j : Fin (2 ^ 6)) :
    EvalContext.mleAt u (fun k => SheetReading.variant (row k) j) =
      SheetReading.variant (fun y => EvalContext.mleAt u (fun k => row k y)) j := by
  simp only [SheetReading.variant, SheetReading.Configured.variant,
    colMle_sheet_lane, colMle_ite, colMle_zero]

private theorem colMle_sheet_kind (digit : Bytecode.Variant → Option Nat) (j : Nat) :
    EvalContext.mleAt u (fun k => SheetReading.kind digit (row k) j) =
      SheetReading.kind digit (fun y => EvalContext.mleAt u (fun k => row k y)) j := by
  simp only [SheetReading.kind, SheetReading.Configured.kind,
    colMle_sheet_lane, colMle_sum, colMle_ite, colMle_zero]

private theorem colMle_sheet_flag (flag : Bytecode.Variant → Bool) :
    EvalContext.mleAt u (fun k => SheetReading.flag flag (row k)) =
      SheetReading.flag flag (fun y => EvalContext.mleAt u (fun k => row k y)) := by
  simp only [SheetReading.flag, SheetReading.Configured.flag,
    colMle_sheet_lane, colMle_sum, colMle_ite, colMle_zero]

private theorem colMle_sheet_register (start : Nat) (j : Fin (2 ^ 5)) :
    EvalContext.mleAt u (fun k => SheetReading.register start (row k) j) =
      SheetReading.register start (fun y => EvalContext.mleAt u (fun k => row k y)) j := by
  simp only [SheetReading.register, SheetReading.Configured.register,
    SheetReading.Configured.valid, colMle_sheet_lane, colMle_add, colMle_sum,
    colMle_ite]

end Linearity

section Readings

variable {b : ℕ} (a : Fin b → F128) (row : Fin (2 ^ b) → Fin 256 → F128)

/-- **A weighted linear reading of the columns at `a` is the extension of the weighted field**:
when the reading `R` commutes with the extension and reads the field `f` on each row. -/
private theorem weightedReading_mleAt {n : ℕ} (w : Fin n → F128)
    (R : (Fin 256 → F128) → Fin n → F128) (f : Fin (2 ^ b) → Fin n → Bool)
    (comm : ∀ j, mleAt a (fun k => R (row k) j) = R (fun y => mleAt a fun k => row k y) j)
    (hf : ∀ k j, R (row k) j = ofBool (f k j)) :
    weightedReading w (R fun y => mleAt a fun k => row k y) =
      mleAt a (fun k => ∑ j, w j * ofBool (f k j)) := by
  rw [mleAt_sum, weightedReading]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mleAt_const_mul, ← comm j]
  exact congrArg (w j * ·) (congrArg (mleAt a) (funext fun k => hf k j))

end Readings

variable {admitted : Admitted}

/-- The register point is the top five coordinates of `a_ram`. -/
private theorem registerPoint_eq_slice (aRam : Fin admitted.logKRam → F128) :
    registerPoint aRam = slice aRam (admitted.logKRam - 5) 5 := by
  funext i
  have h : admitted.logKRam - 5 + i.val < admitted.logKRam := by
    have : 5 ≤ admitted.logKRam := admitted.dims.ram.1
    have := i.isLt
    omega
  simp only [registerPoint, slice, coord, h, ↓reduceDIte]
  rfl

/-- The fall-through PC of row `k` is the PC from the base `pc_base + 4`. -/
private theorem ft_add (base : BitVec 64) (k : ℕ) :
    base + 4#64 + BitVec.ofNat 64 (4 * k) = base + BitVec.ofNat 64 (4 * k) + 4#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (4#64)]

/-- A sum over the terms, written out in their order. -/
private theorem sum_bytecodeTerm (f : BytecodeTerm → F128) :
    ∑ t, f t = f .imm + (f .fallThroughPC + (f .pcPlusImm + (f .pc + (f .variant +
      (f .shiftKind + (f .accessKind + (f .keyKind + (f .branch + (f .rs1Ra + (f .rs2Ra +
      (f .rdWaRead + (f .rdWaWrite + (f .store + (f .entry + (f .next + f .kappa)))))))))))))))
      := by
  rw [show (Finset.univ : Finset BytecodeTerm) = {.imm, .fallThroughPC, .pcPlusImm, .pc, .variant,
    .shiftKind, .accessKind, .keyKind, .branch, .rs1Ra, .rs2Ra, .rdWaRead, .rdWaWrite, .store,
    .entry, .next, .kappa} from rfl]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

/-- **On the honest key the folds from the true columns are the public folds**: when the static
table encodes the admitted rows (`StaticEncodes`), the folds that the verifier computes from the
bytecode face's columns at `a_bc` (`staticFaceColumns`) are `bytecodeFold x γ a_bc`, the folds of
the public stage. -/
theorem foldsFromColumnsMeta_eq_bytecodeFold {O : OracleBundle}
    {staticOf : O.Data → StaticTable admitted.committedMeta.shape}
    (encodes : StaticEncodes admitted staticOf) (x : BytecodeInput admitted)
    (γ : BytecodeTerm → F128) (aBc : Fin admitted.logKBytecode → F128) (d : O.Data)
    (e : BytecodeGroup) :
    foldsFromColumnsMeta admitted.committedMeta x.x x.aRam γ aBc
        (staticFaceColumns (staticOf d) .bytecode aBc) e = bytecodeFold x γ aBc e := by
  let row := sheetRow (R := F128) admitted.lowestAddress.toBitVec admitted.pub
  have enc := admitted.encoded
  have hc : staticFaceColumns (staticOf d) .bytecode aBc = fun y => mleAt aBc fun k => row k y :=
    funext fun y => congrArg (mleAt aBc) (funext fun k => congrArg ofBool (encodes.bytecode d k y))
  have hImm : weightedReading (fun j : Fin 64 => eq (slice x.x 0 6) (bits j))
      (SheetReading.imm admitted.committedMeta.lowestAddress.toBitVec
      (fun y => mleAt aBc fun k => row k y)) = mleAt aBc (termRow x .imm) :=
    weightedReading_mleAt aBc row _ _ (fun k j => (admitted.pub.imm k).getLsbD j.val)
      (colMle_sheet_imm aBc row _)
      (sheetReading_imm _ _ enc)
  have hPcImm : weightedReading (fun j : Fin 64 => eq (slice x.x 0 6) (bits j))
      (SheetReading.pcImm admitted.committedMeta.pcBase.toBitVec
      (fun y => mleAt aBc fun k => row k y)) = mleAt aBc (termRow x .pcPlusImm) :=
    weightedReading_mleAt aBc row _ _ (fun k j => (admitted.pub.pcImm k).getLsbD j.val)
      (colMle_sheet_pcImm aBc row _)
      (sheetReading_pcImm _ _ enc)
  have hVariant : weightedReading (fun j => eq (slice x.x 10 6) (bits j))
      (SheetReading.variant (fun y => mleAt aBc fun k => row k y)) =
        mleAt aBc (termRow x .variant) :=
    weightedReading_mleAt aBc row _ _ admitted.pub.variant
      (colMle_sheet_variant aBc row)
      (sheetReading_variant _ _ enc)
  have hShift : weightedReading (n := 2 ^ 3) (fun j => eq (slice x.x 12 3) (bits j))
      (fun j => SheetReading.kind shiftDigit (fun y => mleAt aBc fun k => row k y) j.val) =
        mleAt aBc (termRow x .shiftKind) :=
    weightedReading_mleAt aBc row _ (fun c j => SheetReading.kind shiftDigit c j.val)
      admitted.pub.shiftKind
      (fun j => colMle_sheet_kind aBc row _ j.val)
      (sheetReading_shiftKind _ _ enc)
  have hAccess : weightedReading (n := 2 ^ 4) (fun j => eq (slice x.x 11 4) (bits j))
      (fun j => SheetReading.kind accessDigit (fun y => mleAt aBc fun k => row k y) j.val) =
        mleAt aBc (termRow x .accessKind) :=
    weightedReading_mleAt aBc row _ (fun c j => SheetReading.kind accessDigit c j.val)
      admitted.pub.accessKind
      (fun j => colMle_sheet_kind aBc row _ j.val)
      (sheetReading_accessKind _ _ enc)
  have hKey : weightedReading (n := 2 ^ 3) (fun j => eq (slice x.x 14 3) (bits j))
      (fun j => SheetReading.kind keyDigit (fun y => mleAt aBc fun k => row k y) j.val) =
        mleAt aBc (termRow x .keyKind) :=
    weightedReading_mleAt aBc row _ (fun c j => SheetReading.kind keyDigit c j.val)
      admitted.pub.keyKind
      (fun j => colMle_sheet_kind aBc row _ j.val)
      (sheetReading_keyKind _ _ enc)
  have hReg (start : ℕ) (f : Fin (2 ^ admitted.logKBytecode) → Fin (2 ^ 5) → Bool)
      (hf : ∀ k j, SheetReading.register start (row k) j = ofBool (f k j)) :
      weightedReading
        (fun j => eq (slice (n := Tables.logKRam admitted.committedMeta.widths) x.aRam
          (Tables.logKRam admitted.committedMeta.widths - 5) 5) (bits j))
        (SheetReading.register start (fun y => mleAt aBc fun k => row k y)) =
          mleAt aBc (fun k => mleAt (registerPoint x.aRam) fun u => ofBool (f k u)) := by
    rw [registerPoint_eq_slice]
    exact weightedReading_mleAt aBc row _ _ f
      (colMle_sheet_register aBc row start) hf
  have hBranch : SheetReading.flag isBranch (fun y => mleAt aBc fun k => row k y) =
      mleAt aBc (termRow x .branch) := by
    rw [← colMle_sheet_flag aBc row]
    exact congrArg (mleAt aBc) (funext (sheetReading_branch _ _ enc))
  have hStore : SheetReading.flag isStore (fun y => mleAt aBc fun k => row k y) =
      mleAt aBc (termRow x .store) := by
    rw [← colMle_sheet_flag aBc row]
    exact congrArg (mleAt aBc) (funext (sheetReading_store _ _ enc))
  have hPc : Exec.pcLift (fun j => eq (slice x.x 0 6) (bits j))
      (Array.ofFn (n := Tables.logKBytecode admitted.committedMeta.widths) aBc)
      admitted.committedMeta.pcBase.toBitVec = mleAt aBc (termRow x .pc) :=
    Exec.pcLift_eq _ aBc admitted.pub.pcBase
  have hFt : Exec.pcLift (fun j => eq (slice x.x 0 6) (bits j))
      (Array.ofFn (n := Tables.logKBytecode admitted.committedMeta.widths) aBc)
      (admitted.committedMeta.pcBase.toBitVec + 4#64) = mleAt aBc (termRow x .fallThroughPC) := by
    change Exec.pcLift _ (Array.ofFn (n := admitted.logKBytecode) aBc)
      (admitted.pub.pcBase + 4#64) = _
    rw [Exec.pcLift_eq]
    simp only [termRow, lift, Tables.PublicRows.ft, Tables.PublicRows.pc, ft_add, ofBool]
    rfl
  have hRs1 : _ = mleAt aBc (termRow x .rs1Ra) := hReg 45 _ (sheetReading_rs1Ra _ _ enc)
  have hRs2 : _ = mleAt aBc (termRow x .rs2Ra) := hReg 76 _ (sheetReading_rs2Ra _ _ enc)
  have hRd : _ = mleAt aBc (termRow x .rdWaRead) := hReg 107 _ (sheetReading_rdWa _ _ enc)
  have hRd' : _ = mleAt aBc (termRow x .rdWaWrite) := hRd
  have hEntry : _ = mleAt aBc (termRow x .entry) := hPc
  have hNext : _ = mleAt aBc (termRow x .next) := hPc
  rw [hc]
  cases e <;> rw [bytecodeFold, sum_bytecodeTerm] <;>
    simp only [BytecodeTerm.group, Option.some.injEq, reduceCtorEq, ↓reduceIte, add_zero,
      zero_add] <;> dsimp only [foldsFromColumnsMeta]
  case router =>
    rw [hImm, hPcImm, hVariant, hShift, hAccess, hKey, hBranch, hPc, hFt]
    ring
  case read => rw [hRs1, hRs2, hRd, add_assoc]
  case value => rw [hRd', hStore]
  case entry => rw [hEntry]
  case next => rw [hNext]

end BinaryJoltQed.Piop.Stages
