import BinaryJoltQed.Piop.Stages.Memory.Read
import BinaryJoltQed.Piop.Stages.Router.Slots
import BinaryJoltQed.Protocol.Constraints.Protection

/-!
# The claims about the witness that `router.slots` binds at its slot point

Four claims about the committed witness are tested by later stages only at points whose bit or
digit coordinates are coordinates of the slot point `x ∈ F¹⁷` that `router.slots` draws. Each
claim says that a table vanishes; the later stage reads the table at such a point, and a nonzero
table can vanish there. The claims are:

* `EntryPc`: the PC fetched at cycle zero is the entry PC. `memory.bytecode` reads it at the bit
  point `p = x_{0:6}` as `lift(entry, p) = PC(p, 0)` (`EntryAt`).
* `OutputsAgree`: the final RAM agrees with the public outputs under the I/O mask.
  `memory.read` reads it at `p` as `IoMask(k) (RamFinal(k, p) + ValIo(k, p)) = 0` for every RAM
  word `k` (`OutputsAt`).
* `ProtectedStoresKeep`: no store changes a protected word. `memory.read` reads the
  protected-write residual `P` at `(p, r₃)`, where `r₃` is the cycle point of `router.cycles`
  (its claim `protectedWrites`). Here the claim is read at `p` for every cycle `j`
  (`ProtectedAtSlot`). `router.cycles` then binds the cycle variables
  (`Router/Cycles/Deferred.lean`).
* `PosChunksOneHot`: the position chunks `Pos₀`, `Pos₁` hold one-hot digit vectors at every
  cycle. `reduce.cycles` reads the batched mirror residual of `Pos_δ` at `(r₃, x_{6+3δ : 9+3δ})`.
  Here the claim is read at the digit point `x_{6+3δ : 9+3δ}` for every cycle `j`
  (`PosMirrorAtSlot`). `router.cycles` then binds the cycle variables (`PosMirrorAtCycle`).

Rust tests none of these claims in `router.slots`, the stage that draws `x`. It defers each to a
later stage that reads the table at a point built from `x`. We call them the *deferred slot
claims*: `router.slots` binds each at its point, no later stage of the front chain checks it, and
so the input claims of the chain must carry it. A side family that binds a deferred claim in the
rounds that draw its point is a *deferred side family*.

Each claim is a polynomial identity in the coordinates of `x`: the extension of the table in
those coordinates is the zero polynomial. This file gives those polynomials in the 17 slot
variables (`bitSlotPoly`, `posMirrorPoly`), with their degrees, the claims that they are zero,
and their values at `x`. `Router/Slots/Deferred.lean` binds them in the rounds of `router.slots`.
Each position chunk has three digits (`positionChunk_width`), so its digit index, written
`Fin ((Layout.constraintChunks widths)[positionChunk widths δ]).2`, has the bound `3`.

## Main definitions

* `wordBitSlot`, `bitSlotPoly`: the slots `0` to `5` of a word bit, and the extension of a table
  on the 64 word bits in those slots.
* `positionChunk`, `posDigitSlot`, `posDigits`, `posMirrorPoly`: the position chunk `Pos_δ`
  among the constraint chunks, the slot of each of its digits, its restored digit vector at a
  cycle, and the mirror residual of that vector in the slot variables.
* `entrySlotTable`, `outputSlotTable`: the tables of `EntryPc` and `OutputsAgree` on the word
  bits.
* `PosChunksOneHot`, `DeferredSlotInvariants`: the one-hot claim of the position chunks, and the
  four claims together.
* `EntryAt`, `OutputsAt`, `ProtectedAtSlot`, `PosMirrorAtSlot`: the claims read at `x`.

## Main statements

* `degreeOf_bitSlotPoly_le`, `bitSlotPoly_eq_zero_iff`, `eval_bitSlotPoly`: the extension is
  multilinear, zero exactly when the table is, and at `x` the table read at `x_{0:6}`.
* `degreeOf_posMirrorPoly_le`, `posMirrorPoly_eq_zero_iff`, `eval_posMirrorPoly`: the mirror
  polynomial has degree at most two in each variable, is zero exactly when the digit vector is
  one-hot, and at `x` is the residual at the digit slots of `x`.
* `entryPc_iff`, `entryAt_iff_eval`, `outputsAt_iff_eval`, `protectedAtSlot_iff_eval`,
  `posMirrorAtSlot_iff_eval`: the claims in terms of the polynomials.

## References

* `crates/binary-jolt-verifier/src/public/routes.rs::RouterSlots::pos_start` (lines 160-168): the
  slots of the digits of `Pos₀` and `Pos₁` follow the six bit slots.
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`
  (lines 74-77): the digit point of `Pos_δ` is its slice of `x`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open MvPolynomial
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## Tables in the slot variables -/

/-- A polynomial renamed along an injective map into the 17 slots keeps its degree bound in each
slot of the image, and has degree zero in the other slots. -/
private theorem degreeOf_rename_slots_le {n e : ℕ} {g : Fin n → Fin 17}
    (inj : Function.Injective g) {p : MvPolynomial (Fin n) F128} (hp : ∀ h, p.degreeOf h ≤ e)
    (j : Fin 17) : (rename g p).degreeOf j ≤ e := by
  by_cases hj : j ∈ Set.range g
  · obtain ⟨h, rfl⟩ := hj
    rw [degreeOf_rename_of_injective inj]
    exact hp h
  · refine (Nat.eq_zero_of_not_pos fun pos => ?_).trans_le (Nat.zero_le e)
    obtain ⟨h, _, hh⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr pos.ne')
    exact hj ⟨h, hh⟩

/-- **The slot of word bit `h`**: the bit slots `0` to `5`, whose values form the bit point
`p = x_{0:6}`. -/
def wordBitSlot (h : Fin 6) : Fin 17 :=
  Fin.castLE (by decide) h

/-- Distinct word bits lie in distinct slots. -/
theorem wordBitSlot_injective : Function.Injective wordBitSlot :=
  Fin.castLE_injective (by decide)

/-- **A table on the 64 word bits in the slot variables**: its multilinear extension, with word
bit `h` on slot `h`. -/
def bitSlotPoly (f : Fin (2 ^ 6) → F128) : MvPolynomial (Fin 17) F128 :=
  rename wordBitSlot (MLE (onePart f))

/-- The extension of a word-bit table is multilinear in the slot variables. -/
theorem degreeOf_bitSlotPoly_le (f : Fin (2 ^ 6) → F128) (j : Fin 17) :
    (bitSlotPoly f).degreeOf j ≤ 1 :=
  degreeOf_rename_slots_le wordBitSlot_injective (MLE_degreeOf _) j

/-- The extension of a word-bit table is zero exactly when the table is. -/
theorem bitSlotPoly_eq_zero_iff (f : Fin (2 ^ 6) → F128) :
    bitSlotPoly f = 0 ↔ ∀ i, f i = 0 := by
  rw [bitSlotPoly, map_eq_zero_iff _ (rename_injective _ wordBitSlot_injective),
    MLE_eq_zero_iff]
  refine ⟨fun h i => ?_, fun h y => h _⟩
  simpa only [onePart, Equiv.apply_symm_apply] using h (finFunctionFinEquiv.symm i)

/-- **The extension of a word-bit table at `x`** is the table read at the bit point `x_{0:6}`. -/
theorem eval_bitSlotPoly (f : Fin (2 ^ 6) → F128) (x : Fin 17 → F128) :
    eval x (bitSlotPoly f) = mleAt (slice x 0 6) f := by
  rw [bitSlotPoly, eval_rename, eval_MLE_onePart]
  congr 1
  funext h
  have lt : 0 + h.val < 17 := by omega
  change x (wordBitSlot h) = EvalContext.coord x (0 + h.val)
  simp only [EvalContext.coord, lt, dite_true]
  exact congrArg x (Fin.ext (Nat.zero_add _).symm)

/-! ## The position chunks -/

/-- **The position chunk `Pos_δ`** as a position in `Layout.constraintChunks`, which lists the
bytecode chunks, then the RAM chunks, then `Pos₀` and `Pos₁`. -/
def positionChunk (widths : Layout.ChunkWidths) (δ : Fin 2) :
    Fin (Layout.constraintChunks widths).length :=
  ⟨(Layout.bytecodeChunks widths).length + (Layout.ramChunks widths).length + δ.val, by
    simp only [Layout.constraintChunks, List.length_append, List.length_cons, List.length_nil]
    omega⟩

/-- The position chunk `Pos_δ` has three digit bits. -/
theorem positionChunk_width (widths : Layout.ChunkWidths) (δ : Fin 2) :
    ((Layout.constraintChunks widths)[positionChunk widths δ]).2 = 3 := by
  fin_cases δ <;>
    simp [positionChunk, Layout.constraintChunks, List.getElem_append_right, Nat.add_assoc]

/-- **The slot of digit bit `h` of `Pos_δ`**: slot `6 + 3δ + h`, after the six bit slots.
`crates/binary-jolt-verifier/src/public/routes.rs::RouterSlots::pos_start` (lines 160-168) -/
def posDigitSlot (widths : Layout.ChunkWidths) (δ : Fin 2)
    (h : Fin ((Layout.constraintChunks widths)[positionChunk widths δ]).2) : Fin 17 :=
  ⟨6 + 3 * δ.val + h.val, by
    have := positionChunk_width widths δ
    have := h.isLt
    have := δ.isLt
    omega⟩

/-- Distinct digits of `Pos_δ` lie in distinct slots. -/
theorem posDigitSlot_injective (widths : Layout.ChunkWidths) (δ : Fin 2) :
    Function.Injective (posDigitSlot widths δ) := fun a b hab => by
  have := congrArg Fin.val hab
  simp only [posDigitSlot] at this
  exact Fin.ext (by omega)

/-- The digit slots of `Pos_δ` read at `x` are the slice `x_{6+3δ : 9+3δ}`. -/
theorem comp_posDigitSlot (widths : Layout.ChunkWidths) (δ : Fin 2) (x : Fin 17 → F128) :
    x ∘ posDigitSlot widths δ =
      slice x (6 + 3 * δ.val) ((Layout.constraintChunks widths)[positionChunk widths δ]).2 := by
  funext h
  change x (posDigitSlot widths δ h) = EvalContext.coord x (6 + 3 * δ.val + h.val)
  have lt : 6 + 3 * δ.val + h.val < 17 := (posDigitSlot widths δ h).isLt
  simp only [EvalContext.coord, lt, dite_true]
  rfl

variable (admitted : Admitted)

/-- **The restored digit vector of `Pos_δ` at cycle `j`**, indexed by the digit bits: the stored
indicators at the digits `v ≥ 1` and one plus their sum at digit zero (`Tables.mirrorChunk`). -/
def posDigits (bits : BitTable admitted) (δ : Fin 2) (j : Fin (2 ^ admitted.logT)) :
    (Fin ((Layout.constraintChunks admitted.widths)[positionChunk admitted.widths δ]).2 →
      Fin 2) → F128 :=
  mirrorFamily admitted.widths (fieldTable bits) (positionChunk admitted.widths δ)
    (finFunctionFinEquiv.symm j)

/-- **The mirror residual of `Pos_δ` at cycle `j` in the slot variables**: the one-hot mirror
residual `A(u) A(1 + u) - ∏_h u_h (1 + u_h)` of the digit vector (`OneHotMirror.mirrorResidual`),
where `A` is the multilinear extension of the digit vector, with digit bit `h` on slot
`6 + 3δ + h`. -/
def posMirrorPoly (bits : BitTable admitted) (δ : Fin 2) (j : Fin (2 ^ admitted.logT)) :
    MvPolynomial (Fin 17) F128 :=
  rename (posDigitSlot admitted.widths δ)
    (OneHotMirror.mirrorResidual (posDigits admitted bits δ j))

/-- The mirror polynomial has degree at most two in each slot variable. -/
theorem degreeOf_posMirrorPoly_le (bits : BitTable admitted) (δ : Fin 2)
    (j : Fin (2 ^ admitted.logT)) (i : Fin 17) :
    (posMirrorPoly admitted bits δ j).degreeOf i ≤ 2 :=
  degreeOf_rename_slots_le (posDigitSlot_injective _ δ)
    (OneHotMirror.degreeOf_mirrorResidual_le _) i

/-- **The mirror polynomial is zero exactly when the digit vector is one-hot**, by the one-hot
mirror identity (`OneHotMirror.mirror_iff`). -/
theorem posMirrorPoly_eq_zero_iff (bits : BitTable admitted) (δ : Fin 2)
    (j : Fin (2 ^ admitted.logT)) :
    posMirrorPoly admitted bits δ j = 0 ↔ ∃ v, ∀ w,
      Tables.mirrorChunk admitted.widths (fieldTable bits) (positionChunk admitted.widths δ) w j =
        if w = v then 1 else 0 := by
  rw [posMirrorPoly, map_eq_zero_iff _ (rename_injective _ (posDigitSlot_injective _ δ)),
    OneHotMirror.mirrorResidual, sub_eq_zero, OneHotMirror.mirror_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨finFunctionFinEquiv u, fun w => ?_⟩
    have := congrFun hu (finFunctionFinEquiv.symm w)
    simpa only [posDigits, mirrorFamily, OneHotMirror.indicator, Equiv.apply_symm_apply,
      Equiv.symm_apply_eq] using this
  · rintro ⟨v, hv⟩
    refine ⟨finFunctionFinEquiv.symm v, funext fun w => ?_⟩
    simp only [posDigits, mirrorFamily, OneHotMirror.indicator, Equiv.apply_symm_apply, hv,
      Equiv.eq_symm_apply]

/-- **The mirror polynomial at `x`** is the mirror residual at the digit point
`x_{6+3δ : 9+3δ}`. -/
theorem eval_posMirrorPoly (bits : BitTable admitted) (δ : Fin 2) (j : Fin (2 ^ admitted.logT))
    (x : Fin 17 → F128) :
    eval x (posMirrorPoly admitted bits δ j) =
      eval (slice x (6 + 3 * δ.val) _)
        (OneHotMirror.mirrorResidual (posDigits admitted bits δ j)) := by
  rw [posMirrorPoly, eval_rename, comp_posDigitSlot]

/-! ## The claims -/

/-- **The table of `EntryPc`** on the word bits: `entry_i + PC[i, 0]`. -/
def entrySlotTable (bits : BitTable admitted) : Fin (2 ^ 6) → F128 :=
  fun i => Tables.wordBit admitted.pub.entry i +
    Tables.pc admitted.widths (fieldTable bits) admitted.pub i
      ⟨0, Nat.two_pow_pos admitted.logT⟩

/-- **The table of `OutputsAgree`** on the word bits at RAM word `k`:
`IoMask[k] (RamFinal[k, i] + ValIo[k, i])`. -/
def outputSlotTable (bits : BitTable admitted) (k : Fin (2 ^ admitted.logKRam)) :
    Fin (2 ^ 6) → F128 :=
  fun i => Tables.ioMask admitted.widths admitted.pub k *
    (Tables.ramFinal admitted.widths (fieldTable bits) admitted.pub k i +
      Tables.valIo admitted.widths admitted.pub k i)

/-- **The position chunks are one-hot**: at every cycle `j`, the restored digit vector of `Pos₀`
and of `Pos₁` is the indicator vector of one digit. This is the part of `ChunksOneHot` on the two
position chunks. -/
def PosChunksOneHot (bits : BitTable admitted) : Prop :=
  ∀ (δ : Fin 2) (j : Fin (2 ^ admitted.logT)), ∃ v, ∀ w,
    Tables.mirrorChunk admitted.widths (fieldTable bits) (positionChunk admitted.widths δ) w j =
      if w = v then 1 else 0

/-- **The four claims that `router.slots` binds**: the first cycle fetches the entry PC
(`EntryPc`), the final RAM agrees with the public outputs (`OutputsAgree`), no store changes a
protected word (`ProtectedStoresKeep`), and the position chunks are one-hot
(`PosChunksOneHot`). -/
def DeferredSlotInvariants (bits : BitTable admitted) : Prop :=
  EntryPc admitted.widths (fieldTable bits) admitted.pub ∧
    Protocol.OutputsAgree admitted.widths (fieldTable bits) admitted.pub ∧
    ProtectedStoresKeep admitted.widths (fieldTable bits) admitted.pub admitted.protectedWords ∧
    PosChunksOneHot admitted bits

/-- **`EntryPc` read at `x`**: `lift(entry, p) = PC(p, 0)` at the bit point `p = x_{0:6}`. The
left side is the claimed value of the entry term of `memory.bytecode` and the right side is its
true value (`bytecodeTerm_entry_iff`). -/
def EntryAt (x : Fin 17 → F128) (bits : BitTable admitted) : Prop :=
  lift admitted.pub.entry (slice x 0 6) = mleAt (slice x 0 6) fun i =>
    Tables.pc admitted.widths (fieldTable bits) admitted.pub i
      ⟨0, Nat.two_pow_pos admitted.logT⟩

/-- **`OutputsAgree` read at `x`**: `IoMask(k) (RamFinal(k, p) + ValIo(k, p)) = 0` at every RAM
word `k`, at the bit point `p = x_{0:6}`, the claim `outputs` of `memory.read`. -/
def OutputsAt (x : Fin 17 → F128) (bits : BitTable admitted) : Prop :=
  ∀ k, outputResidual bits (slice x 0 6) k = 0

/-- **`ProtectedStoresKeep` read at `x`**: the protected-write residual `P(p, j)` vanishes at the
bit point `p = x_{0:6}` for every cycle `j`. -/
def ProtectedAtSlot (x : Fin 17 → F128) (bits : BitTable admitted) : Prop :=
  ∀ j, mleAt (slice x 0 6) (fun i => protectedResidual bits i j) = 0

/-- **`PosChunksOneHot` read at `x`**: the mirror residual of `Pos_δ` at every cycle `j` vanishes
at the digit point `x_{6+3δ : 9+3δ}`. -/
def PosMirrorAtSlot (x : Fin 17 → F128) (bits : BitTable admitted) : Prop :=
  ∀ (δ : Fin 2) (j : Fin (2 ^ admitted.logT)),
    eval (slice x (6 + 3 * δ.val) _)
      (OneHotMirror.mirrorResidual (posDigits admitted bits δ j)) = 0

/-- `EntryPc` says that its table vanishes, over a field of characteristic two. -/
theorem entryPc_iff (bits : BitTable admitted) :
    EntryPc admitted.widths (fieldTable bits) admitted.pub ↔
      ∀ i, entrySlotTable admitted bits i = 0 :=
  forall_congr' fun _ => eq_comm.trans CharTwo.add_eq_zero.symm

/-- `EntryAt x` says that the extension of the table of `EntryPc` vanishes at `x`. -/
theorem entryAt_iff_eval (x : Fin 17 → F128) (bits : BitTable admitted) :
    EntryAt admitted x bits ↔ eval x (bitSlotPoly (entrySlotTable admitted bits)) = 0 := by
  rw [eval_bitSlotPoly]
  change _ ↔ mleAt (slice x 0 6) (fun i => Tables.wordBit admitted.pub.entry i +
    Tables.pc admitted.widths (fieldTable bits) admitted.pub i
      ⟨0, Nat.two_pow_pos admitted.logT⟩) = 0
  rw [mleAt_add]
  exact CharTwo.add_eq_zero.symm

/-- `OutputsAt x` says that the extension of the table of `OutputsAgree` at every RAM word
vanishes at `x`. -/
theorem outputsAt_iff_eval (x : Fin 17 → F128) (bits : BitTable admitted) :
    OutputsAt admitted x bits ↔
      ∀ k, eval x (bitSlotPoly (outputSlotTable admitted bits k)) = 0 :=
  forall_congr' fun k => by
    rw [eval_bitSlotPoly]
    change _ ↔ mleAt (slice x 0 6) (fun i => Tables.ioMask admitted.widths admitted.pub k *
      (Tables.ramFinal admitted.widths (fieldTable bits) admitted.pub k i +
        Tables.valIo admitted.widths admitted.pub k i)) = 0
    rw [mleAt_const_mul, outputResidual]

/-- `ProtectedAtSlot x` says that the extension of the protected-write residual at every cycle
vanishes at `x`. -/
theorem protectedAtSlot_iff_eval (x : Fin 17 → F128) (bits : BitTable admitted) :
    ProtectedAtSlot admitted x bits ↔
      ∀ j, eval x (bitSlotPoly fun i => protectedResidual bits i j) = 0 :=
  forall_congr' fun _ => by rw [eval_bitSlotPoly]

/-- `PosMirrorAtSlot x` says that every mirror polynomial of the position chunks vanishes at
`x`. -/
theorem posMirrorAtSlot_iff_eval (x : Fin 17 → F128) (bits : BitTable admitted) :
    PosMirrorAtSlot admitted x bits ↔
      ∀ i : Fin 2 × Fin (2 ^ admitted.logT),
        eval x (posMirrorPoly admitted bits i.1 i.2) = 0 := by
  simp only [PosMirrorAtSlot, Prod.forall, eval_posMirrorPoly]

end BinaryJoltQed.Piop.Stages
