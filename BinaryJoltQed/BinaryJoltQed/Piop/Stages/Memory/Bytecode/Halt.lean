import BinaryJoltQed.Protocol.SheetReading
import BinaryJoltQed.Verifier.Stages.Memory.Bytecode.Halt

/-!
# The packed halt term of `memory.bytecode` for a committed program

With a public program the verifier reads the final row `f` and checks that it is the halt that
the statement's panic bit claims (`check_public_halt`). With a committed program it cannot read
rows, and `check_public_halt` does nothing
(`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:332-356`, which returns at
lines 330-332 when the program has no public rows). Instead the batch of `memory.bytecode` tests
the halt itself: the membership term `γ_κ eq(f, a) ∑_y col_y(a)` of the public batch becomes
`γ_κ eq(f, a) H(c)`, where `c` are the 256 bytecode columns at the address point `a`, which the
prover sends, and `H` is one linear form of them (`with_halt_check`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:188-191`, called at
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:310-316`).

`H` sums the lanes of `HaltSuccessor::columns`
(`crates/binary-jolt-verifier/src/public/bytecode/halt.rs:88-111`), each times the field element
of a 64-bit coefficient (`HaltSuccessor::coefficient`, `halt.rs:67-74`, embedded by
`BytecodeReadAddress::halt_coefficient`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:93-95`):

* the selector lane of the halt variant (`SUCCESS` for `panic = 0`, `EBREAK` for `panic = 1`),
  with coefficient `1`, added without a product (the `code == 0` case of `expected_in`,
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:361-365`);
* the 32 low immediate lanes, lane `138 + i` with coefficient `2^(i+1)`;
* the 31 `rs1` lanes and the 31 `rs2` lanes of names `n = 1 … 31`, with coefficient `n · 2^33`.

Field addition is the XOR of coordinates, so on a Boolean row `H` is the field element of the
64-bit word `[halt] ⊕ 2 imm_{<32} ⊕ 2^33 (rs1 ⊕ rs2)` that Rust's public check compares with one
(`HaltSuccessor::matches_encoded`, `halt.rs:113-119`, which sums the lanes in `packed`,
`halt.rs:122-133`). On an arbitrary Boolean row `H = 1` does not mean that the row halts: `H`
reads no other variant lane, and two set `rs1` lanes can cancel an `rs2` lane. On a valid row of the
packed sheet of encoded rows (`RowsEncoded`), one variant lane and at most one name lane of each
register are set, and there `H = 1` is exactly the halt. `RowsEncoded` also admits invalid rows (the
holes and the padding of the table); their lanes are all zero, so `H = 0` there and no invalid row
passes (`committedHaltTerm_sheetRow_eq_one_iff`). For an admitted program, at the final row, this is
`FinalRowHalts` (`committedHaltTerm_eq_one_iff_halts`).

## Main definitions

* `haltOperandShift`, `haltCoefficientWord`, `haltCoefficient`: the coefficient of a lane code.
* `haltSelector`: the selector position of the halt variant.
* `haltRegister`: the register part `n · 2^33` of the halt term for name `n`.
* `committedHaltTerm`: the halt term `H` of 256 columns.
* `coordBit`: coordinate `j` of a field element, as an additive map to `ZMod 2`.

## Main statements

* `rv64i_selector_haltVariant`: `haltSelector` is the RV64I selector of the halt variant.
* `haltWord_eq_one_iff`: the halt word of a valid packed row is one exactly when the variant is
  the halt variant, the low immediate word is zero and the source register names agree.
* `committedHaltTerm_sheetRow_eq_one_iff`: on an encoded packed row, `H = 1` exactly when the
  row is valid, selects the halt variant, has a zero low immediate word and equal source register
  names.
* `committedHaltTerm_eq_one_iff_halts`: for an admitted program, `H` of the packed final row is
  one exactly when `FinalRowHalts` holds.
-/

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.Tables (PublicRows ofBool)
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## The halt term -/

/-- **The bit where the register part of a coefficient starts**: one bit for the halt lane and 32
for the low immediate word.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::OPERANDS_SHIFT` (line 18) -/
def haltOperandShift : ℕ := 33

/-- **The coefficient of lane code `code`** as a 64-bit word: `2^code` below 33 (code 0 is the
halt lane, codes 1 to 32 the immediate bits), and `(code - 32) · 2^33` for the register lane of
name `code - 32`. `crates/binary-jolt-verifier/src/public/bytecode/halt.rs:67-74`
(`HaltSuccessor::coefficient`) -/
def haltCoefficientWord (code : ℕ) : BitVec 64 :=
  if code < haltOperandShift then BitVec.twoPow 64 code
  else BitVec.ofNat 64 (code - haltOperandShift + 1) <<< haltOperandShift

/-- **The coefficient of lane code `code`** as a field element: the element whose low 64
coordinates are the bits of `haltCoefficientWord code`. This is not the cast from `ℕ`, which in
characteristic two keeps only the parity.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:93-95`
(`halt_coefficient`) -/
def haltCoefficient (code : ℕ) : F128 :=
  BF128Ghash.ofBitVec ((haltCoefficientWord code).setWidth 128)

/-- **The selector position of the halt variant** that `panic` claims: `EBREAK` (position 37) for
`panic = 1` and `SUCCESS` (position 44) for `panic = 0`, which is also its lane.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs:31-37` (`HaltSuccessor::variant`) -/
def haltSelector (panic : Bool) : ℕ := if panic then 37 else 44

/-- The halt variant is one of the 45 variant lanes. -/
theorem haltSelector_lt (panic : Bool) : haltSelector panic < 45 := by
  cases panic <;> decide

/-- **`haltSelector` is the RV64I selector of the halt variant**, Rust's
`configuration.selector(Self::variant(panic))` at
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs:94-96`. -/
theorem rv64i_selector_haltVariant (panic : Bool) :
    Configuration.rv64i.selector (haltVariant panic) = some (haltSelector panic) := by
  cases panic <;> decide

/-- **The packed halt term** `H(c)` of the 256 columns `c`: the selector lane of the halt variant,
plus the low immediate lanes `138 + i` times `2^(i+1)`, plus the `rs1` lanes `45 + i` and the
`rs2` lanes `76 + i` of name `i + 1` times `(i + 1) · 2^33`, in the order of Rust's lane list.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs:88-111` (`HaltSuccessor::columns`),
summed by `crates/binary-jolt-verifier/src/claims/bytecode_read.rs:491-515` (`output_value`) and
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs:517-530` (`membership`) -/
def committedHaltTerm (panic : Bool) (cols : Fin 256 → F128) : F128 :=
  cols ⟨haltSelector panic, by have := haltSelector_lt panic; omega⟩ +
    ∑ i : Fin 32, cols ⟨138 + i.val, by omega⟩ * haltCoefficient (i.val + 1) +
    ∑ i : Fin 31, cols ⟨45 + i.val, by omega⟩ * haltCoefficient (haltOperandShift + i.val) +
    ∑ i : Fin 31, cols ⟨76 + i.val, by omega⟩ * haltCoefficient (haltOperandShift + i.val)

/-- The coefficient of the register lane of name `n + 1` is `(n + 1) · 2^33`. -/
theorem haltCoefficientWord_register (n : ℕ) :
    haltCoefficientWord (haltOperandShift + n) = BitVec.ofNat 64 (n + 1) <<< 33 := by
  simp only [haltCoefficientWord, haltOperandShift, Nat.not_lt.mpr (Nat.le_add_right 33 n),
    ite_false, Nat.add_sub_cancel_left]

/-! ## Coordinates -/

/-- **Coordinate `j` of a field element**, as an element of `ZMod 2`. It is additive because field
addition is the XOR of coordinates. -/
def coordBit (j : ℕ) : F128 →+ ZMod 2 where
  toFun x := ofBool (x.toBitVec.getLsbD j)
  map_zero' := by simp only [BF128Ghash.toBitVec_zero, BitVec.getLsbD_zero, ofBool, ite_false,
    Bool.false_eq_true]
  map_add' x y := by
    simp only [BF128Ghash.toBitVec_add, BitVec.getLsbD_xor, Tables.ofBool_xor]

/-- The coordinates of `ofBitVec w` are the bits of `w`. -/
theorem coordBit_ofBitVec (j : ℕ) (w : BitVec 128) :
    coordBit j (BF128Ghash.ofBitVec w) = ofBool (w.getLsbD j) :=
  congrArg (fun v : BitVec 128 => (ofBool (v.getLsbD j) : ZMod 2)) (BF128Ghash.toBitVec_ofBitVec w)

/-- A Boolean factor comes out of a coordinate. -/
theorem coordBit_ofBool_mul (j : ℕ) (b : Bool) (y : F128) :
    coordBit j (ofBool b * y) = ofBool b * coordBit j y := by
  cases b <;> simp only [ofBool, ite_true, ite_false, Bool.false_eq_true, one_mul, zero_mul,
    map_zero]

/-- The coordinates of a Boolean field element: coordinate 0 is the bit, the others are zero. -/
theorem coordBit_ofBool (j : ℕ) (b : Bool) :
    coordBit j (ofBool b) = ofBool (b && decide (j = 0)) := by
  cases b
  · exact (map_zero (coordBit j)).trans rfl
  · change ofBool ((1 : F128).toBitVec.getLsbD j) = _
    rw [BF128Ghash.toBitVec_one, BitVec.getLsbD_one]
    rfl

/-- `ofBool` into `ZMod 2` is injective. -/
theorem ofBool_zmod_inj {a b : Bool} (h : (ofBool a : ZMod 2) = ofBool b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **A field element is one exactly when its coordinates are those of one.** -/
theorem eq_one_iff_coordBit (x : F128) :
    x = 1 ↔ ∀ j < 128, coordBit j x = ofBool (decide (j = 0)) := by
  refine ⟨fun h j _ => ?_, fun h => BF128Ghash.toBitVec_injective (BitVec.eq_of_getLsbD_eq
    fun j hj => ?_)⟩
  · subst h
    exact coordBit_ofBool j true
  · rw [BF128Ghash.toBitVec_one, BitVec.getLsbD_one]
    exact ofBool_zmod_inj (h j hj)

/-- The coordinates of an immediate coefficient: `2^(i+1)` has the single bit `i + 1`. -/
theorem coordBit_haltCoefficient_imm (j : ℕ) (i : Fin 32) :
    coordBit j (haltCoefficient (i.val + 1)) = ofBool (decide (i.val + 1 = j)) := by
  have small : i.val + 1 < haltOperandShift := by simp only [haltOperandShift]; omega
  rw [haltCoefficient, coordBit_ofBitVec, haltCoefficientWord]
  simp only [small, ↓reduceIte]
  congr 1
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_twoPow]
  by_cases e : i.val + 1 = j
  · subst e
    simp only [show i.val + 1 < 128 by omega, show i.val + 1 < 64 by omega, decide_true,
      Bool.and_self]
  · simp only [e, decide_false, Bool.and_false]

/-- **The immediate part of the halt term on a Boolean row**: coordinate `j` is bit `j - 1` of the
word for `1 ≤ j ≤ 32` and zero otherwise. -/
theorem coordBit_immPart (j : ℕ) (w : BitVec 64) :
    coordBit j (∑ i : Fin 32, ofBool (w.getLsbD i.val) * haltCoefficient (i.val + 1)) =
      if 1 ≤ j ∧ j ≤ 32 then ofBool (w.getLsbD (j - 1)) else 0 := by
  simp only [map_sum, coordBit_ofBool_mul, coordBit_haltCoefficient_imm]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j - 1, by omega⟩ (fun i _ hi => ?_) (by simp only [Finset.mem_univ,
      not_true_eq_false, false_imp_iff])]
    · simp only [show j - 1 + 1 = j by omega, decide_true, ofBool, ite_true, mul_one]
    · have : i.val + 1 ≠ j := fun e => hi (Fin.ext (by simp only; omega))
      simp only [this, decide_false, ofBool, ite_false, Bool.false_eq_true, mul_zero]
  · exact Finset.sum_eq_zero fun i _ => by
      simp only [show i.val + 1 ≠ j by omega, decide_false, ofBool, ite_false, Bool.false_eq_true,
        mul_zero]

/-- **The register part of the halt term for name `r`**, `r · 2^33`, which is zero for `x0`. -/
def haltRegister (r : Fin (2 ^ 5)) : F128 :=
  BF128Ghash.ofBitVec ((BitVec.ofNat 64 r.val <<< haltOperandShift).setWidth 128)

/-- **On the one-hot lanes of register `r`, the register part of the halt term is `r · 2^33`**:
only the lane of name `r` is set, and there is none for `x0`. -/
theorem registerSum_indicator (r : Fin (2 ^ 5)) :
    ∑ i : Fin 31, ofBool (decide ((⟨i.val + 1, by omega⟩ : Fin (2 ^ 5)) = r)) *
        haltCoefficient (haltOperandShift + i.val) = haltRegister r := by
  obtain ⟨n, hn⟩ := r
  cases n with
  | zero =>
    refine (Finset.sum_eq_zero fun i _ => ?_).trans (BF128Ghash.toBitVec_injective ?_).symm
    · simp only [Fin.mk.injEq, Nat.add_one_ne_zero, decide_false, ofBool, ite_false,
        Bool.false_eq_true, zero_mul]
    · simp only [haltRegister, BF128Ghash.toBitVec_ofBitVec, BF128Ghash.toBitVec_zero,
        BitVec.zero_shiftLeft, BitVec.setWidth_zero]
  | succ n =>
    rw [Finset.sum_eq_single ⟨n, by omega⟩ (fun i _ hi => ?_) (by simp only [Finset.mem_univ,
      not_true_eq_false, false_imp_iff])]
    · simp only [decide_true, ofBool, ite_true, one_mul, haltCoefficient, haltRegister]
      rw [haltCoefficientWord_register]
      rfl
    · have : (⟨i.val + 1, by omega⟩ : Fin (2 ^ 5)) ≠ ⟨n + 1, hn⟩ :=
        fun e => hi (Fin.ext (by simpa only [Fin.mk.injEq, Nat.add_right_cancel_iff] using e))
      simp only [this, decide_false, ofBool, ite_false, Bool.false_eq_true, zero_mul]

/-- The coordinates of the register part: bit `j - 33` of the name, for `33 ≤ j < 64`. -/
theorem coordBit_haltRegister (j : ℕ) (r : Fin (2 ^ 5)) :
    coordBit j (haltRegister r) =
      ofBool (decide (33 ≤ j) && decide (j < 64) && r.val.testBit (j - 33)) := by
  rw [haltRegister, coordBit_ofBitVec]
  congr 1
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    haltOperandShift]
  by_cases h : j < 64
  · have h128 : j < 128 := by omega
    have hs : j - 33 < 64 := by omega
    by_cases h33 : 33 ≤ j
    · have : ¬ j < 33 := by omega
      simp only [h128, h, hs, h33, this, decide_true, decide_false, Bool.not_false,
        Bool.true_and]
    · have : j < 33 := by omega
      simp only [h128, h, h33, this, decide_true, decide_false, Bool.not_true, Bool.false_and,
        Bool.and_false]
  · simp only [h, decide_false, Bool.and_false, Bool.false_and]

/-- `ofBool false` is zero in `ZMod 2`. -/
private theorem ofBool_false_zmod : (ofBool false : ZMod 2) = 0 := rfl

/-- Two Booleans whose embeddings add to zero in `ZMod 2` are equal. -/
private theorem eq_of_ofBool_add_eq_zero {a b : Bool} (h : (ofBool a : ZMod 2) + ofBool b = 0) :
    a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **The halt word of a valid packed row is one** exactly when the row's variant `q` is the halt
selector `s`, the low 32 immediate bits are zero and the two source register names agree. The
halt bit sits on coordinate 0 and the immediate part on coordinates 1 to 32; the two register
parts share coordinates 33 to 37, where their sum is zero exactly when the names are equal. -/
theorem haltWord_eq_one_iff (s q : Fin (2 ^ 6)) (w : BitVec 64) (r₁ r₂ : Fin (2 ^ 5)) :
    ofBool (decide (s = q)) +
        ∑ i : Fin 32, ofBool (w.getLsbD i.val) * haltCoefficient (i.val + 1) +
        haltRegister r₁ + haltRegister r₂ = 1 ↔
      s = q ∧ w.setWidth 32 = 0#32 ∧ r₁ = r₂ := by
  rw [eq_one_iff_coordBit]
  simp only [map_add, coordBit_ofBool, coordBit_immPart, coordBit_haltRegister]
  constructor
  · intro H
    refine ⟨?_, BitVec.eq_of_getLsbD_eq fun t ht => ?_, Fin.ext (Nat.eq_of_testBit_eq fun t => ?_)⟩
    · have h := H 0 (by omega)
      simp only [decide_true, Bool.and_true, show ¬ (1 ≤ 0 ∧ 0 ≤ 32) by omega, ite_false,
        add_zero, show ¬ 33 ≤ 0 by omega, decide_false, Bool.false_and, ofBool_false_zmod] at h
      exact of_decide_eq_true (ofBool_zmod_inj h)
    · have h := H (t + 1) (by omega)
      simp only [Nat.add_one_ne_zero, decide_false, Bool.and_false, ofBool_false_zmod,
        zero_add, Nat.le_add_left, show t + 1 ≤ 32 by omega, and_self, ite_true,
        Nat.add_sub_cancel, show ¬ 33 ≤ t + 1 by omega, Bool.false_and, add_zero] at h
      have bit := ofBool_zmod_inj (h.trans ofBool_false_zmod.symm)
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, bit, Bool.and_false]
    · by_cases ht : t < 5
      · have h := H (33 + t) (by omega)
        simp only [show ¬ 33 + t = 0 by omega, decide_false, Bool.and_false, ofBool_false_zmod,
          zero_add, show ¬ (1 ≤ 33 + t ∧ 33 + t ≤ 32) by omega, ite_false,
          Nat.le_add_right, show 33 + t < 64 by omega, decide_true, Bool.true_and,
          Nat.add_sub_cancel_left] at h
        exact eq_of_ofBool_add_eq_zero h
      · have big (r : Fin (2 ^ 5)) : r.val < 2 ^ t :=
          lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow (big r₁), Nat.testBit_lt_two_pow (big r₂)]
  · rintro ⟨rfl, hw, rfl⟩ j _
    rw [add_assoc _ (ofBool _) (ofBool _), CharTwo.add_self_eq_zero, add_zero]
    simp only [decide_true, Bool.true_and]
    split_ifs with h
    · have bit := congrArg (fun v : BitVec 32 => v.getLsbD (j - 1)) hw
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, show j - 1 < 32 by omega,
        decide_true, Bool.true_and] at bit
      rw [bit, ofBool_false_zmod, add_zero]
    · rw [add_zero]

/-! ## The halt term on encoded rows -/

section Rows

variable {a b : ℕ} (lowestAddress : BitVec 64) (pub : PublicRows a b)

/-- On a valid row, a variant lane of the packed row is the row's variant indicator. -/
theorem packedSheet_variantLane {k : Fin (2 ^ b)} (hv : pub.valid k = true) (y : ℕ)
    (hy : y < 45) :
    packedSheet lowestAddress pub k ⟨y, by omega⟩ =
      pub.variant k ⟨y, by simp only [Nat.reducePow]; omega⟩ := by
  simp only [packedSheet_eq, hv, Bool.true_and, hy, ↓reduceDIte]

/-- On a valid row, lane `138 + i` of the packed row is bit `i` of the immediate. -/
theorem packedSheet_immLane {k : Fin (2 ^ b)} (hv : pub.valid k = true) (i : Fin 32) :
    packedSheet lowestAddress pub k ⟨138 + i.val, by omega⟩ = (pub.imm k).getLsbD i.val := by
  simp only [packedSheet_eq, hv, Bool.true_and, show ¬ 138 + i.val < 45 by omega,
    show ¬ 138 + i.val < 76 by omega, show ¬ 138 + i.val < 107 by omega,
    show ¬ 138 + i.val < 138 by omega, show 138 + i.val < 170 by omega, ↓reduceDIte,
    ↓reduceIte, Nat.add_sub_cancel_left]

/-- On a valid row, lane `45 + i` of the packed row is the `rs1` indicator of name `i + 1`. -/
theorem packedSheet_rs1Lane {k : Fin (2 ^ b)} (hv : pub.valid k = true) (i : Fin 31) :
    packedSheet lowestAddress pub k ⟨45 + i.val, by omega⟩ = pub.rs1Ra k ⟨i.val + 1, by omega⟩ := by
  simp only [packedSheet_eq, hv, Bool.true_and, show ¬ 45 + i.val < 45 by omega,
    show 45 + i.val < 76 by omega, ↓reduceDIte]
  exact congrArg _ (Fin.ext (by simp only; omega))

/-- On a valid row, lane `76 + i` of the packed row is the `rs2` indicator of name `i + 1`. -/
theorem packedSheet_rs2Lane {k : Fin (2 ^ b)} (hv : pub.valid k = true) (i : Fin 31) :
    packedSheet lowestAddress pub k ⟨76 + i.val, by omega⟩ = pub.rs2Ra k ⟨i.val + 1, by omega⟩ := by
  simp only [packedSheet_eq, hv, Bool.true_and, show ¬ 76 + i.val < 45 by omega,
    show ¬ 76 + i.val < 76 by omega, show 76 + i.val < 107 by omega, ↓reduceDIte]
  exact congrArg _ (Fin.ext (by simp only; omega))

/-- **The halt term of a valid packed row** with variant `q` and source registers `r₁`, `r₂`:
the halt bit, the immediate part and the two register parts. -/
theorem committedHaltTerm_validRow (panic : Bool) {k : Fin (2 ^ b)} (hv : pub.valid k = true)
    {q : Fin (2 ^ 6)} (hq : ∀ q', pub.variant k q' = decide (q' = q)) {r₁ r₂ : Fin (2 ^ 5)}
    (h₁ : ∀ u, pub.rs1Ra k u = decide (u = r₁)) (h₂ : ∀ u, pub.rs2Ra k u = decide (u = r₂)) :
    committedHaltTerm panic (sheetRow lowestAddress pub k) =
      ofBool (decide ((⟨haltSelector panic, by have := haltSelector_lt panic; omega⟩ :
          Fin (2 ^ 6)) = q)) +
        ∑ i : Fin 32, ofBool ((pub.imm k).getLsbD i.val) * haltCoefficient (i.val + 1) +
        haltRegister r₁ + haltRegister r₂ := by
  simp only [committedHaltTerm, sheetRow,
    packedSheet_variantLane lowestAddress pub hv _ (haltSelector_lt panic), hq,
    packedSheet_immLane lowestAddress pub hv, packedSheet_rs1Lane lowestAddress pub hv, h₁,
    packedSheet_rs2Lane lowestAddress pub hv, h₂, registerSum_indicator]

/-- **On an encoded packed row the halt term is one exactly when the row halts**: the row is
valid, selects the halt variant that `panic` claims, has zero low 32 immediate bits, and its two
source register indicators have equal name XORs (`registerXor`). An invalid row is zero, so its
halt term is zero. -/
theorem committedHaltTerm_sheetRow_eq_one_iff (h : RowsEncoded lowestAddress pub) (panic : Bool)
    (k : Fin (2 ^ b)) :
    committedHaltTerm panic (sheetRow lowestAddress pub k) = 1 ↔
      pub.valid k = true ∧
        pub.variant k ⟨haltSelector panic, by have := haltSelector_lt panic; omega⟩ = true ∧
        (pub.imm k).setWidth 32 = 0#32 ∧ registerXor (pub.rs1Ra k) = registerXor (pub.rs2Ra k) := by
  cases hv : pub.valid k
  · have zero (y : Fin 256) : sheetRow (R := F128) lowestAddress pub k y = 0 := by
      simp only [sheetRow, packedSheet_eq, hv, Bool.false_and]
      rfl
    simp only [zero, committedHaltTerm, zero_mul, Finset.sum_const_zero, add_zero, zero_ne_one,
      Bool.false_eq_true, false_and]
  · obtain ⟨q, -, -, hq, -⟩ := h.kinds k hv
    obtain ⟨r₁, r₂, -, h₁, h₂, -⟩ := h.registers k hv
    rw [committedHaltTerm_validRow lowestAddress pub panic hv hq h₁ h₂, haltWord_eq_one_iff,
      funext h₁, funext h₂, registerXor_indicator, registerXor_indicator, hq]
    simp only [decide_eq_true_eq, true_and]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun e => e ▸ rfl, fun e => Fin.ext ?_⟩)
    have := congrArg BitVec.toNat e
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] using this

end Rows

/-- The halt variant sits at `haltSelector` in the RV64I variant list. -/
theorem rv64i_variants_haltSelector (panic : Bool) :
    Configuration.rv64i.variants[haltSelector panic]? = some (haltVariant panic) := by
  cases panic <;> rfl

/-- The halt variant sits only at `haltSelector`: the variant list has no duplicates. -/
theorem eq_haltSelector_of_variants {panic : Bool} {n : ℕ}
    (h : Configuration.rv64i.variants[n]? = some (haltVariant panic)) : n = haltSelector panic := by
  obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hs, e'⟩ := List.getElem?_eq_some_iff.mp (rv64i_variants_haltSelector panic)
  exact ((Configuration.variants_nodup _).getElem_inj_iff).mp (e.trans e'.symm)

/-- **The halt term of the final row is one exactly when the final row halts**
(`FinalRowHalts`), for an admitted program whose final PC indexes row `f`. The admitted rows are
encoded (`Admitted.encoded`) and their PC range fits (`Admitted.pcRange`). Without the encoding
the forward direction fails: the halt term reads no variant lane other than the halt's. -/
theorem committedHaltTerm_eq_one_iff_halts (admitted : Admitted)
    {f : Fin (2 ^ admitted.logKBytecode)} (hf : admitted.pub.finalRow = some f) :
    committedHaltTerm admitted.statement.panic
        (sheetRow admitted.lowestAddress.toBitVec admitted.pub f) = 1 ↔
      FinalRowHalts admitted.widths admitted.pub admitted.statement.panic := by
  rw [committedHaltTerm_sheetRow_eq_one_iff _ _ admitted.encoded]
  constructor
  · rintro ⟨hv, hs, hi, hr⟩
    exact ⟨admitted.pcRange, f, hf, hv, ⟨_, hs, rv64i_variants_haltSelector _⟩, hi, hr⟩
  · rintro ⟨-, f', hf', hv, ⟨q', hq', hvar⟩, hi, hr⟩
    obtain rfl : f' = f := Option.some.inj (hf'.symm.trans hf)
    refine ⟨hv, ?_, hi, hr⟩
    obtain ⟨q, -, -, hq, -⟩ := admitted.encoded.kinds f' hv
    have e₁ : q' = q := of_decide_eq_true ((hq q').symm.trans hq')
    have e₂ : q'.val = haltSelector admitted.statement.panic := eq_haltSelector_of_variants hvar
    rw [hq, decide_eq_true_eq, ← e₁]
    exact Fin.ext e₂.symm

end BinaryJoltQed.Piop.Stages
