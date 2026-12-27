import BinaryJoltQed.Piop.Composition.Full.Program.Encodes
import BinaryJoltQed.Piop.Memory.Bytecode.Defs.Committed
import BinaryJoltQed.Protocol.Bytecode

/-!
# The halt test on a stored bytecode row

Rust's halt test on a committed program asks that the packed halt word of the final row is 1.
The word XORs one coefficient per set lane of `haltLanes`. The halt variant's lane has
coefficient 1. Bit `i` of the low immediate word has coefficient `2^(i+1)`. The `rs1` and `rs2`
lanes of register name `u` have coefficient `u · 2^33`.

On the packed row of a stored bytecode row (`StoresRow`), the variant selector is one-hot and
each register field sets at most one name lane. This module proves what the test then gives:
the row's variant is the claimed halt, its low 32 immediate bits are zero, and its `rs1` and
`rs2` names agree.

The proof reads the word one bit at a time. Bit 0 is the halt lane. Bits 1 to 32 are the
immediate bits. Bits 33 to 37 are the XOR of the bits of the two register names.

## Main definitions

* `haltBit`: bit `j` of one lane's contribution to the word.
* `selectorLanes`, `immLanes`, `rs1Lanes`, `rs2Lanes`: the four parts of `haltLanes`.

## Main results

* `getLsbD_packedHaltWord`: bit `j` of the word is the XOR of `haltBit` over the lanes.
* `foldr_xor_false`, `foldr_xor_single`: XOR folds with no set term or with one.
* `laneBit_variant`, `laneBit_rs1`, `laneBit_rs2`, `laneBit_imm`: the lane positions of the
  packed sheet.
* `getLsbD_packedHaltWord_zero`, `getLsbD_packedHaltWord_imm`, `getLsbD_packedHaltWord_reg`:
  the three groups of bits of the word.
* `halt_of_packedHaltWord`: the halt test on a stored row gives the halt fields.
* `Encodes.halt_fields_of_packedHaltWord`: the same on a row of a committed table that encodes a
  program. The program lists an instruction at the row's PC. Its lowered row has the halt
  variant, a zero low immediate word and equal `rs1` and `rs2` names. The lemma does not say
  that the instruction is the selected halt. That needs the inversion of lowering for the
  instruction set, stated for any set as `LowersHaltsOnly` in `Program/Statements.lean`.
-/

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (BytecodeRow Configuration Variant)
open BinaryJoltQed.Protocol (haltVariant)
open BinaryJoltQed.Protocol.Configured (laneLayout variantCount variantCount_le variantCount_eq
  packedSheet)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Piop.Memory.Bytecode (packedHaltWord haltLanes haltCoefficientWord laneBit
  haltOperandShift)
open BinaryJoltQed.Constraints.Run (StoresRow)

variable {a b : ℕ}

/-! ### Bits of the halt word -/

/-- Bit `j` of the contribution of `lane` to the halt word: the lane is set in `bits`, and bit
`j` of its coefficient is set. Read `lane` as a pair of a column and a coefficient code. -/
def haltBit (bits : Fin 256 → Bool) (j : ℕ) (lane : ℕ × ℕ) : Bool :=
  laneBit bits lane.1 && (haltCoefficientWord lane.2).testBit j

/-- Bit `j < 128` of an XOR fold of coefficient words is the XOR fold of their bits `j`. -/
theorem getLsbD_haltFold (bits : Fin 256 → Bool) (l : List (ℕ × ℕ)) (acc : BitVec 128) {j : ℕ}
    (hj : j < 128) :
    (l.foldr (fun lane acc => if laneBit bits lane.1 then
        BitVec.ofNat 128 (haltCoefficientWord lane.2) ^^^ acc else acc) acc).getLsbD j =
      l.foldr (fun lane x => haltBit bits j lane ^^ x) (acc.getLsbD j) := by
  induction l with
  | nil => rfl
  | cons lane l ih =>
    simp only [List.foldr_cons]
    by_cases h : laneBit bits lane.1 = true
    · rw [if_pos h, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, ih]
      simp [haltBit, h, hj]
    · rw [if_neg h, ih]
      simp only [Bool.not_eq_true] at h
      simp [haltBit, h]

/-- **Bit `j` of the packed halt word.** For `j < 128` it is the XOR of `haltBit bits j` over
the lanes of `haltLanes`.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::matches_encoded` -/
theorem getLsbD_packedHaltWord (cfg : Configuration) (panic : Bool) (bits : Fin 256 → Bool)
    {j : ℕ} (hj : j < 128) :
    (packedHaltWord cfg panic bits).getLsbD j =
      (haltLanes cfg panic).foldr (fun lane x => haltBit bits j lane ^^ x) false := by
  have hz : (0 : BitVec 128).getLsbD j = false := by simp
  unfold packedHaltWord
  rw [getLsbD_haltFold bits _ 0 hj, hz]

/-! ### XOR folds -/

/-- An XOR fold whose terms are all `false` returns its start value. -/
theorem foldr_xor_false {α : Type*} (g : α → Bool) (l : List α) (init : Bool)
    (h : ∀ x ∈ l, g x = false) : l.foldr (fun x acc => g x ^^ acc) init = init := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.foldr_cons]
    rw [h y (by simp), ih fun x hx => h x (by simp [hx])]
    simp

/-- **An XOR fold with at most one set term.** Let term `i < m` be `c` when `i + 1 = r` and
`false` otherwise. Then the fold over `i < m` is `c` XOR the start value when `1 ≤ r ≤ m`, and
the start value otherwise. Read `r` as a one-based position, so `r = 0` sets no term. -/
theorem foldr_xor_single {α : Type*} (φ : ℕ → α) (g : α → Bool) (r : ℕ) (c : Bool) :
    ∀ (m : ℕ) (init : Bool), (∀ i < m, g (φ i) = (decide (i + 1 = r) && c)) →
      ((List.range m).map φ).foldr (fun x acc => g x ^^ acc) init =
        ((decide (r ≠ 0 ∧ r ≤ m) && c) ^^ init)
  | 0, init, _ => by
    rw [decide_eq_false (by omega : ¬(r ≠ 0 ∧ r ≤ 0))]
    simp
  | m + 1, init, h => by
    rw [List.range_succ, List.map_append, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [foldr_xor_single φ g r c m _ (fun i hi => h i (by omega)), h m (by omega)]
    by_cases hr : r = m + 1
    · subst hr
      rw [decide_eq_false (by omega : ¬(m + 1 ≠ 0 ∧ m + 1 ≤ m)),
        decide_eq_true (rfl : m + 1 = m + 1),
        decide_eq_true (by omega : m + 1 ≠ 0 ∧ m + 1 ≤ m + 1)]
      simp
    · have h2 : (r ≠ 0 ∧ r ≤ m + 1) ↔ (r ≠ 0 ∧ r ≤ m) := by omega
      rw [decide_eq_false (fun e : m + 1 = r => hr e.symm),
        show decide (r ≠ 0 ∧ r ≤ m + 1) = decide (r ≠ 0 ∧ r ≤ m) from decide_eq_decide.mpr h2]
      simp

/-! ### The four parts of the halt lanes -/

/-- The halt variant's selector lane, with code 0, if the configuration has that variant. -/
def selectorLanes (cfg : Configuration) (panic : Bool) : List (ℕ × ℕ) :=
  ((cfg.selector (haltVariant panic)).map fun offset => (offset, 0)).toList

/-- The 32 low immediate lanes, with codes 1 to 32. -/
def immLanes (cfg : Configuration) : List (ℕ × ℕ) :=
  (List.range 32).map fun i => ((laneLayout cfg).immLow + i, i + 1)

/-- The `rs1` lanes of names 1 to 31, with codes `33 + name - 1`. -/
def rs1Lanes (cfg : Configuration) : List (ℕ × ℕ) :=
  (List.range 31).map fun i => ((laneLayout cfg).rs1 + i, haltOperandShift + i)

/-- The `rs2` lanes of names 1 to 31, with codes `33 + name - 1`. -/
def rs2Lanes (cfg : Configuration) : List (ℕ × ℕ) :=
  (List.range 31).map fun i => ((laneLayout cfg).rs2 + i, haltOperandShift + i)

/-- `haltLanes` is the four parts in order. -/
theorem haltLanes_eq (cfg : Configuration) (panic : Bool) :
    haltLanes cfg panic = selectorLanes cfg panic ++ immLanes cfg ++ rs1Lanes cfg ++ rs2Lanes cfg :=
  rfl

/-- The coefficient of the immediate code `i + 1` is `2^(i+1)`, with bit `i + 1` alone set. -/
theorem testBit_haltCoefficientWord_imm {i : ℕ} (hi : i < 32) (j : ℕ) :
    (haltCoefficientWord (i + 1)).testBit j = decide (i + 1 = j) := by
  rw [haltCoefficientWord, if_pos (by unfold haltOperandShift; omega), Nat.testBit_two_pow]

/-- The coefficient of the register code `33 + i` is `(i + 1) · 2^33`, the name `i + 1` shifted
past the 33 low bits. -/
theorem testBit_haltCoefficientWord_reg (i j : ℕ) :
    (haltCoefficientWord (haltOperandShift + i)).testBit j =
      (decide (haltOperandShift ≤ j) && (i + 1).testBit (j - haltOperandShift)) := by
  rw [haltCoefficientWord, if_neg (by omega),
    show haltOperandShift + i - haltOperandShift + 1 = i + 1 by omega, Nat.testBit_mul_two_pow]

/-- The selector lane contributes to bit 0 only. -/
theorem selectorLanes_bit (cfg : Configuration) (panic : Bool) (bits : Fin 256 → Bool)
    {j : ℕ} (hj : j ≠ 0) : ∀ lane ∈ selectorLanes cfg panic, haltBit bits j lane = false := by
  intro lane hlane
  have hc : haltCoefficientWord 0 = 2 ^ 0 := by
    rw [haltCoefficientWord, if_pos (by unfold haltOperandShift; omega)]
  unfold selectorLanes at hlane
  cases hs : cfg.selector (haltVariant panic) with
  | none => simp [hs] at hlane
  | some q =>
    simp only [hs] at hlane
    simp at hlane
    subst hlane
    simp only [haltBit, hc, Nat.testBit_two_pow]
    simp [Ne.symm hj]

/-- The immediate lanes contribute to bits 1 to 32 only. -/
theorem immLanes_bit (cfg : Configuration) (bits : Fin 256 → Bool) {j : ℕ}
    (hj : j = 0 ∨ haltOperandShift ≤ j) : ∀ lane ∈ immLanes cfg, haltBit bits j lane = false := by
  intro lane hlane
  unfold immLanes at hlane
  rw [List.mem_map] at hlane
  obtain ⟨i, hi, rfl⟩ := hlane
  rw [List.mem_range] at hi
  have hne : ¬(i + 1 = j) := by unfold haltOperandShift at hj; omega
  simp [haltBit, testBit_haltCoefficientWord_imm hi, hne]

/-- The register lanes contribute to bits 33 and above only. -/
theorem regLanes_bit (bits : Fin 256 → Bool) {j : ℕ} (hj : j < haltOperandShift)
    (l : List (ℕ × ℕ)) (hl : ∀ lane ∈ l, ∃ i, lane.2 = haltOperandShift + i) :
    ∀ lane ∈ l, haltBit bits j lane = false := by
  intro lane hlane
  obtain ⟨i, hi⟩ := hl lane hlane
  have hne : ¬(haltOperandShift ≤ j) := by omega
  simp [haltBit, hi, testBit_haltCoefficientWord_reg, hne]

/-- Every `rs1` and `rs2` lane has a register code. -/
theorem regLanes_code (cfg : Configuration) :
    (∀ lane ∈ rs1Lanes cfg, ∃ i, lane.2 = haltOperandShift + i) ∧
      ∀ lane ∈ rs2Lanes cfg, ∃ i, lane.2 = haltOperandShift + i := by
  constructor <;>
  · intro lane hlane
    simp only [rs1Lanes, rs2Lanes, List.mem_map] at hlane
    obtain ⟨i, -, rfl⟩ := hlane
    exact ⟨i, rfl⟩

/-! ### The three groups of bits -/

/-- **Bit 0 of the halt word is the halt lane.** It is set exactly when the configuration has
the claimed halt variant and the row sets its selector lane. -/
theorem getLsbD_packedHaltWord_zero (cfg : Configuration) (panic : Bool)
    (bits : Fin 256 → Bool) :
    (packedHaltWord cfg panic bits).getLsbD 0 =
      (cfg.selector (haltVariant panic)).any (laneBit bits) := by
  rw [getLsbD_packedHaltWord cfg panic bits (j := 0) (by decide), haltLanes_eq]
  simp only [List.foldr_append]
  have hreg := regLanes_code cfg
  have h0 : (0 : ℕ) < haltOperandShift := by unfold haltOperandShift; omega
  rw [foldr_xor_false _ (rs2Lanes cfg) _ (regLanes_bit bits h0 _ hreg.2),
    foldr_xor_false _ (rs1Lanes cfg) _ (regLanes_bit bits h0 _ hreg.1),
    foldr_xor_false _ (immLanes cfg) _ (immLanes_bit cfg bits (Or.inl rfl))]
  unfold selectorLanes
  cases cfg.selector (haltVariant panic) with
  | none => rfl
  | some q =>
    have hc : haltCoefficientWord 0 % 2 = 1 := by decide
    simp [haltBit, hc]

/-- **Bits 1 to 32 of the halt word are the low immediate bits.** Let lane `immLow + i` of the
row hold bit `i` of `x` for `i < 32`. Then bit `i + 1` of the word is bit `i` of `x`. -/
theorem getLsbD_packedHaltWord_imm (cfg : Configuration) (panic : Bool)
    (bits : Fin 256 → Bool) {x : BitVec 64}
    (himm : ∀ i < 32, laneBit bits ((laneLayout cfg).immLow + i) = x.getLsbD i)
    {i : ℕ} (hi : i < 32) :
    (packedHaltWord cfg panic bits).getLsbD (i + 1) = x.getLsbD i := by
  rw [getLsbD_packedHaltWord cfg panic bits (j := i + 1) (by omega), haltLanes_eq]
  simp only [List.foldr_append]
  have hreg := regLanes_code cfg
  have hlt : i + 1 < haltOperandShift := by unfold haltOperandShift; omega
  rw [foldr_xor_false _ (rs2Lanes cfg) _ (regLanes_bit bits hlt _ hreg.2),
    foldr_xor_false _ (rs1Lanes cfg) _ (regLanes_bit bits hlt _ hreg.1)]
  have hsingle := foldr_xor_single (fun i => ((laneLayout cfg).immLow + i, i + 1))
    (haltBit bits (i + 1)) (i + 1) (x.getLsbD i) 32 false (by
      intro i' hi'
      simp only [haltBit, himm i' hi', testBit_haltCoefficientWord_imm hi']
      by_cases e : i' = i
      · subst e
        simp
      · simp [e])
  unfold immLanes
  rw [hsingle, foldr_xor_false _ _ _ (selectorLanes_bit cfg panic bits (j := i + 1) (by omega)),
    decide_eq_true (by omega : i + 1 ≠ 0 ∧ i + 1 ≤ 32)]
  simp

/-- A register name below 32 is set in its lane exactly when it is nonzero, and its bits are
those of the name. This folds the zero name into the one-hot reading. -/
theorem decide_testBit_of_lt {r : ℕ} (hr : r < 32) (t : ℕ) :
    (decide (r ≠ 0 ∧ r ≤ 31) && r.testBit t) = r.testBit t := by
  by_cases h0 : r = 0
  · subst h0
    simp
  · rw [decide_eq_true (⟨h0, by omega⟩ : r ≠ 0 ∧ r ≤ 31)]
    simp

/-- One register part of the halt fold at bit `33 + t`: the lanes of the name `r` give bit `t`
of `r`. -/
theorem foldr_regLanes (bits : Fin 256 → Bool) (base : ℕ) {r : ℕ} (hr : r < 32)
    (hlane : ∀ i < 31, laneBit bits (base + i) = decide (i + 1 = r)) (t : ℕ) (init : Bool) :
    ((List.range 31).map fun i => (base + i, haltOperandShift + i)).foldr
        (fun lane x => haltBit bits (haltOperandShift + t) lane ^^ x) init =
      (r.testBit t ^^ init) := by
  rw [foldr_xor_single (fun i => (base + i, haltOperandShift + i))
    (haltBit bits (haltOperandShift + t)) r (r.testBit t) 31 init (by
      intro i hi
      simp only [haltBit, hlane i hi, testBit_haltCoefficientWord_reg]
      by_cases e : i + 1 = r
      · subst e
        simp
      · simp [e]), decide_testBit_of_lt hr]

/-- **Bits 33 and above of the halt word are the XOR of the register names.** Let the `rs1`
lanes of the row be one-hot at the name `r₁`, and the `rs2` lanes at `r₂`, with no lane for
name 0. Then bit `33 + t` of the word is bit `t` of `r₁` XOR bit `t` of `r₂`. -/
theorem getLsbD_packedHaltWord_reg (cfg : Configuration) (panic : Bool)
    (bits : Fin 256 → Bool) {r₁ r₂ : ℕ} (h₁ : r₁ < 32) (h₂ : r₂ < 32)
    (hrs1 : ∀ i < 31, laneBit bits ((laneLayout cfg).rs1 + i) = decide (i + 1 = r₁))
    (hrs2 : ∀ i < 31, laneBit bits ((laneLayout cfg).rs2 + i) = decide (i + 1 = r₂))
    {t : ℕ} (ht : t < 5) :
    (packedHaltWord cfg panic bits).getLsbD (haltOperandShift + t) =
      (r₁.testBit t ^^ r₂.testBit t) := by
  rw [getLsbD_packedHaltWord cfg panic bits (j := haltOperandShift + t)
    (by unfold haltOperandShift; omega), haltLanes_eq]
  simp only [List.foldr_append]
  unfold rs2Lanes rs1Lanes
  rw [foldr_regLanes bits _ h₂ hrs2, foldr_regLanes bits _ h₁ hrs1,
    foldr_xor_false _ (immLanes cfg) _
      (immLanes_bit cfg bits (j := haltOperandShift + t) (Or.inr (by omega))),
    foldr_xor_false _ _ _ (selectorLanes_bit cfg panic bits (j := haltOperandShift + t)
      (by unfold haltOperandShift; omega))]
  simp

/-! ### The lanes of the packed sheet -/

section Sheet

variable {cfg : Configuration} {lowestAddress : BitVec 64} {pub : PublicRows a b}
  {k : Fin (2 ^ b)} {row : BytecodeRow}

/-- The dense variant count is at least 45. -/
theorem le_variantCount (cfg : Configuration) : 45 ≤ variantCount cfg := by
  unfold variantCount
  omega

/-- Lane `q` below the variant count is the variant selector bit `q` of a valid row. -/
theorem laneBit_variant (stores : StoresRow cfg pub k row) {q : ℕ} (hq : q < variantCount cfg) :
    laneBit (packedSheet cfg lowestAddress pub k) q =
      pub.variant k ⟨q, by have := variantCount_le cfg; simp only [Nat.reducePow]; omega⟩ := by
  have hle := variantCount_le cfg
  unfold laneBit
  rw [dif_pos (by omega)]
  simp only [packedSheet, stores.valid, Bool.true_and]
  rw [dif_pos hq]

/-- Lane `rs1 + i` holds whether the row's `rs1` is the name `i + 1`. -/
theorem laneBit_rs1 (stores : StoresRow cfg pub k row) {i : ℕ} (hi : i < 31) :
    laneBit (packedSheet cfg lowestAddress pub k) ((laneLayout cfg).rs1 + i) =
      decide (i + 1 = row.rs1.toNat) := by
  have hle := variantCount_le cfg
  have hge := le_variantCount cfg
  unfold laneBit
  rw [dif_pos (by simp only [laneLayout]; omega)]
  simp only [packedSheet, laneLayout, stores.valid, Bool.true_and]
  have h1 : ¬(variantCount cfg + i < variantCount cfg) := by omega
  have h2 : variantCount cfg + i < variantCount cfg + 31 := by omega
  simp only [h1, h2, ↓reduceDIte]
  rw [stores.rs1]
  simp only [decide_eq_decide]
  constructor <;> intro h <;> omega

/-- Lane `rs2 + i` holds whether the row's `rs2` is the name `i + 1`. -/
theorem laneBit_rs2 (stores : StoresRow cfg pub k row) {i : ℕ} (hi : i < 31) :
    laneBit (packedSheet cfg lowestAddress pub k) ((laneLayout cfg).rs2 + i) =
      decide (i + 1 = row.rs2.toNat) := by
  have hle := variantCount_le cfg
  have hge := le_variantCount cfg
  unfold laneBit
  rw [dif_pos (by simp only [laneLayout]; omega)]
  simp only [packedSheet, laneLayout, stores.valid, Bool.true_and]
  have h1 : ¬(variantCount cfg + 31 + i < variantCount cfg) := by omega
  have h2 : ¬(variantCount cfg + 31 + i < variantCount cfg + 31) := by omega
  have h3 : variantCount cfg + 31 + i < variantCount cfg + 62 := by omega
  simp only [h1, h2, h3, ↓reduceDIte]
  rw [stores.rs2]
  simp only [decide_eq_decide]
  constructor <;> intro h <;> omega

/-- Lane `immLow + i` holds bit `i` of the row's immediate. -/
theorem laneBit_imm (stores : StoresRow cfg pub k row) {i : ℕ} (hi : i < 32) :
    laneBit (packedSheet cfg lowestAddress pub k) ((laneLayout cfg).immLow + i) =
      row.imm.getLsbD i := by
  have hle := variantCount_le cfg
  have hge := le_variantCount cfg
  unfold laneBit
  rw [dif_pos (by simp only [laneLayout]; omega)]
  simp only [packedSheet, laneLayout, stores.valid, Bool.true_and]
  have h1 : ¬(variantCount cfg + 93 + i < variantCount cfg) := by omega
  have h2 : ¬(variantCount cfg + 93 + i < variantCount cfg + 31) := by omega
  have h3 : ¬(variantCount cfg + 93 + i < variantCount cfg + 62) := by omega
  have h4 : ¬(variantCount cfg + 93 + i < variantCount cfg + 93) := by omega
  have h5 : variantCount cfg + 93 + i < variantCount cfg + 125 := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte]
  rw [stores.imm, show variantCount cfg + 93 + i - (variantCount cfg + 93) = i by
      omega]

/-- If a stored row sets the selector lane of `v`, its variant is `v`. The selector of `v` is
its position in `cfg.variants`, and the row's one-hot selector names its own variant. -/
theorem variant_of_selector (stores : StoresRow cfg pub k row) {v : Variant} {q : ℕ}
    (hq : cfg.selector v = some q)
    (hset : laneBit (packedSheet cfg lowestAddress pub k) q = true) :
    row.variant = some v := by
  unfold BinaryJoltQed.Bytecode.Configuration.selector at hq
  by_cases hmem : v ∈ cfg.variants
  swap
  · rw [if_neg hmem] at hq
    cases hq
  rw [if_pos hmem] at hq
  obtain rfl := Option.some.inj hq
  have hlen : cfg.variants.idxOf v < cfg.variants.length := List.idxOf_lt_length_of_mem hmem
  have hlt : cfg.variants.idxOf v < variantCount cfg := by rw [variantCount_eq]; exact hlen
  obtain ⟨q', v', hv', hrow, hsel⟩ := stores.variant
  rw [laneBit_variant stores hlt, hsel] at hset
  have hq' : cfg.variants.idxOf v = q'.val := by
    simpa [Fin.ext_iff] using hset
  have hat : cfg.variants[cfg.variants.idxOf v]? = some v := by
    rw [List.getElem?_eq_getElem hlen, List.getElem_idxOf hlen]
  unfold Protocol.Configured.variantAt at hv'
  rw [← hq', hat] at hv'
  rw [hrow, Option.some.inj hv']

end Sheet

/-! ### The halt lemma -/

/-- **The halt test on a stored row gives the halt fields.** Let public row `k` store the
bytecode row `row` under `cfg`, and let the packed halt word of its packed sheet row be 1. Then
the row's variant is the halt variant that `panic` claims. The low 32 bits of its immediate are
zero. Its `rs1` and `rs2` names are equal.

Read `packedHaltWord cfg panic (packedSheet cfg lowestAddress pub k)` as the word Rust compares
with 1 on the final row of a committed program. Why the premise is there: `stores` makes the
variant selector one-hot and each register field one-hot or empty. On arbitrary bits the test
does not give these facts.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::matches_encoded`,
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::coefficient` -/
theorem halt_of_packedHaltWord {cfg : Configuration} {lowestAddress : BitVec 64}
    {pub : PublicRows a b} {k : Fin (2 ^ b)} {row : BytecodeRow} {panic : Bool}
    (stores : StoresRow cfg pub k row)
    (halt : packedHaltWord cfg panic (packedSheet cfg lowestAddress pub k) = 1) :
    row.variant = some (haltVariant panic) ∧ (∀ i < 32, row.imm.getLsbD i = false) ∧
      row.rs1 = row.rs2 := by
  have one : ∀ j, j < 128 →
      (packedHaltWord cfg panic (packedSheet cfg lowestAddress pub k)).getLsbD j =
        decide (j = 0) := by
    intro j hj
    rw [halt, show (1 : BitVec 128) = BitVec.ofNat 128 (2 ^ 0) from rfl, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow]
    simp [hj, eq_comm]
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · have h0 := one 0 (by decide)
    rw [getLsbD_packedHaltWord_zero] at h0
    cases hs : cfg.selector (haltVariant panic) with
    | none => simp [hs] at h0
    | some q => exact variant_of_selector stores hs (by simpa [hs] using h0)
  · have h := one (i + 1) (by omega)
    rw [getLsbD_packedHaltWord_imm cfg panic _
      (fun i hi => laneBit_imm (lowestAddress := lowestAddress) stores hi) hi] at h
    simpa using h
  · have bits : ∀ t, row.rs1.toNat.testBit t = row.rs2.toNat.testBit t := by
      intro t
      by_cases ht : t < 5
      · have h := one (haltOperandShift + t) (by unfold haltOperandShift; omega)
        rw [getLsbD_packedHaltWord_reg cfg panic _ stores.rs1_lt stores.rs2_lt
          (fun i hi => laneBit_rs1 (lowestAddress := lowestAddress) stores hi)
          (fun i hi => laneBit_rs2 (lowestAddress := lowestAddress) stores hi) ht] at h
        have hne : ¬(haltOperandShift + t = 0) := by unfold haltOperandShift; omega
        rw [decide_eq_false hne] at h
        revert h
        generalize row.rs1.toNat.testBit t = x
        generalize row.rs2.toNat.testBit t = y
        cases x <;> cases y <;> decide
      · have hp : 32 ≤ 2 ^ t := by
          calc 32 = 2 ^ 5 := rfl
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (by have := stores.rs1_lt; omega),
          Nat.testBit_lt_two_pow (by have := stores.rs2_lt; omega)]
    exact BitVec.eq_of_toNat_eq (Nat.eq_of_testBit_eq bits)

/-- An all-zero row has packed halt word 0. -/
theorem packedHaltWord_of_false (cfg : Configuration) (panic : Bool) {bits : Fin 256 → Bool}
    (zero : ∀ y, bits y = false) : packedHaltWord cfg panic bits = 0 := by
  have hl : ∀ n, laneBit bits n = false := by
    intro n
    unfold laneBit
    split_ifs
    · exact zero _
    · rfl
  unfold packedHaltWord
  generalize haltLanes cfg panic = l
  induction l with
  | nil => rfl
  | cons lane l ih =>
    rw [List.foldr_cons, if_neg (by simp [hl]), ih]

/-- **The halt test on a committed table.** Let `table` encode `program` under `key`, and let
the packed halt word of bytecode row `k` be 1. Then row `k` holds the lowered row of an
instruction that the program lists at the row's PC. That row is the halt variant `panic`
claims, its low 32 immediate bits are zero, and its `rs1` and `rs2` names agree.

Read `pub` as the public rows that `Encodes.rows` gives: their packed sheet is the bytecode
face. The halt test reads only the bytecode face, so the image face plays no part here.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::matches_encoded`,
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
theorem Encodes.halt_fields_of_packedHaltWord {I : BinaryJoltQed.Full.InstructionSet}
    {cfg : Configuration} {key : Spec.Full.Epoch1.ValidMetadata cfg}
    {table : CommittedTable (StaticShape.ofKey key)} {program : CommittedProgram I}
    (enc : Encodes key table program) {panic : Bool} (k : Fin (2 ^ key.logKBytecode))
    (halt : packedHaltWord cfg panic (table .bytecode k) = 1) :
    ∃ pub : PublicRows 0 key.logKBytecode, pub.pcBase = key.pcBase.toBitVec ∧
      ∃ i row, program.code (pub.pc k) = some i ∧
        I.lower cfg key.lowestAddress.toBitVec (pub.pc k) i = some row ∧
        row.variant = some (haltVariant panic) ∧ (∀ j < 32, row.imm.getLsbD j = false) ∧
        row.rs1 = row.rs2 := by
  obtain ⟨pub, hbase, lowers, -, sheet⟩ := enc.rows
  have hrow : table .bytecode k = packedSheet cfg key.lowestAddress.toBitVec pub k :=
    funext (sheet k)
  rw [hrow] at halt
  have valid : pub.valid k = true := by
    by_contra hv
    rw [packedHaltWord_of_false cfg panic (fun y => by simp [packedSheet, hv])] at halt
    exact absurd halt (by decide)
  obtain ⟨i, row, hcode, hlower, stores⟩ := lowers.lists k valid
  exact ⟨pub, hbase, i, row, hcode, hlower, halt_of_packedHaltWord stores halt⟩

end BinaryJoltQed.Piop.Composition.Full.Program
