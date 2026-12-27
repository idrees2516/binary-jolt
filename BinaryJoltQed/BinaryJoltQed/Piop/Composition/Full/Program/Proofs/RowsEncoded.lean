import BinaryJoltQed.Piop.Composition.Full.Program.LoweredRows
import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.LoweredCodec

/-!
# The rows of a committed `fullSet` table are encoded rows

A public program gets `Protocol.Configured.RowsEncoded` from admission. This module proves it for
the rows of a committed table that encodes a `fullSet` source (`CommittedRowsEncoded`). Each field
of `RowsEncoded` has its own source.

* `invalid`: the encoding fixes no field of an invalid row. We choose the rows zero there, as
  Rust's `BytecodeRow::default()` is. The packed sheet does not change, since it is zero there.
* `kinds` (selector and digits) and `registers`: the rows store lowered rows (`StoresRow`).
* `kinds` (immediate clauses) and `target`: every lowered row passes the codec checks
  (`fullSet_lowersCodecRows`).
* `window`: the target of a valid row is the PC plus a sign-extended immediate, or the PC. The
  table spans at most $2^{30}$ bytes, since the key's static row exponent is at most 29. So the
  high word of the target is at most one below and two above the high word of the PC base.

No field fails, so no field is dropped. Rust's codec counts `exit` as a read of the target. An
exit row still needs the target window and a straight-line instruction. Lowering never sets
`exit`, so these rows never use that case. Only the continuation pad row sets it
(`crates/binary-jolt-arith/src/pad.rs:38`).

## Main statements

* `committedRowsEncoded_of_lowersCodecRows`: lowered rows that pass the codec checks give
  `CommittedRowsEncoded`.
* `fullSet_committedRowsEncoded`: the rows of a committed `fullSet` table are encoded rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration Variant)
open BinaryJoltQed.Full (InstructionSet fullSet)
open BinaryJoltQed.Protocol (highWord pcWindow upperWord)
open BinaryJoltQed.Protocol.Configured (packedSheet variantAt shiftDigit accessDigit keyDigit
  isBranch isStore hasAccess readsTarget)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Rv64i (Word)

variable {a b : ℕ}

/-! ### Zero invalid rows -/

/-- The rows `pub` with every field of an invalid row but the PC set to zero. -/
private def zeroInvalid (pub : PublicRows a b) : PublicRows a b :=
  { pub with
    imm := fun k => if pub.valid k then pub.imm k else 0
    pcImm := fun k => if pub.valid k then pub.pcImm k else 0
    variant := fun k q => pub.valid k && pub.variant k q
    shiftKind := fun k s => pub.valid k && pub.shiftKind k s
    accessKind := fun k s => pub.valid k && pub.accessKind k s
    keyKind := fun k s => pub.valid k && pub.keyKind k s
    branch := fun k => pub.valid k && pub.branch k
    store := fun k => pub.valid k && pub.store k
    rs1Ra := fun k u => pub.valid k && pub.rs1Ra k u
    rs2Ra := fun k u => pub.valid k && pub.rs2Ra k u
    rdWa := fun k u => pub.valid k && pub.rdWa k u }

/-- Zeroing the invalid rows keeps the packed sheet: the sheet is zero on an invalid row. -/
private theorem packedSheet_zeroInvalid (cfg : Configuration) (lowestAddress : Word)
    (pub : PublicRows a b) (k : Fin (2 ^ b)) (y : Fin 256) :
    packedSheet cfg lowestAddress (zeroInvalid pub) k y =
      packedSheet cfg lowestAddress pub k y := by
  cases hv : pub.valid k
  · simp [packedSheet, zeroInvalid, hv]
  · simp [packedSheet, zeroInvalid, hv, Protocol.Configured.rowAccess,
      Protocol.Configured.rowPair]

/-- Zeroing the invalid rows keeps every stored row, since a stored row is valid. -/
private theorem storesRow_zeroInvalid {cfg : Configuration} {pub : PublicRows a b}
    {k : Fin (2 ^ b)} {row : Bytecode.BytecodeRow}
    (stores : Constraints.Run.StoresRow cfg pub k row) :
    Constraints.Run.StoresRow cfg (zeroInvalid pub) k row := by
  have hv := stores.valid
  obtain ⟨q, v, hq, hrow, hsel⟩ := stores.variant
  exact
    { valid := hv
      variant := ⟨q, v, hq, hrow, fun q' => by simp [zeroInvalid, hv, hsel]⟩
      shiftKind := fun s => by simp [zeroInvalid, hv, stores.shiftKind s]
      accessKind := fun s => by simp [zeroInvalid, hv, stores.accessKind s]
      keyKind := fun s => by simp [zeroInvalid, hv, stores.keyKind s]
      branch := by simp [zeroInvalid, hv, stores.branch]
      store := by simp [zeroInvalid, hv, stores.store]
      rs1_lt := stores.rs1_lt
      rs2_lt := stores.rs2_lt
      rd_lt := stores.rd_lt
      rs1 := fun u => by simp [zeroInvalid, hv, stores.rs1 u]
      rs2 := fun u => by simp [zeroInvalid, hv, stores.rs2 u]
      rd := fun u => by simp [zeroInvalid, hv, stores.rd u]
      imm := by simp [zeroInvalid, hv, stores.imm]
      pcImm := by simp [zeroInvalid, hv, stores.pcImm] }

/-- Zeroing the invalid rows keeps the lowering. -/
private theorem lowersTo_zeroInvalid {I : InstructionSet} {cfg : Configuration}
    {lowestAddress : Word} {code : I.Program} {pub : PublicRows a b}
    (lowers : LowersTo I cfg lowestAddress code pub) :
    LowersTo I cfg lowestAddress code (zeroInvalid pub) where
  lists k hv := by
    obtain ⟨i, row, hc, hl, hs⟩ := lowers.lists k hv
    exact ⟨i, row, hc, hl, storesRow_zeroInvalid hs⟩
  covers pc i hc := by
    obtain ⟨k, row, hpc, hl, hs⟩ := lowers.covers pc i hc
    exact ⟨k, row, hpc, hl, storesRow_zeroInvalid hs⟩

/-- Zeroing the invalid rows keeps the reading facts. -/
private theorem readsCommittedRows_zeroInvalid {I : InstructionSet} {cfg : Configuration}
    {key : Spec.Full.Epoch1.ValidMetadata cfg} {table : CommittedTable (StaticShape.ofKey key)}
    {code : I.Program} {pub : PublicRows 0 key.logKBytecode}
    (reads : ReadsCommittedRows key table code pub) :
    ReadsCommittedRows key table code (zeroInvalid pub) where
  base := reads.base
  range := ⟨reads.range.aligned, reads.range.fits⟩
  sheet k y := (reads.sheet k y).trans (packedSheet_zeroInvalid cfg _ pub k y).symm
  lowers := lowersTo_zeroInvalid reads.lowers
  text := ⟨reads.text.first, reads.text.last, reads.text.below⟩
  gridPc := reads.gridPc
  aligned := reads.aligned
  empty := reads.empty

/-! ### The valid rows -/

/-- A valid row stores a lowered row that passes the codec checks, with its one-hot variant. -/
private theorem valid_row {I : InstructionSet} {cfg : Configuration}
    (passes : LowersCodecRows I cfg) {lowestAddress : Word} {code : I.Program}
    {pub : PublicRows a b} (lowers : LowersTo I cfg lowestAddress code pub) {k : Fin (2 ^ b)}
    (hv : pub.valid k = true) :
    ∃ row q v, Constraints.Run.StoresRow cfg pub k row ∧ variantAt cfg q.val = some v ∧
      row.variant = some v ∧ (∀ q', pub.variant k q' = decide (q' = q)) ∧
      CodecChecks cfg lowestAddress (pub.pc k) row v := by
  obtain ⟨i, row, -, lower, stores⟩ := lowers.lists k hv
  obtain ⟨q, v, hq, hrow, hsel⟩ := stores.variant
  obtain ⟨v', hv', checks⟩ := passes lowestAddress (pub.pc k) i row lower
  obtain rfl : v = v' := Option.some.inj (hrow.symm.trans hv')
  exact ⟨row, q, v, stores, hq, hrow, hsel, checks⟩

/-- The high word of a word is its value divided by $2^{32}$. -/
private theorem toNat_highWord (w : Word) : (highWord w).toNat = w.toNat / 2 ^ 32 := by
  have := w.isLt
  simp only [highWord, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by omega)

/-- Subtracting $2^{32}$ lowers the high word by one, modulo $2^{32}$. -/
private theorem highWord_sub_high (w : Word) :
    highWord (w - 4294967296#64) = highWord w - 1#32 := by
  have := w.isLt
  simp only [← BitVec.toNat_inj, BitVec.toNat_sub, toNat_highWord, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at this ⊢
  omega

/-- Adding a number below $2^{32}$ raises the high word by at most one, modulo $2^{32}$. -/
private theorem highWord_add_lt (c t : Word) (ht : t.toNat < 2 ^ 32) :
    highWord (c + t) = highWord c ∨ highWord (c + t) = highWord c + 1#32 := by
  have hc := c.isLt
  simp only [← BitVec.toNat_inj, BitVec.toNat_add, toNat_highWord, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at ht hc ⊢
  omega

/-- **The high word of a target lies in the codec window.** Let the row offset $4k$ be below
$2^{30}$ and the immediate be sign-extended. Then the high word of
$\mathrm{pc}_{\rm base}+4k+\mathrm{imm}$ is $H-1+d$ for some $d<4$, with $H$ the high word of
$\mathrm{pc}_{\rm base}$. All sums are modulo $2^{64}$ and $2^{32}$. -/
private theorem window_of_bounds {pcBase imm : Word} {k : ℕ} (hk : 4 * k < 2 ^ 30)
    (bounds : imm.toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ imm.toNat) :
    ∃ d : Fin 4, highWord (pcBase + BitVec.ofNat 64 (4 * k) + imm) = pcWindow pcBase d.val := by
  have hx := highWord_add_lt pcBase (BitVec.ofNat 64 (4 * k))
    (by rw [BitVec.toNat_ofNat]; omega)
  generalize pcBase + BitVec.ofNat 64 (4 * k) = x at hx ⊢
  unfold pcWindow
  rcases bounds with small | big
  · have hi := highWord_add_lt x imm (by omega)
    rcases hx with hx | hx <;> rcases hi with hi | hi <;> rw [hi, hx]
    · exact ⟨1, by show _ = _ - _ + BitVec.ofNat 32 1; bv_omega⟩
    · exact ⟨2, by show _ = _ - _ + BitVec.ofNat 32 2; bv_omega⟩
    · exact ⟨2, by show _ = _ - _ + BitVec.ofNat 32 2; bv_omega⟩
    · exact ⟨3, by show _ = _ - _ + BitVec.ofNat 32 3; bv_omega⟩
  · have split : x + imm = (x - 4294967296#64) + (4294967296#64 + imm) := by bv_omega
    have hi := highWord_add_lt (x - 4294967296#64) (4294967296#64 + imm) (by
      have := imm.isLt
      rw [BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at big this ⊢
      omega)
    rw [split]
    rcases hx with hx | hx <;> rcases hi with hi | hi <;> rw [hi, highWord_sub_high, hx]
    · exact ⟨0, by show _ = _ - _ + BitVec.ofNat 32 0; bv_omega⟩
    · exact ⟨1, by show _ = _ - _ + BitVec.ofNat 32 1; bv_omega⟩
    · exact ⟨1, by show _ = _ - _ + BitVec.ofNat 32 1; bv_omega⟩
    · exact ⟨2, by show _ = _ - _ + BitVec.ofNat 32 2; bv_omega⟩

/-- **The selector, digit, immediate and register clauses of a lowered row.** Let `pub` be the
lowering of `code` and let every row that `I` lowers to pass the codec checks. Then a valid row
selects one variant `v`; its kind, branch and store fields are the digits of `v`; its immediate is
in the access window of `v` or sign-extended; and it names one register each for `rs1`, `rs2` and
`rd`. These are the `kinds` and `registers` clauses of `Protocol.Configured.RowsEncoded`.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode` -/
theorem kinds_registers {I : InstructionSet} {cfg : Configuration}
    (passes : LowersCodecRows I cfg) {lowestAddress : Word} {code : I.Program}
    {pub : PublicRows a b} (lowers : LowersTo I cfg lowestAddress code pub) {k : Fin (2 ^ b)}
    (hv : pub.valid k = true) :
    (∃ (q : Fin (2 ^ 6)) (v : Variant), variantAt cfg q.val = some v ∧
      (∀ q', pub.variant k q' = decide (q' = q)) ∧
      (∀ s, pub.shiftKind k s = decide (shiftDigit cfg v = some s.val)) ∧
      (∀ s, pub.accessKind k s = decide (accessDigit cfg v = some s.val)) ∧
      (∀ s, pub.keyKind k s = decide (keyDigit cfg v = some s.val)) ∧
      pub.branch k = isBranch cfg v ∧ pub.store k = isStore cfg v ∧
      (hasAccess cfg v = true → (pub.imm k + lowestAddress + 2048#64).toNat < 4096 ∧
        (highWord (pub.imm k) = upperWord lowestAddress ∨
          highWord (pub.imm k) = upperWord lowestAddress + 1#32)) ∧
      (hasAccess cfg v = false → pub.imm k = ((pub.imm k).setWidth 32).signExtend 64)) ∧
    ∃ r₁ r₂ rd : Fin (2 ^ 5),
      (∀ u, pub.rs1Ra k u = decide (u = r₁)) ∧ (∀ u, pub.rs2Ra k u = decide (u = r₂)) ∧
      (∀ u, pub.rdWa k u = decide (u = rd)) := by
  obtain ⟨row, q, v, stores, hq, hrow, hsel, checks⟩ := valid_row passes lowers hv
  have r1 := stores.rs1_lt
  have r2 := stores.rs2_lt
  have r3 := stores.rd_lt
  refine ⟨⟨q, v, hq, hsel, fun s => ?_, fun s => ?_, fun s => ?_, ?_, ?_, fun h => ?_,
      fun h => ?_⟩, ⟨row.rs1.toNat, by simp only [Nat.reducePow]; omega⟩,
    ⟨row.rs2.toNat, by simp only [Nat.reducePow]; omega⟩,
    ⟨row.rd.toNat, by simp only [Nat.reducePow]; omega⟩,
    fun u => ?_, fun u => ?_, fun u => ?_⟩
  · rw [stores.shiftKind s, hrow]; rfl
  · rw [stores.accessKind s, hrow]; rfl
  · rw [stores.keyKind s, hrow]; rfl
  · rw [stores.branch, hrow]; rfl
  · rw [stores.store, hrow]; rfl
  · rw [stores.imm]; exact checks.access h
  · rw [stores.imm]; exact checks.signExtended h
  · rw [stores.rs1 u]; simp [Fin.ext_iff]
  · rw [stores.rs2 u]; simp [Fin.ext_iff]
  · rw [stores.rd u]; simp [Fin.ext_iff]

/-- **The target and window clauses of a lowered row.** Let `pub` be the lowering of `code` in
a table of at most $2^{28}$ rows, and let every row that `I` lowers to pass the codec checks.
Then `PCImm` of a valid row is the PC plus the immediate when its variant reads the target, and
the PC otherwise, and its high word is one of the four words of the codec window. These are the
`target` and `window` clauses of `Protocol.Configured.RowsEncoded`.
`crates/binary-jolt-arith/src/codec.rs::Codec::pc_plus_imm_high_words` -/
theorem target_window {I : InstructionSet} {cfg : Configuration}
    (passes : LowersCodecRows I cfg) {lowestAddress : Word} {code : I.Program}
    {pub : PublicRows a b} (lowers : LowersTo I cfg lowestAddress code pub)
    (small : b ≤ 28) {k : Fin (2 ^ b)} (hv : pub.valid k = true) :
    (∀ q, pub.variant k q = true → pub.pcImm k =
      if (variantAt cfg q.val).any (readsTarget cfg) then pub.pc k + pub.imm k else pub.pc k) ∧
    ∃ d : Fin 4, highWord (pub.pcImm k) = pcWindow pub.pcBase d.val := by
  obtain ⟨row, q, v, stores, hq, -, hsel, checks⟩ := valid_row passes lowers hv
  have hk : 4 * k.val < 2 ^ 30 := by
    have := k.isLt
    have : 2 ^ b ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) small
    omega
  refine ⟨fun q' hq' => ?_, ?_⟩
  · have same := hsel q'
    rw [hq'] at same
    obtain rfl := of_decide_eq_true same.symm
    rw [stores.pcImm, stores.imm, hq, Option.any_some]
    exact checks.target
  · rw [stores.pcImm, checks.target]
    split
    · rename_i reads
      exact window_of_bounds hk
        (checks.signExtended (checks.targetNoAccess reads)).toNat_bounds
    · have := window_of_bounds (pcBase := pub.pcBase) (imm := 0#64) hk (Or.inl (by decide))
      rw [BitVec.add_zero] at this
      exact this

/-- **Lowered rows that pass the codec checks give encoded committed rows.** Let every row that
`I` lowers to under `cfg` pass the codec checks. Then `CommittedRowsEncoded I cfg` holds.

We read the table's rows and zero their invalid rows. The premise gives the immediate and target
clauses. Storing the rows gives the selector, digit and register clauses. The key's bounds give
the window clause.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode`,
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::place_sorted` -/
theorem committedRowsEncoded_of_lowersCodecRows {I : InstructionSet} {cfg : Configuration}
    (passes : LowersCodecRows I cfg) : CommittedRowsEncoded I cfg := by
  intro key table source enc
  obtain ⟨pub, reads⟩ := enc.readsRows
  have zero := readsCommittedRows_zeroInvalid reads
  have small : key.logKBytecode ≤ 28 := by
    have := key.staticFits
    unfold BinaryJoltQed.Full.maxStaticLogRows at this
    omega
  refine ⟨zeroInvalid pub, zero, ⟨fun k hv => ?_, fun k hv => ?_, fun k hv => ?_,
    fun k q hv => (target_window passes zero.lowers small hv).1 q,
    fun k hv => (target_window passes zero.lowers small hv).2⟩⟩
  · change pub.valid k = false at hv
    simp [zeroInvalid, hv]
  · exact (kinds_registers passes zero.lowers hv).1
  · exact (kinds_registers passes zero.lowers hv).2

/-- **The rows of a committed `fullSet` table are encoded rows.** Let a committed table encode a
source of `fullSet cfg` under a key. Then some public rows give the reading facts and satisfy
`Protocol.Configured.RowsEncoded` at the key's lowest address. This holds in every configuration.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode` -/
theorem fullSet_committedRowsEncoded (cfg : Configuration) :
    CommittedRowsEncoded (fullSet cfg) cfg :=
  committedRowsEncoded_of_lowersCodecRows (fullSet_lowersCodecRows cfg)

end BinaryJoltQed.Piop.Composition.Full.Program
