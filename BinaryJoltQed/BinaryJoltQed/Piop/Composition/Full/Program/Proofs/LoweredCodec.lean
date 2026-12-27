import BinaryJoltQed.Piop.Composition.Full.Program.Statements

/-!
# The lowered rows of the full instruction set pass the codec checks

A valid row must satisfy three facts before Rust's codec packs it.

* An access row has its immediate in the access window of the lowest address.
* Any other row has a sign-extended 32-bit immediate.
* `PCImm` is $\mathrm{pc}+\mathrm{imm}$ if a relation reads it, and $\mathrm{pc}$ otherwise.

The first two are checks of `Codec::encode`. The third is an identity that lowering supplies.
Lowering stores $\mathrm{pc}+\mathrm{imm}$, and `canonicalize_pc_plus_imm` replaces it by the PC
when no relation reads it. The codec makes two other checks on `PCImm`. Its high word must lie in
a window around the PC base. A value other than the PC is rejected unless the row reads it.

The codec counts `exit` as a read of `PCImm`. That is no blanket exemption. An exit row still
needs the window, and `check_line` admits it only on a straight-line instruction. No lowered row
of this module sets `exit`. Rust sets it only on the continuation pad row.

A public program gets these facts from admission. A committed program must get them from
lowering. This module proves that every row that `fullSet cfg` lowers to satisfies them, in every
configuration.

## Main definitions

* `SignExtended32`, `AccessImmOk`: the two immediate checks of `Codec::encode`.
* `CodecChecks`, `PassesCodec`: a row passes the immediate and target checks.
* `LowersCodecRows`: every lowered row of an instruction set passes them.

## Main statements

* `rowOf_passesCodec`: every RV64IM source row passes the checks.
* `rv64im_lowersCodecRows`, `zbcSet_lowersCodecRows`, `gf128Set_lowersCodecRows`,
  `keccakSet_lowersCodecRows`, `bigintSet_lowersCodecRows`: one lemma per member.
* `fullSet_lowersCodecRows`: the lowered rows of `fullSet cfg` pass the checks.
-/

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (BytecodeRow Configuration Variant)
open BinaryJoltQed.Full (InstructionSet fullSet rv64im zbcSet gf128Set keccakSet bigintSet)
open BinaryJoltQed.Protocol (highWord upperWord)
open BinaryJoltQed.Protocol.Configured (hasAccess readsTarget)
open BinaryJoltQed.Rv64i (Word Reg sourceRow withRdX0 rowOf)

/-! ### The checks -/

/-- **A sign-extended 32-bit word.** The word is the sign extension of its low 32 bits.
`Codec::encode` requires this of the immediate of a row without a memory access.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode` -/
def SignExtended32 (w : Word) : Prop := w = (w.setWidth 32).signExtend 64

/-- **An immediate in the access window.** Let $\ell$ be the lowest RAM address. Then
$\mathrm{imm}+\ell+2048$ lies below 4096. And the high word of the immediate is $U$ or $U+1$,
the two words of `upperWord`. `Codec::encode` requires this of an access row.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode` -/
def AccessImmOk (lowestAddress imm : Word) : Prop :=
  (imm + lowestAddress + 2048#64).toNat < 4096 ∧
    (highWord imm = upperWord lowestAddress ∨ highWord imm = upperWord lowestAddress + 1#32)

/-- **The codec checks of a row with variant `v`.** Read `CodecChecks cfg ℓ pc row v` as four
facts about the row at `pc`, under configuration `cfg` and lowest address `ℓ`.

* `access`: an access row has its immediate in the access window.
* `signExtended`: any other row has a sign-extended immediate.
* `targetNoAccess`: a row that reads its target has no access. So its immediate is
  sign-extended, which bounds the target.
* `target`: `PCImm` is $\mathrm{pc}+\mathrm{imm}$ if the variant reads it, and $\mathrm{pc}$
  otherwise.

These are the row identities of `Protocol.Configured.RowsEncoded` that do not follow from storing
the row. `Codec::encode` checks the first two. `canonicalize_pc_plus_imm` sets the last one.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode`,
`crates/binary-jolt-arith/src/bytecode/row.rs::BytecodeRow::canonicalize_pc_plus_imm` -/
structure CodecChecks (cfg : Configuration) (lowestAddress pc : Word) (row : BytecodeRow)
    (v : Variant) : Prop where
  /-- An access row has its immediate in the access window. -/
  access : hasAccess cfg v = true → AccessImmOk lowestAddress row.imm
  /-- A row without access has a sign-extended immediate. -/
  signExtended : hasAccess cfg v = false → SignExtended32 row.imm
  /-- A row that reads its target has no access. -/
  targetNoAccess : readsTarget cfg v = true → hasAccess cfg v = false
  /-- `PCImm` is the target if the variant reads it, and the PC otherwise. -/
  target : row.pcPlusImm = if readsTarget cfg v then pc + row.imm else pc

/-- **A row passes the codec checks.** It has a variant, and `CodecChecks` holds for it.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode` -/
def PassesCodec (cfg : Configuration) (lowestAddress pc : Word) (row : BytecodeRow) : Prop :=
  ∃ v, row.variant = some v ∧ CodecChecks cfg lowestAddress pc row v

/-- **Every lowered row of `I` passes the codec checks.** Let instruction `i` of `I` lower under
`cfg` at lowest address `ℓ` and PC `pc` to `row`. Then `row` passes the checks at `pc`.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::place_sorted` -/
def LowersCodecRows (I : InstructionSet) (cfg : Configuration) : Prop :=
  ∀ (lowestAddress pc : Word) (i : I.Instr) (row : BytecodeRow),
    I.lower cfg lowestAddress pc i = some row → PassesCodec cfg lowestAddress pc row

/-! ### Word facts -/

/-- **The two ranges of a sign extension.** Let `x` have `n` bits, with $0<n\le64$. Its sign
extension to 64 bits lies below $2^{n-1}$ or at or above $2^{64}-2^{n-1}$. -/
theorem toNat_signExtend_bounds {n : ℕ} (x : BitVec n) (pos : 0 < n) (le : n ≤ 64) :
    (x.signExtend 64).toNat < 2 ^ (n - 1) ∨ 2 ^ 64 - 2 ^ (n - 1) ≤ (x.signExtend 64).toNat := by
  have two : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [show n = n - 1 + 1 by omega, Nat.pow_succ]
    simp only [Nat.add_sub_cancel]
    omega
  have top : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) le
  have hx := x.isLt
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega)]
  rw [two] at hx top ⊢
  generalize 2 ^ (n - 1) = N at *
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

/-- A word in either sign-extension range is sign-extended. -/
private theorem signExtended_of_toNat {w : Word}
    (h : w.toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ w.toNat) : SignExtended32 w := by
  unfold SignExtended32
  apply BitVec.eq_of_toNat_eq
  have hw := w.isLt
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  split <;> rename_i hm <;>
    simp only [decide_eq_true_eq, Nat.reduceSub, Nat.reducePow] at hm h hw ⊢ <;> omega

/-- **A sign-extended word lies in one of the two ranges.** It is below $2^{31}$ or at or above
$2^{64}-2^{31}$. So adding it moves the high word by at most one. -/
theorem SignExtended32.toNat_bounds {w : Word} (h : SignExtended32 w) :
    w.toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ w.toNat := by
  unfold SignExtended32 at h
  rw [h]
  exact toNat_signExtend_bounds _ (by decide) (by decide)

/-- A word below $2^{31}$ is sign-extended. -/
private theorem signExtended_of_lt {w : Word} (h : w.toNat < 2 ^ 31) : SignExtended32 w :=
  signExtended_of_toNat (Or.inl h)

/-- The sign extension of at most 32 bits is sign-extended. -/
private theorem signExtended_signExtend {n : ℕ} (x : BitVec n) (pos : 0 < n) (le : n ≤ 32) :
    SignExtended32 (x.signExtend 64) := by
  have small : 2 ^ (n - 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have b := toNat_signExtend_bounds x pos (by omega)
  exact signExtended_of_toNat (by omega)

/-- The zero extension of at most 31 bits is sign-extended. -/
private theorem signExtended_setWidth {n : ℕ} (x : BitVec n) (le : n ≤ 31) :
    SignExtended32 (x.setWidth 64) := by
  apply signExtended_of_lt
  rw [BitVec.toNat_setWidth]
  have := x.isLt
  have : 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) le
  have := Nat.mod_le x.toNat (2 ^ 64)
  omega

/-- The high word of a word plus a number below 4096 is the same or one more. -/
private theorem highWord_add_small (c t : Word) (ht : t.toNat < 4096) :
    highWord (c + t) = highWord c ∨ highWord (c + t) = highWord c + 1#32 := by
  have high : ∀ w : Word, (highWord w).toNat = w.toNat / 2 ^ 32 := fun w => by
    have := w.isLt
    simp only [highWord, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hc := c.isLt
  simp only [← BitVec.toNat_inj, BitVec.toNat_add, high, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod] at hc ⊢
  omega

/-- The access immediate $\mathrm{sext}(o)-\ell$ of a 12-bit offset lies in the access window. -/
private theorem accessImmOk_sext (x : BitVec 12) (lowestAddress : Word) :
    AccessImmOk lowestAddress (Rv64i.sext x - lowestAddress) := by
  have b : (Rv64i.sext x).toNat < 2 ^ 11 ∨ 2 ^ 64 - 2 ^ 11 ≤ (Rv64i.sext x).toNat :=
    toNat_signExtend_bounds x (by decide) (by decide)
  generalize Rv64i.sext x = s at b ⊢
  have shift : (s + 2048#64).toNat < 4096 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at b ⊢
    omega
  have cancel : s - lowestAddress + lowestAddress = s := by bv_omega
  have split : s - lowestAddress = (0#64 - 2048#64 - lowestAddress) + (s + 2048#64) := by
    bv_omega
  unfold AccessImmOk upperWord
  rw [cancel, split]
  exact ⟨shift, highWord_add_small _ _ shift⟩

/-! ### The variants of lowered rows -/

/-- The load and store variants: the source variants with a memory access. -/
private def sourceAccess : Variant → Bool
  | .LB | .LH | .LW | .LD | .LBU | .LHU | .LWU | .SB | .SH | .SW | .SD
  | .LOAD1_X0 | .LOAD2_X0 | .LOAD4_X0 | .LOAD8_X0 => true
  | _ => false

/-- The variants for which `sourceRow` stores $\mathrm{pc}+\mathrm{imm}$. -/
private def sourceReads : Variant → Bool
  | .JAL | .JAL_X0 | .AUIPC | .BEQ | .BNE | .BLT | .BGE | .BLTU | .BGEU => true
  | _ => false

/-- Every variant of a lowered row of `fullSet`. -/
private def sourceVariants : List Variant :=
  [.ADD, .SUB, .ADDW, .SUBW, .AND, .OR, .XOR, .SLT, .SLTU, .SLL, .SRL, .SRA, .SLLW, .SRLW,
    .SRAW, .AUIPC, .JAL, .JAL_X0, .JALR, .JALR_X0, .BEQ, .BNE, .BLT, .BGE, .BLTU, .BGEU, .LB,
    .LH, .LW, .LD, .LBU, .LHU, .LWU, .LOAD1_X0, .LOAD2_X0, .LOAD4_X0, .LOAD8_X0, .SB, .SH, .SW,
    .SD, .NOOP, .ECALL, .EBREAK, .SUCCESS, .ADVICE]

/-- In every configuration, a lowered variant has an access exactly when it is a load or a store,
and reads its target exactly when `sourceRow` stores the target. Both tests read only the
`zicclsm` and `ap` flags. -/
private theorem sourceVariant_tests (cfg : Configuration) : ∀ v ∈ sourceVariants,
    hasAccess cfg v = sourceAccess v ∧ readsTarget cfg v = sourceReads v := by
  have flags : ∀ v, hasAccess cfg v =
      hasAccess (Configuration.withFlags cfg.zicclsm cfg.ap) v := fun v => by
    unfold hasAccess
    rw [Bytecode.Variant.lineFor_eq_withFlags cfg v]
  intro v hv
  rw [flags v, Protocol.Configured.readsTarget_eq_withFlags cfg]
  revert v
  generalize cfg.zicclsm = z
  generalize cfg.ap = a
  cases z <;> cases a <;> decide

/-- No lowered variant that reads its target has an access. -/
private theorem sourceReads_noAccess :
    ∀ v ∈ sourceVariants, sourceReads v = true → sourceAccess v = false := by
  decide

/-- `sourceRow` stores the target exactly for the variants of `sourceReads`. -/
private theorem sourceRow_pcPlusImm (pc imm : Word) (v : Variant) (rs1 rs2 rd : Reg) :
    (sourceRow pc imm v rs1 rs2 rd).pcPlusImm =
      if sourceReads (if rd = 0 then withRdX0 v else v) then pc + imm else pc := by
  simp only [sourceRow]
  generalize (if rd = 0 then withRdX0 v else v) = w
  cases w <;> rfl

/-- The checks read only the variant, the immediate and `PCImm` of a row. -/
private theorem PassesCodec.congr {cfg : Configuration} {lowestAddress pc : Word}
    {row row' : BytecodeRow} (passes : PassesCodec cfg lowestAddress pc row)
    (variant : row'.variant = row.variant) (imm : row'.imm = row.imm)
    (target : row'.pcPlusImm = row.pcPlusImm) : PassesCodec cfg lowestAddress pc row' := by
  obtain ⟨v, hv, checks⟩ := passes
  refine ⟨v, variant.trans hv, ⟨fun h => ?_, fun h => ?_, checks.targetNoAccess, ?_⟩⟩
  · rw [imm]; exact checks.access h
  · rw [imm]; exact checks.signExtended h
  · rw [target, imm]; exact checks.target

/-- **A source row passes the codec checks.** Let `v` and its destination-zero variant be
lowered variants with the same access test. Let the immediate pass the immediate check of that
test. Then `sourceRow` passes the checks. -/
private theorem sourceRow_passesCodec {cfg : Configuration} {lowestAddress pc imm : Word}
    {v : Variant} {rs1 rs2 rd : Reg} (mem : v ∈ sourceVariants)
    (memX0 : withRdX0 v ∈ sourceVariants) (same : sourceAccess (withRdX0 v) = sourceAccess v)
    (access : sourceAccess v = true → AccessImmOk lowestAddress imm)
    (signed : sourceAccess v = false → SignExtended32 imm) :
    PassesCodec cfg lowestAddress pc (sourceRow pc imm v rs1 rs2 rd) := by
  have target := sourceRow_pcPlusImm pc imm v rs1 rs2 rd
  have variant : (sourceRow pc imm v rs1 rs2 rd).variant =
      some (if rd = 0 then withRdX0 v else v) := rfl
  generalize hw : (if rd = 0 then withRdX0 v else v) = w at target variant
  have hmem : w ∈ sourceVariants ∧ sourceAccess w = sourceAccess v := by
    rw [← hw]; split
    · exact ⟨memX0, same⟩
    · exact ⟨mem, rfl⟩
  obtain ⟨hacc, hreads⟩ := sourceVariant_tests cfg w hmem.1
  refine ⟨w, variant, ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩⟩
  · exact access (by rw [← hmem.2, ← hacc]; exact h)
  · exact signed (by rw [← hmem.2, ← hacc]; exact h)
  · rw [hacc]; rw [hreads] at h; exact sourceReads_noAccess w hmem.1 h
  · rw [hreads]; exact target

/-- An `ADVICE` row with `PCImm` the PC and a sign-extended immediate passes the checks. -/
private theorem adviceRow_passesCodec {cfg : Configuration} {lowestAddress pc : Word}
    {row : BytecodeRow} (variant : row.variant = some .ADVICE) (target : row.pcPlusImm = pc)
    (signed : SignExtended32 row.imm) : PassesCodec cfg lowestAddress pc row := by
  obtain ⟨hacc, hreads⟩ := sourceVariant_tests cfg .ADVICE (by decide)
  refine ⟨.ADVICE, variant, ⟨fun h => ?_, fun _ => signed, fun h => ?_, ?_⟩⟩
  · rw [hacc] at h; exact absurd h (by decide)
  · rw [hreads] at h; exact absurd h (by decide)
  · rw [hreads]; exact target

/-! ### The members -/

/-- **Every RV64IM source row passes the codec checks.** This holds for every configuration,
lowest address and PC. A load or store has immediate $\mathrm{sext}(o)-\ell$ for a 12-bit
offset $o$, which lies in the access window. Every other immediate is a sign-extended value of
at most 32 bits, a shift amount or a small code. `sourceRow` stores the canonical `PCImm`.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
theorem rowOf_passesCodec (cfg : Configuration) (lowestAddress pc : Word) (i : Rv64i.Instr) :
    PassesCodec cfg lowestAddress pc (rowOf lowestAddress pc i) := by
  cases i with
  | lui rd imm | auipc rd imm | jal rd imm | jalr rd _ imm | addiw rd _ imm =>
    exact sourceRow_passesCodec (by decide) (by decide) (by decide)
      (fun h => absurd h (by decide)) (fun _ => signExtended_signExtend _ (by decide) (by decide))
  | branch o _ _ imm | opImm o _ _ imm =>
    cases o <;> exact sourceRow_passesCodec (by decide) (by decide) (by decide)
      (fun h => absurd h (by decide)) (fun _ => signExtended_signExtend _ (by decide) (by decide))
  | load o _ _ imm | store o _ _ imm =>
    cases o <;> exact sourceRow_passesCodec (by decide) (by decide) (by decide)
      (fun _ => accessImmOk_sext imm lowestAddress) (fun h => absurd h (by decide))
  | shiftImm o _ _ shamt | shiftImmW o _ _ shamt =>
    cases o <;> exact sourceRow_passesCodec (by decide) (by decide) (by decide)
      (fun h => absurd h (by decide)) (fun _ => signExtended_setWidth shamt (by decide))
  | op o _ _ _ | opW o _ _ _ =>
    cases o <;> exact sourceRow_passesCodec (by decide) (by decide) (by decide)
      (fun h => absurd h (by decide)) (fun _ => signExtended_of_lt (by decide))
  | fence | ecall | ebreak | success =>
    exact sourceRow_passesCodec (by decide) (by decide) (by decide)
      (fun h => absurd h (by decide)) (fun _ => signExtended_of_lt (by decide))
  | mulDiv o rd _ _ | mulDivW o rd _ _ =>
    refine sourceRow_passesCodec (by decide) (by decide) (by decide)
      (fun h => absurd h (by decide)) (fun _ => ?_)
    split
    · exact signExtended_of_lt (by decide)
    · cases o <;> exact signExtended_of_lt (by decide)

/-- **The lowered rows of RV64IM pass the codec checks.** An admitted M instruction keeps the
row of `rowOf` and adds only its operation.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
theorem rv64im_lowersCodecRows (cfg : Configuration) : LowersCodecRows rv64im cfg := by
  intro lowestAddress pc i row lower
  change Rv64i.Configured.lower cfg lowestAddress pc i = some row at lower
  unfold Rv64i.Configured.lower at lower
  split at lower
  · cases lower
  · obtain rfl := Option.some.inj lower
    have base := rowOf_passesCodec cfg lowestAddress pc i
    cases i <;> exact base.congr rfl rfl rfl

/-- **The lowered rows of Zbc pass the codec checks.** Each is an `ADVICE` row, or a `NOOP` row
for destination `x0`, with a small immediate and `PCImm` the PC.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
theorem zbcSet_lowersCodecRows (cfg : Configuration) : LowersCodecRows zbcSet cfg := by
  intro lowestAddress pc i row lower
  change (if cfg.zbc then some (i.row pc) else none) = some row at lower
  split at lower
  · obtain rfl := Option.some.inj lower
    have signed : SignExtended32 (if i.rd = 0 then 0 else i.op.adviceCode) := by
      split
      · exact signExtended_of_lt (by decide)
      · generalize i.op = o
        cases o <;> exact signExtended_of_lt (by decide)
    exact PassesCodec.congr (sourceRow_passesCodec (cfg := cfg) (lowestAddress := lowestAddress)
      (pc := pc) (v := .ADVICE) (rs1 := i.rs1) (rs2 := i.rs2) (rd := i.rd) (by decide)
      (by decide) (by decide) (fun h => absurd h (by decide)) (fun _ => signed)) rfl rfl rfl
  · cases lower

/-- **The lowered rows of Xgf128 pass the codec checks.** Each is an `ADVICE` row with a small
immediate and `PCImm` the PC.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
theorem gf128Set_lowersCodecRows (cfg : Configuration) : LowersCodecRows gf128Set cfg := by
  intro lowestAddress pc i row lower
  change (if cfg.xgf128 then some (BinaryJoltQed.Full.Gf128Set.row pc i) else none) = some row
    at lower
  split at lower
  · obtain rfl := Option.some.inj lower
    refine adviceRow_passesCodec rfl rfl (signExtended_of_lt ?_)
    show (BinaryJoltQed.Full.Gf128Set.adviceCode i.op).toNat < 2 ^ 31
    generalize i.op = o
    cases o <;> decide
  · cases lower

/-- **The lowered rows of Xkeccak pass the codec checks.** Each is an `ADVICE` row with a small
immediate and `PCImm` the PC.
`crates/binary-jolt-arith/src/bytecode/ports.rs::MemoryCall::lower_port_call` -/
theorem keccakSet_lowersCodecRows (cfg : Configuration) : LowersCodecRows keccakSet cfg := by
  intro lowestAddress pc i row lower
  change (if cfg.xkeccak then some (BinaryJoltQed.Full.Keccak.row pc i) else none) = some row
    at lower
  split at lower
  · obtain rfl := Option.some.inj lower
    refine adviceRow_passesCodec rfl rfl (signExtended_of_lt ?_)
    show (BinaryJoltQed.Full.Keccak.adviceCode i).toNat < 2 ^ 31
    cases i <;> decide
  · cases lower

/-- **The lowered rows of Xbigint pass the codec checks.** Each is an `ADVICE` row with a small
immediate and `PCImm` the PC.
`crates/binary-jolt-arith/src/bytecode/ports.rs::MemoryCall::lower_port_call` -/
theorem bigintSet_lowersCodecRows (cfg : Configuration) : LowersCodecRows bigintSet cfg := by
  intro lowestAddress pc i row lower
  change (if cfg.xbigint then some (BinaryJoltQed.Full.Bigint.row pc i) else none) = some row
    at lower
  split at lower
  · obtain rfl := Option.some.inj lower
    refine adviceRow_passesCodec rfl rfl (signExtended_of_lt ?_)
    show (BitVec.ofNat 64 (BinaryJoltQed.Full.Bigint.adviceCode i)).toNat < 2 ^ 31
    rcases i with m | m <;> cases m <;> decide
  · cases lower

/-- **The lowered rows of the full instruction set pass the codec checks.** Read the instruction
as a present member and an instruction of that member. The lemma of that member applies.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode` -/
theorem fullSet_lowersCodecRows (cfg : Configuration) : LowersCodecRows (fullSet cfg) cfg := by
  rintro lowestAddress pc ⟨⟨m, present⟩, i⟩ row lower
  cases m with
  | base => exact rv64im_lowersCodecRows cfg lowestAddress pc i row lower
  | zbc => exact zbcSet_lowersCodecRows cfg lowestAddress pc i row lower
  | gf128 => exact gf128Set_lowersCodecRows cfg lowestAddress pc i row lower
  | keccak => exact keccakSet_lowersCodecRows cfg lowestAddress pc i row lower
  | bigint => exact bigintSet_lowersCodecRows cfg lowestAddress pc i row lower

end BinaryJoltQed.Piop.Composition.Full.Program
