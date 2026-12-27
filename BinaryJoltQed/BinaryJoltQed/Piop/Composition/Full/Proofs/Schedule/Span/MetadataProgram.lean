import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.PlacedContext

/-!
# The RV64I view of a public program

`Verifier.Admitted` holds a `TrustedProgram`, whose rows must be RV64I rows. A program of a
configuration with M, Zbc, Xgf128, Xkeccak or Xbigint has other rows. The epoch-1 composition
meets the same mismatch and resolves it by putting an RV64I view of the program in the admitted
context: a FENCE at each valid row, with the program's metadata, image and extent. The cycle
reduction reads only the trace exponent and the widths of its context, and admission reads the
metadata, the image and the extent, so the view gives the same context. The configured rows
enter only the bytecode argument, through `Memory.Bytecode.NativeConfiguration`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points`

This module builds that view for a public source of any configuration, with no premise on the
rows.

## Main definitions

* `fenceRows`: the FENCE rows at the valid rows of a program table.
* `PublicSource.metadataProgram`: the RV64I view of a public source as a trusted program.
* `Instance.publicContext`: the placed context of a full statement with a public program.

## Main results

* `fenceRows_extent`, `fenceRows_encoded`: the FENCE rows have the program's extent and are
  encoded RV64I source rows.
* `PublicSource.metadataProgram_atFrame`: the view is at the frame, so `Instance.placedContext`
  applies to it.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Protocol Verifier
open Protocol.Tables (PublicRows)
open BinaryJoltQed.Full (InstructionSet)

section Fence

variable (m : ProgramMetadata) (code : BytecodeRows)

def fenceRows : BytecodeRows :=
  let rows := code.toRows m.pcBase m.logKBytecode
  let zero := Array.replicate (2 ^ m.logKBytecode) (0 : UInt64)
  let registers := Array.ofFn fun k => if rows.valid k then (1 : UInt64) else 0
  { imm := zero
    pcImm := Array.ofFn fun k => if rows.valid k then UInt64.ofBitVec (rows.pc k) else 0
    variant := Array.ofFn fun k =>
      if rows.valid k then UInt64.ofBitVec (BitVec.twoPow 64 35) else 0
    shiftKind := zero
    accessKind := zero
    keyKind := zero
    rs1Ra := registers
    rs2Ra := registers
    rdWa := registers
    flags := Array.ofFn fun k => if rows.valid k then 4 else 0 }

/-- The protected code interval depends only on the valid addresses. -/
theorem fenceRows_extent (sized : code.Sized m.logKBytecode) :
    (fenceRows m code).extent = code.extent := by
  have size : code.flags.size = 2 ^ m.logKBytecode :=
    sized.2.2.2.2.2.2.2.2.2
  have flag (index : ℕ) :
      ((fenceRows m code).flags.getD index 0).toBitVec.getLsbD 2 =
        (code.flags.getD index 0).toBitVec.getLsbD 2 := by
    by_cases bound : index < 2 ^ m.logKBytecode
    · let k : Fin (2 ^ m.logKBytecode) := ⟨index, bound⟩
      let rows := code.toRows m.pcBase m.logKBytecode
      change _ = rows.valid k
      cases valid : rows.valid k <;> unfold rows k at valid <;>
        simp [fenceRows, Array.getD, bound, valid]
    · simp [fenceRows, Array.getD, bound, size]
  unfold BytecodeRows.extent
  have same : (fenceRows m code).flags.size = code.flags.size := by
    simp [fenceRows, size]
  simp only [same, flag]

/-- A PC in a table of at most $2^{28}$ entries crosses at most one high-word boundary. -/
private theorem fence_pcWindow (aperture : (code.toRows m.pcBase m.logKBytecode).PcRangeFits)
    (k : Fin (2 ^ m.logKBytecode)) :
    ∃ digit : Fin 4, highWord ((code.toRows m.pcBase m.logKBytecode).pc k) =
      pcWindow m.pcBase.toBitVec digit.val := by
  let pc := (code.toRows m.pcBase m.logKBytecode).pc k
  have fits : m.pcBase.toBitVec.toNat + 4 * 2 ^ m.logKBytecode ≤ 2 ^ 64 :=
    aperture.fits
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) m.dimension.2
  have value : pc.toNat = m.pcBase.toBitVec.toNat + 4 * k.val := by
    change (m.pcBase.toBitVec + BitVec.ofNat 64 (4 * k.val)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have range : (highWord pc).toNat = (highWord m.pcBase.toBitVec).toNat ∨
      (highWord pc).toNat = (highWord m.pcBase.toBitVec).toNat + 1 := by
    simp only [highWord, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  change ∃ digit : Fin 4, highWord pc = _
  rcases range with same | next
  · refine ⟨1, ?_⟩
    change highWord pc = highWord m.pcBase.toBitVec - 1 + 1
    rw [sub_add_cancel]
    exact BitVec.eq_of_toNat_eq same
  · refine ⟨2, ?_⟩
    change highWord pc = highWord m.pcBase.toBitVec - 1 + (1 + 1)
    rw [← add_assoc, sub_add_cancel]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 by rfl]
    omega

/-- Reading a register or variant mask recovers its single set bit. -/
private theorem fence_selector (q : Fin (2 ^ 6)) :
    (BitVec.twoPow 64 35).getLsbD q.val = decide (q = (35 : Fin (2 ^ 6))) := by
  simp [Fin.ext_iff]

/-- A nonzero register mask in the metadata selects only register zero. -/
private theorem fence_zeroRegister (u : Fin (2 ^ 5)) :
    (1 : UInt64).toBitVec.getLsbD u.val = decide (u.val = 0) := by
  change (1 : BitVec 64).getLsbD u.val = _
  simp

/-- Each metadata array has exactly one entry per geometric PC. -/
private theorem fence_readArray {α : Type} {n : ℕ} (f : Fin n → α) (k : Fin n)
    (fallback : α) :
    (Array.ofFn f).getD k.val fallback = f k := by
  simp [Array.getD]

/-- The immediate and the three kind masks are zero at every address. -/
private theorem fence_readZero {n : ℕ} (k : Fin n) :
    (Array.replicate n (0 : UInt64)).getD k.val 0 = 0 := by
  simp [Array.getD]

/-- Every active metadata row stores FENCE. -/
private theorem fenceRows_active (k : Fin (2 ^ m.logKBytecode)) :
    let rows := (fenceRows m code).toRows m.pcBase m.logKBytecode
    let original := code.toRows m.pcBase m.logKBytecode
    original.valid k = true → rows.valid k = true →
    StoresRow rows k (Rv64i.rowOf m.lowestAddress.toBitVec (rows.pc k) .fence) := by
  intro rows original live valid
  let masks := fenceRows m code
  have variant : masks.variant.getD k.val 0 = UInt64.ofBitVec (BitVec.twoPow 64 35) := by
    unfold original at live
    simp only [masks, fenceRows, fence_readArray, live, ite_true]
  have flags : masks.flags.getD k.val 0 = 4 := by
    unfold original at live
    simp only [masks, fenceRows, fence_readArray, live, ite_true]
  have registers : masks.rs1Ra.getD k.val 0 = 1 := by
    unfold original at live
    simp only [masks, fenceRows, fence_readArray, live, ite_true]
  have target : masks.pcImm.getD k.val 0 = UInt64.ofBitVec (original.pc k) := by
    unfold original at live ⊢
    simp only [masks, fenceRows, fence_readArray, live, ite_true]
  have zero := fence_readZero k
  have reg (u : Fin (2 ^ 5)) :
      (masks.rs1Ra.getD k.val 0).toBitVec.getLsbD u.val = decide (u.val = 0) := by
    rw [registers]; exact fence_zeroRegister u
  have empty (i : ℕ) : ((Array.replicate (2 ^ m.logKBytecode) (0 : UInt64)).getD
      k.val 0).toBitVec.getLsbD i = false := by
    rw [zero]
    exact BitVec.getLsbD_zero
  refine ⟨valid, ⟨35, .NOOP, rfl, rfl, ?_⟩, fun s => empty s.val, fun s => empty s.val,
    fun s => empty s.val, ?_, ?_, Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
    reg, reg, reg, congrArg UInt64.toBitVec zero, congrArg UInt64.toBitVec target⟩
  · intro q
    change (masks.variant.getD k.val 0).toBitVec.getLsbD q.val = _
    rw [variant]
    exact fence_selector q
  · change (masks.flags.getD k.val 0).toBitVec.getLsbD 0 = false
    rw [flags]; rfl
  · change (masks.flags.getD k.val 0).toBitVec.getLsbD 1 = false
    rw [flags]; rfl

/-- The RV64I rows satisfy the packed identities and each valid row lowers from FENCE. -/
theorem fenceRows_encoded (aperture : (code.toRows m.pcBase m.logKBytecode).PcRangeFits)
    (first : (code.toRows m.pcBase m.logKBytecode).valid ⟨0, Nat.two_pow_pos _⟩ = true) :
    let rows := (fenceRows m code).toRows m.pcBase m.logKBytecode
    RowsEncoded m.lowestAddress.toBitVec rows ∧
    Run.SourceRows m.lowestAddress.toBitVec rows ∧
    rows.valid ⟨0, Nat.two_pow_pos _⟩ = true := by
  intro rows
  let original := code.toRows m.pcBase m.logKBytecode
  have valid (k : Fin (2 ^ m.logKBytecode)) : rows.valid k = original.valid k := by
    change ((fenceRows m code).flags.getD k.val 0).toBitVec.getLsbD 2 = _
    simp only [fenceRows, fence_readArray]
    unfold original
    split <;> simp_all
  have active (k : Fin (2 ^ m.logKBytecode)) (live : rows.valid k = true) :=
    fenceRows_active m code k ((valid k).symm.trans live) live
  refine ⟨?_, fun k live => ⟨.fence, rfl, rfl, active k live⟩, (valid _).trans first⟩
  constructor
  · intro k empty
    have originalEmpty := (valid k).symm.trans empty
    unfold original at originalEmpty
    simp only [rows, BytecodeRows.toRows, BytecodeRows.withRam, Exec.PublicData.toRows]
      at originalEmpty ⊢
    simp only [fenceRows, BytecodeRows.toRows, BytecodeRows.withRam, Exec.PublicData.toRows,
      fence_readArray, fence_readZero, originalEmpty, Bool.false_eq_true, ite_false]
    simp
  · intro k live
    have stored := active k live
    obtain ⟨q, v, dense, variant, mask⟩ := stored.variant
    change some BinaryJoltQed.Bytecode.Variant.NOOP = some v at variant
    cases variant
    refine ⟨q, .NOOP, dense, mask, stored.shiftKind, stored.accessKind, stored.keyKind,
      stored.branch, stored.store, ?_, ?_⟩
    · intro access
      contradiction
    · intro _
      rw [stored.imm]
      rfl
  · intro k live
    have stored := active k live
    refine ⟨0, 0, 0, ?_, ?_, ?_⟩
    · intro u; simp only [Fin.ext_iff]; exact stored.rs1 u
    · intro u; simp only [Fin.ext_iff]; exact stored.rs2 u
    · intro u; simp only [Fin.ext_iff]; exact stored.rd u
  · intro k _ live _
    have stored := active k live
    rw [stored.pcImm, stored.imm]
    change rows.pc k = if _ then rows.pc k + 0 else rows.pc k
    simp
  · intro k live
    rw [(active k live).pcImm]
    exact fence_pcWindow m code aperture k

end Fence

section Public

variable {I : InstructionSet} {configuration : _root_.BinaryJoltQed.Bytecode.Configuration}
  {frame : Frame}

/-- **The RV64I view of a public source.** It has the frame's metadata, the source's image and
extent, and a FENCE at each valid row of the source. The source's rows may hold any configured
variant: the view needs only their valid rows, their PC aperture and their first row. Its digest
is the digest of the view, not the program's; the transcript absorbs the program's digest, and
the cycle reduction reads no digest.
`crates/binary-jolt-verifier/src/program.rs::PublicProgram::new` -/
def PublicSource.metadataProgram (source : PublicSource I configuration frame) :
    TrustedProgram where
  logKBytecode := frame.logKBytecode
  pcBase := frame.metadata.pcBase
  entryPc := frame.metadata.entryPc
  lowestAddress := frame.lowestAddress
  rows := fenceRows frame.metadata source.rows
  image := source.image
  digest := (fenceRows frame.metadata source.rows).publicDigest frame.logKBytecode
    frame.metadata.pcBase frame.metadata.entryPc frame.lowestAddress source.image
  digest_eq := rfl
  dimension := frame.metadata.dimension
  sized := by simp [BytecodeRows.Sized, fenceRows]
  imageOk := source.imageOk
  pcRange := ⟨source.pcRange.aligned, source.pcRange.fits⟩
  entryAligned := frame.metadata.entryAligned
  encoded := (fenceRows_encoded frame.metadata source.rows source.pcRange source.first).1
  source := (fenceRows_encoded frame.metadata source.rows source.pcRange source.first).2.1
  first := (fenceRows_encoded frame.metadata source.rows source.pcRange source.first).2.2
  extent := frame.extent
  extent_eq := source.extentOf.trans (fenceRows_extent frame.metadata source.rows source.sized).symm

/-- **The RV64I view of a public source is at the frame.** Its metadata is the frame's, its
FENCE rows have the source's extent, which is the frame's, and the source's image check
(`ImageOutsideRam`) is the image bound.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem PublicSource.metadataProgram_atFrame (source : PublicSource I configuration frame) :
    ProgramAtFrame frame source.metadataProgram :=
  ⟨rfl, rfl, rfl,
    (fenceRows_extent frame.metadata source.rows source.sized).trans source.extentOf.symm,
    source.imageEnd⟩

end Public

namespace Instance

variable {I : InstructionSet} {oracle : CommittedOracle I} {s : Shape} (x : Instance I oracle s)

/-- **The admitted context of a full statement with a public program, at its placement's
widths.** It is `placedContext` at the RV64I view of the source, so it exists for every
configuration, with M, Zbc, Xgf128, Xkeccak or Xbigint, and asks nothing of the rows. The
remaining premise is that the placement's widths pass the layout facts (`placed`), and the
commitment bytes are an argument. Its widths and trace exponent are the shape's
(`placedContext_widths`, `placedContext_logT`), the only fields the cycle reduction reads.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::pack_io`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
def publicContext (source : PublicSource I s.configuration x.frame)
    (placed : PlacementLayoutFacts s) (commitment : ByteArray) : Verifier.Admitted :=
  x.placedContext source.metadataProgram source.metadataProgram_atFrame placed commitment

end Instance

end BinaryJoltQed.Spec.Full.Epoch1
