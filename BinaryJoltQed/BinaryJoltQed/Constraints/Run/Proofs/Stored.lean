import BinaryJoltQed.Constraints.Run.Proofs.Selection
import BinaryJoltQed.Protocol.Constraints.Lemmas

/-!
# The vanishing lane residual fetches a stored row

A valid row of encoded public rows (`Protocol.Configured.RowsEncoded`) sets one variant
selector, whose digits are its kind, branch and store fields, and one indicator for each register
name. These are the fields `StoresRow` asks of a bytecode row, so every valid row stores the row
with that variant, those register names and the row's immediate and `PCImm`. Rust's codec writes
the variant lane and the register lanes of a row in
`crates/binary-jolt-arith/src/codec.rs:183-195` (`Codec::encode`).

With `validSelection`, a cycle whose bytecode chunks are one-hot and whose row-1 lane residual
vanishes fetches a row that stores some bytecode row.

## Main statements

* `storesRow_of_valid`: a valid encoded row stores a bytecode row.
* `storedSelection`: a vanishing row-1 lane residual fetches a row that stores a bytecode row.
-/

namespace BinaryJoltQed.Constraints.Run

open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier.Transcript (F128)
open Rv64i (Word StraddleRecord)
open Bytecode (BytecodeRow Configuration)
open Tables (logKRam logKBytecode PublicRows ofBool)

/-- A register name below 32 survives the cast to an 8-bit name. -/
theorem toNat_ofNat_registerName (r : Fin (2 ^ 5)) : (BitVec.ofNat 8 r.val).toNat = r.val := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans r.isLt (by norm_num))

/-- **A valid encoded row stores a bytecode row**: on encoded public rows, a valid row `k` stores
the bytecode row with the variant that its selector names, the register names that its indicators
name, and its immediate and `PCImm` (`StoresRow`). -/
theorem storesRow_of_valid {a b : ℕ} {cfg : Configuration} {low : Word} {pub : PublicRows a b}
    (encoded : Configured.RowsEncoded cfg low pub) {k : Fin (2 ^ b)} (hv : pub.valid k = true) :
    ∃ row : BytecodeRow, StoresRow cfg pub k row := by
  obtain ⟨q, v, hq, sel, sh, ac, ke, br, st, _, _⟩ := encoded.kinds k hv
  obtain ⟨r₁, r₂, rd, h₁, h₂, h₃⟩ := encoded.registers k hv
  refine ⟨⟨false, none, none, some v, pub.pc k, pub.imm k, 0, pub.pcImm k,
    BitVec.ofNat 8 r₁.val, BitVec.ofNat 8 r₂.val, BitVec.ofNat 8 rd.val⟩,
    hv, ⟨q, v, hq, rfl, sel⟩, sh, ac, ke, br, st, ?_, ?_, ?_, fun u => ?_, fun u => ?_,
    fun u => ?_, rfl, rfl⟩
  · exact (toNat_ofNat_registerName r₁).symm ▸ r₁.isLt
  · exact (toNat_ofNat_registerName r₂).symm ▸ r₂.isLt
  · exact (toNat_ofNat_registerName rd).symm ▸ rd.isLt
  · rw [h₁ u, toNat_ofNat_registerName]
    exact decide_eq_decide.mpr Fin.ext_iff
  · rw [h₂ u, toNat_ofNat_registerName]
    exact decide_eq_decide.mpr Fin.ext_iff
  · rw [h₃ u, toNat_ofNat_registerName]
    exact decide_eq_decide.mpr Fin.ext_iff

/-- **A vanishing lane residual fetches a stored row**: if the bytecode chunks of cycle `j` are
one-hot and the lane residual of row 1 of the configured routed witness vanishes at `j`, then the
row `k` that cycle `j` fetches stores some bytecode row. `validSelection` makes `k` valid and
`storesRow_of_valid` gives the row. -/
theorem storedSelection {T : ℕ} {w : Layout.ChunkWidths}
    {pub : PublicRows (logKRam w) (logKBytecode w)} {cfg : Configuration} {low : Word}
    (encoded : Configured.RowsEncoded cfg low pub) (B : Fin T → Fin 256 → Bool)
    (rs : List StraddleRecord) (rt : ConfiguredRoutes cfg) (j : Fin T)
    (hot : ∀ c ∈ Layout.constraintChunks w, Tables.OneHot (B j) c.1 c.2)
    (zero : Tables.laneResidual Encoding.theta
      (routedWitness w (fun t c => ofBool (B t c)) rs pub rt) 1 j = 0) :
    ∃ (k : Fin (2 ^ logKBytecode w)) (row : BytecodeRow),
      Layout.bytecodeIndex w (B j) = k.val ∧ StoresRow cfg pub k row := by
  obtain ⟨bound, read⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) w B j
    (fun c hc => hot c (by simp [Layout.constraintChunks, hc]))
  obtain ⟨row, stored⟩ :=
    storesRow_of_valid encoded (validSelection encoded B rs rt j ⟨_, bound⟩ read zero)
  exact ⟨_, row, rfl, stored⟩

end BinaryJoltQed.Constraints.Run
