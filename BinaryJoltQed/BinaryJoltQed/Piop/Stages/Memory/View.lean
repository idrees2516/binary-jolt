import BinaryJoltQed.Piop.Stages.Layout
import BinaryJoltQed.Piop.Stages.Zicclsm.Admitted

/-!
# The memory view of an admitted instance

`memory.read` and `memory.value`, and their forms with straddle ports, read three things of an
admitted proof: its layout (the trace exponent and the chunk widths), its public rows (the
program's packed rows, the initial RAM, the I/O mask and the I/O words) and its protected RAM
word intervals. They also use one admission check: `log K_ram ≥ 5`, so that the register point
`a_reg` is the top five coordinates of `a_ram`. `MemoryView` holds exactly these, so that the
same stages serve plain RV64I (`Verifier.Admitted.memoryView`) and `RV64I_Zicclsm`
(`ZicclsmAdmitted.memoryView`) with one instance record each.

## Main definitions

* `MemoryView`: the layout, the public rows, the protected words and `log K_ram ≥ 5`.
* `Verifier.Admitted.memoryView`: the view of an admitted RV64I proof, also a coercion.
* `ZicclsmAdmitted.memoryView`: the view of an admitted `RV64I_Zicclsm` proof.
-/

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol

/-- **What the memory stages read of an admitted proof**: the layout, the public rows at its
address exponents, the protected RAM word intervals $[s, e)$ that `memory.read` weights
(`common/src/protected_words.rs::ProtectedWords::ranges`) and the admission check
`log K_ram ≥ 5`. Rust rejects a smaller exponent with `RamExponentTooSmall`
(`crates/binary-jolt-verifier/src/statement.rs:610-612`); the bound is the register count's
exponent, 5, for RV64I and for `RV64I_Zicclsm`
(`crates/binary-jolt-arith/src/configuration.rs:182-190`). -/
structure MemoryView where
  /-- The trace exponent and the chunk widths. -/
  layout : StageLayout
  /-- `log K_ram ≥ 5`: the register point `a_reg` is the top five coordinates of `a_ram`. -/
  ramFive : 5 ≤ layout.logKRam
  /-- The public rows of the program, with its RAM and I/O data.
  `crates/binary-jolt-verifier/src/public/bytecode.rs::packed_columns` (lines 33-83) -/
  pub : Tables.PublicRows layout.logKRam layout.logKBytecode
  /-- The protected RAM word intervals $[s, e)$. -/
  protectedWords : List (ℕ × ℕ)

namespace MemoryView

variable (V : MemoryView)

/-- `log_T`, the number of cycle bits. -/
abbrev logT : ℕ := V.layout.logT

/-- The chunk widths of the bytecode index and of the RAM address. -/
abbrev widths : Layout.ChunkWidths := V.layout.widths

/-- `log_K_ram`, the sum of the RAM chunk widths. -/
abbrev logKRam : ℕ := V.layout.logKRam

/-- `log_K_bytecode`, the sum of the bytecode chunk widths. -/
abbrev logKBytecode : ℕ := V.layout.logKBytecode

/-- A Boolean trace of `2^{log_T}` rows of 256 columns. -/
abbrev BitTable : Type := V.layout.BitTable

attribute [coe] MemoryView.layout

instance : CoeOut MemoryView StageLayout := ⟨MemoryView.layout⟩

end MemoryView

/-- **The memory view of an admitted `RV64I_Zicclsm` proof**: its layout, public rows and
protected words, with `log K_ram ≥ 5` from the admission check (`ZicclsmAdmitted.ramFive`). -/
abbrev ZicclsmAdmitted.memoryView (adm : ZicclsmAdmitted) : MemoryView :=
  ⟨adm.layout, adm.ramFive, adm.pub, adm.protectedWords⟩

end BinaryJoltQed.Piop.Stages

namespace BinaryJoltQed.Verifier.Admitted

open BinaryJoltQed.Piop.Stages

/-- **The memory view of an admitted RV64I proof**: its layout, public rows and protected words,
with `log K_ram ≥ 5` from the admitted exponent range (`Admitted.dims`). -/
@[coe] abbrev memoryView (adm : Admitted) : MemoryView :=
  ⟨adm.layout, adm.dims.ram.1, adm.pub, adm.protectedWords⟩

instance : CoeOut Admitted MemoryView := ⟨memoryView⟩

end BinaryJoltQed.Verifier.Admitted
