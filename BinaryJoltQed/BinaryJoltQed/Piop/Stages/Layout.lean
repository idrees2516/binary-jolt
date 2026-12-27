import BinaryJoltQed.Protocol.Tables.Committed
import BinaryJoltQed.Verifier.Admit

/-!
# The layout numbers of the trace stages

`reduce.cycles` and `open.columns`, and the mirror tests that feed them, read only two numbers of
an admitted proof, the trace exponent `log_T` and the chunk widths of the bytecode index and the
RAM address, and one fact about them: the columns of the Variant router lie in sheet 0. Their
claims, error bounds and certificates hold for every value of these numbers.

That fact bounds only the RAM chunks and the Variant router's columns. It does not place the
bytecode chunks in sheet 0, though the native bytecode and mirror terms read them there: Rust
moves a chunk that would cross a sheet boundary to the next sheet
(`crates/binary-jolt-arith/src/layout.rs:614-631`), so RAM widths `[5,5,5,5,5]` end the Variant
columns at 236 and a bytecode chunk of width 5 then starts at column 256. Connecting a
`StageLayout` to Rust's chunk placement needs every used column in sheet 0
(`Layout.Admissible`). That Rust's default chunk widths
(`crates/binary-jolt-arith/src/layout.rs:427-449`) satisfy it is not proved here.
`StageLayout` holds exactly these, so the same certified stages serve every configuration
whose admission yields them: plain RV64I (`Verifier.Admitted.layout`) and the configurations with
more sheets or growth columns, whose sheet counts the committed table (`SizedTable`) carries.

## Main definitions

* `StageLayout`: the trace exponent, the chunk widths and the sheet-0 bound of the Variant
  router's columns.
* `StageLayout.logKRam`, `StageLayout.logKBytecode`, `StageLayout.BitTable`: the address
  exponents the widths give, and a Boolean trace of `2^{log_T}` rows of 256 columns.
* `bitsField`: a Boolean table with each bit read as `0` or `1`.
* `Verifier.Admitted.layout`: the layout of an admitted RV64I proof, also a coercion.
-/

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol

/-- **The layout numbers the trace stages read**: the trace exponent `log_T` (a trace of
`2^{log_T}` cycles) and the chunk widths of the bytecode index and of the RAM address. Admission
checks `log_T` (`crates/binary-jolt-verifier/src/proof.rs:328-340`, `check_trace_exponent`; the
getter is `crates/binary-jolt-verifier/src/statement.rs:942-945`, `CheckedInputs::log_T`), and
`crates/binary-jolt-arith/src/layout.rs::Layout::new_with_configuration` (lines 428-445) chooses
the widths from `log_K_bytecode` and `log_K_ram`. -/
structure StageLayout where
  /-- `log_T`, the number of cycle bits. -/
  logT : ℕ
  /-- The chunk widths of the bytecode index and of the RAM address. -/
  widths : Layout.ChunkWidths
  /-- The columns of the Variant router, which end after the last RAM chunk's indicators
  (`crates/binary-jolt-arith/src/layout.rs::Layout::variant_columns`, lines 772-777), lie in
  sheet 0. This says nothing of the bytecode chunks; `Layout.Admissible` places them too. -/
  variantEnd_le : Tables.variantEnd widths ≤ 256

namespace StageLayout

variable (L : StageLayout)

/-- `log_K_ram`, the sum of the RAM chunk widths. -/
abbrev logKRam : ℕ := Tables.logKRam L.widths

/-- `log_K_bytecode`, the sum of the bytecode chunk widths. -/
abbrev logKBytecode : ℕ := Tables.logKBytecode L.widths

/-- A Boolean trace of `2^{log_T}` rows of 256 columns. -/
abbrev BitTable : Type := Fin (2 ^ L.logT) → Fin 256 → Bool

end StageLayout

/-- A Boolean table of `2^n` rows of 256 columns with each bit read as a field element, false as
`0` and true as `1`. The row exponent `n` is read off the table's type, so a table of any
admitted proof fits. -/
def bitsField {n : ℕ} (bits : Fin (2 ^ n) → Fin 256 → Bool) :
    Fin (2 ^ n) → Fin 256 → Verifier.Transcript.F128 :=
  fun cycle column => Tables.ofBool (bits cycle column)

end BinaryJoltQed.Piop.Stages

namespace BinaryJoltQed.Verifier.Admitted

open BinaryJoltQed.Protocol BinaryJoltQed.Piop.Stages

/-- Appending chunks does not lower the number of occupied columns. -/
private theorem startAt_append_le (s : ℕ) (xs ys : List ℕ) :
    Layout.startAt s xs xs.length ≤ Layout.startAt s (xs ++ ys) (xs ++ ys).length := by
  induction xs generalizing s with
  | nil => exact Layout.le_startAt _ _ _
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, Layout.startAt]
    exact ih _

variable (adm : Admitted)

/-- **The layout of an admitted RV64I proof**: its trace exponent and its chunk widths. The
Variant router's columns lie in sheet 0 because the whole layout does (`Admitted.admissible`). -/
@[coe] abbrev layout : StageLayout :=
  ⟨adm.logT, adm.widths,
    (startAt_append_le Layout.fixedColumns adm.widths.ram adm.widths.bytecode).trans
      adm.admissible⟩

instance : Coe Admitted StageLayout := ⟨layout⟩

@[simp] theorem layout_logT : adm.layout.logT = adm.logT := rfl

@[simp] theorem layout_widths : adm.layout.widths = adm.widths := rfl

@[simp] theorem layout_logKRam : adm.layout.logKRam = adm.logKRam := rfl

@[simp] theorem layout_logKBytecode : adm.layout.logKBytecode = adm.logKBytecode := rfl

end BinaryJoltQed.Verifier.Admitted
