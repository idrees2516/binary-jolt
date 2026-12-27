import BinaryJoltQed.Piop.Composition.Full.Program.Statements
import BinaryJoltQed.Run.Sound.Sound

/-!
# Only the selected halt of the full instruction set lowers to a halt row

Rust's halt test on the final row of a committed program checks its variant, its immediate and
its source registers. This module shows that the variant alone pins the instruction, for every
member of `fullSet cfg`.

* The base member RV64IM lowers through `rowOf`. Only `EBREAK` gives variant `EBREAK`, and only
  `jolt.success` gives variant `SUCCESS` (`Run.Sound.eq_haltInstr_of_variant`). The M
  instructions give `ADVICE` or `NOOP` rows.
* Zbc, Xgf128, Xkeccak and Xbigint lower to `ADVICE` rows, or to `NOOP` rows for a Zbc
  instruction with destination `x0`. No such row has a halt variant.

So `LowersHaltsOnly` holds for `fullSet cfg` and its halt selector `fullHaltSelector cfg`. Then a
committed table that encodes a `fullSet` source gives the halt facts `FinalPcHalts`, with no
further premise.

## Main statements

* `rv64im_eq_haltInstr_of_lower`, `rv64im_lower_variant_ne_halt_of_inM`: the base member.
* `zbcSet_lower_variant_ne_halt`, `gf128Set_lower_variant_ne_halt`,
  `keccakSet_lower_variant_ne_halt`, `bigintSet_lower_variant_ne_halt`: the other members.
* `fullSet_lowersHaltsOnly`: only the selected halt of `fullSet cfg` lowers to a halt row.
* `fullSet_finalPcHalts`: the halt facts of a committed `fullSet` program.
-/

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (BytecodeRow Configuration Variant)
open BinaryJoltQed.Full (fullSet fullHaltSelector rv64im zbcSet gf128Set keccakSet bigintSet
  Member PresentMember)
open BinaryJoltQed.Protocol (haltVariant)
open BinaryJoltQed.Rv64i (Word)

/-- The halt variants are `EBREAK` and `SUCCESS`. -/
private theorem haltVariant_cases (panic : Bool) :
    haltVariant panic = .EBREAK ∨ haltVariant panic = .SUCCESS := by
  cases panic
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- An `ADVICE` variant is no halt variant. -/
private theorem advice_ne_haltVariant (panic : Bool) : Variant.ADVICE ≠ haltVariant panic := by
  cases panic <;> decide

/-! ### The base member -/

/-- **Only the selected halt of RV64IM lowers to a halt row.** Let an RV64IM instruction `i`
lower to a row whose variant is `haltVariant panic`. Then `i` is `EBREAK` for a panic and
`jolt.success` otherwise.

The lowered row is `rowOf` with an operation added in its mode field. So its variant is the
variant of `rowOf`, and `Run.Sound.eq_haltInstr_of_variant` applies.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::variant`,
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
theorem rv64im_eq_haltInstr_of_lower {cfg : Configuration} {lowestAddress pc : Word}
    {i : Rv64i.Instr} {row : BytecodeRow} {panic : Bool}
    (lower : rv64im.lower cfg lowestAddress pc i = some row)
    (variant : row.variant = some (haltVariant panic)) : i = Run.haltInstr panic := by
  have same : row.variant = (Rv64i.rowOf lowestAddress pc i).variant := by
    change Rv64i.Configured.lower cfg lowestAddress pc i = some row at lower
    unfold Rv64i.Configured.lower at lower
    split at lower
    · cases lower
    · obtain rfl := Option.some.inj lower
      cases i <;> rfl
  exact Run.Sound.eq_haltInstr_of_variant (same.symm.trans variant)

/-- **An M instruction never lowers to a halt row.** A multiplication, division or remainder
lowers to an `ADVICE` row, or to a `NOOP` row with destination `x0`. Neither is a halt variant.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
theorem rv64im_lower_variant_ne_halt_of_inM {cfg : Configuration} {lowestAddress pc : Word}
    {i : Rv64i.Instr} {row : BytecodeRow} (inM : i.inM = true)
    (lower : rv64im.lower cfg lowestAddress pc i = some row) (panic : Bool) :
    row.variant ≠ some (haltVariant panic) := by
  intro variant
  have halt := rv64im_eq_haltInstr_of_lower lower variant
  subst halt
  cases panic <;> simp [Run.haltInstr, Rv64i.Instr.inM] at inM

/-! ### The extension members -/

/-- **A Zbc instruction never lowers to a halt row.** Its row is an `ADVICE` row, or a `NOOP`
row for destination `x0`. Neither is a halt variant.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
theorem zbcSet_lower_variant_ne_halt {cfg : Configuration} {lowestAddress pc : Word}
    {i : BinaryJoltQed.Full.Zbc.Instr} {row : BytecodeRow}
    (lower : zbcSet.lower cfg lowestAddress pc i = some row) (panic : Bool) :
    row.variant ≠ some (haltVariant panic) := by
  intro variant
  change (if cfg.zbc then some (i.row pc) else none) = some row at lower
  split at lower
  · obtain rfl := Option.some.inj lower
    have source : (i.row pc).variant =
        (Rv64i.sourceRow pc (if i.rd = 0 then 0 else i.op.adviceCode) .ADVICE i.rs1 i.rs2
          i.rd).variant := rfl
    exact advice_ne_haltVariant panic
      (Run.Sound.variant_sourceRow (haltVariant_cases panic) (source.symm.trans variant))
  · cases lower

/-- **An Xgf128 instruction never lowers to a halt row.** Its row is an `ADVICE` row.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
theorem gf128Set_lower_variant_ne_halt {cfg : Configuration} {lowestAddress pc : Word}
    {i : gf128Set.Instr} {row : BytecodeRow}
    (lower : gf128Set.lower cfg lowestAddress pc i = some row) (panic : Bool) :
    row.variant ≠ some (haltVariant panic) := by
  intro variant
  change (if cfg.xgf128 then some (BinaryJoltQed.Full.Gf128Set.row pc i) else none) = some row
    at lower
  split at lower
  · obtain rfl := Option.some.inj lower
    exact advice_ne_haltVariant panic (Option.some.inj variant)
  · cases lower

/-- **An Xkeccak instruction never lowers to a halt row.** Its row is an `ADVICE` row.
`crates/binary-jolt-arith/src/bytecode/ports.rs::MemoryCall::lower_port_call` -/
theorem keccakSet_lower_variant_ne_halt {cfg : Configuration} {lowestAddress pc : Word}
    {i : keccakSet.Instr} {row : BytecodeRow}
    (lower : keccakSet.lower cfg lowestAddress pc i = some row) (panic : Bool) :
    row.variant ≠ some (haltVariant panic) := by
  intro variant
  change (if cfg.xkeccak then some (BinaryJoltQed.Full.Keccak.row pc i) else none) = some row
    at lower
  split at lower
  · obtain rfl := Option.some.inj lower
    exact advice_ne_haltVariant panic (Option.some.inj variant)
  · cases lower

/-- **An Xbigint instruction never lowers to a halt row.** Its row is an `ADVICE` row.
`crates/binary-jolt-arith/src/bytecode/ports.rs::MemoryCall::lower_port_call` -/
theorem bigintSet_lower_variant_ne_halt {cfg : Configuration} {lowestAddress pc : Word}
    {i : bigintSet.Instr} {row : BytecodeRow}
    (lower : bigintSet.lower cfg lowestAddress pc i = some row) (panic : Bool) :
    row.variant ≠ some (haltVariant panic) := by
  intro variant
  change (if cfg.xbigint then some (BinaryJoltQed.Full.Bigint.row pc i) else none) = some row
    at lower
  split at lower
  · obtain rfl := Option.some.inj lower
    exact advice_ne_haltVariant panic (Option.some.inj variant)
  · cases lower

/-! ### The full instruction set -/

/-- **Only the selected halt of the full instruction set lowers to a halt row.** Let an
instruction of `fullSet cfg` lower to a row whose variant is `haltVariant panic`. Then it is the
halt that `fullHaltSelector cfg` selects for `panic`.

Read the instruction as a pair of a present member and an instruction of that member. A base
instruction is the selected halt by `rv64im_eq_haltInstr_of_lower`. An instruction of any other
member has no halt row, by the lemma of that member. The variant alone decides: the immediate
and register facts of `LowersHaltsOnly` are not used.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::variant`,
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::matches_encoded` -/
theorem fullSet_lowersHaltsOnly (cfg : Configuration) :
    LowersHaltsOnly (fullSet cfg) cfg (fullHaltSelector cfg) := by
  rintro lowestAddress pc ⟨⟨m, present⟩, i⟩ row panic lower variant - -
  cases m with
  | base =>
    obtain rfl := rv64im_eq_haltInstr_of_lower (cfg := cfg) (lowestAddress := lowestAddress)
      lower variant
    rfl
  | zbc =>
    exact (zbcSet_lower_variant_ne_halt (lowestAddress := lowestAddress) lower panic variant).elim
  | gf128 =>
    exact (gf128Set_lower_variant_ne_halt (lowestAddress := lowestAddress) lower panic
      variant).elim
  | keccak =>
    exact (keccakSet_lower_variant_ne_halt (lowestAddress := lowestAddress) lower panic
      variant).elim
  | bigint =>
    exact (bigintSet_lower_variant_ne_halt (lowestAddress := lowestAddress) lower panic
      variant).elim

/-- **The halt facts of a committed program of the full instruction set.** Let a committed table
encode a source of `fullSet cfg` under a key. Let `f` be the row of the final PC, and let the
halt term of its column claims be 1. Then the final PC is 4-aligned, and the source lists there
the halt that `fullHaltSelector cfg` selects for the panic bit.

This is `FinalPcHalts` with no premise beyond the encoding. It follows from
`finalPcHalts_of_lowersHaltsOnly` and `fullSet_lowersHaltsOnly`.
`crates/binary-jolt-verifier/src/statement.rs::check_final_pc`,
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::matches_encoded` -/
theorem fullSet_finalPcHalts (cfg : Configuration) :
    FinalPcHalts (fullSet cfg) cfg (fullHaltSelector cfg) :=
  finalPcHalts_of_lowersHaltsOnly (fullSet_lowersHaltsOnly cfg)

end BinaryJoltQed.Piop.Composition.Full.Program
