import BinaryJoltQed.Protocol.Constraints.Bitness
import BinaryJoltQed.Protocol.Defs.Bytecode

/-!
# The register reads of a binary product, with register pairs

An Xgf128 instruction names even registers, each the base of a register pair. A pair write
stores the low half of its result in the destination and the high half in its partner. So with
Xgf128 the register state before a cycle counts the high halves of earlier pair writes, and every
register read, ordinary or reflected, reads that state. Rust's register value evaluation adds
this term when the GF family is present.

Rust reads the high words of a pair instruction as `Rs1HiValue`, `Rs2HiValue` and
`RdHiPreValue`. Each is the register state read at the paired register, with the address's low
bit flipped, and gated by the row's pair tag `Tag`. This file defines the state, the three
ordinary reads and the three reflected reads from the tables the trace already has: the register
selectors `Rs1Ra`, `Rs2Ra`, `RdWa`, the register history `RegVal`, a fetch of the program's pair
bit, and the high increment of each cycle.

The protocol catalogue has no table for the reflected words, for `Tag` or for the high increment
(`Protocol/Catalogue/Semantics.lean` maps them to `none`). The tables here are therefore local
to the binary products. The high increment is an input: it is the GF link's table, which the
memory batches also take as a parameter (`Memory.Read.HighIncrements`).

## Main definitions

* `pairedRegister`: the partner of a register, its index with bit zero flipped.
* `pairState`: the register state before each cycle, with the high halves of pair writes.
* `registerSelector`, `registerRead`: the selectors of `Rs1`, `Rs2`, `Rd` and the reads of
  `Rs1Value`, `Rs2Value`, `RdPreValue` over the pair state.
* `pairTag`: the fetched pair bit of the program row at each cycle.
* `reflectedSelector`, `reflectedRead`: the selectors at the paired register and the three
  reflected high words.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Protocol.Tables (PublicRows logKRam logKBytecode)

/-- **The partner of a register**: its index with bit zero flipped. The partner of an even base
register `2t` is `2t + 1`, and the partner of `2t + 1` is `2t`.

How to read it: flipping bit zero adds one to an even index and subtracts one from an odd one.
Rust flips the low coordinate `x` of the register point to `1 + x`, which on a Boolean point is
the same flip.
`crates/binary-jolt-verifier/src/points.rs::reflect_register` -/
def pairedRegister (u : Fin 32) : Fin 32 := if u.val % 2 = 0 then u + 1 else u - 1

section Tables

variable {R : Type*} [CommRing R] {T : ℕ} (cfg : Bytecode.Configuration)
  (widths : Protocol.Layout.ChunkWidths) (bits : Fin T → Fin 256 → R)
  (pub : PublicRows (logKRam widths) (logKBytecode widths)) (high : Fin 64 → Fin T → R)

/-- **The register state before each cycle, with pair writes.** Bit `i` of register `u` before
cycle `j`: the native history `RegVal`, plus the high increments of the earlier pair writes whose
destination is the partner of `u`.

How to read it: `high i l` is bit `i` of the high increment of cycle `l`. It is zero on every
cycle that is not a pair write, and everywhere when no GF family is present. The sum adds it
when `l < j` and `RdWa` selects the partner of `u` at cycle `l`.

Why this form: Rust's register value evaluation has the native terms and, with the GF family,
the reflected term `RdWa(reflected point) * LinkTable`. `Memory.Read.pairRegisterState` is the
same state over the read batch's tables.
`claims/val_evaluation.rs::RegistersValEvaluationSymbolic::output_expression`,
`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::from_points` -/
def pairState (u : Fin 32) (i : Fin 64) (j : Fin T) : R :=
  Protocol.Tables.regVal widths bits pub u i j +
    ∑ l : Fin T, (if l < j then 1 else 0) *
      Protocol.Tables.rdWa widths bits pub (pairedRegister u) l * high i l

/-- **The register selectors** of `Rs1` (`r = 0`), `Rs2` (`r = 1`) and `Rd` (`r = 2`):
`registerSelector r u j` is 1 when the row at cycle `j` names register `u` in that slot. -/
def registerSelector (r : Fin 3) (u : Fin 32) (j : Fin T) : R :=
  ![Protocol.Tables.rs1Ra widths bits pub, Protocol.Tables.rs2Ra widths bits pub,
    Protocol.Tables.rdWa widths bits pub] r u j

/-- **The ordinary register reads over the pair state.** Bit `i` at cycle `j` of `Rs1Value`
(`r = 0`), `Rs2Value` (`r = 1`) or `RdPreValue` (`r = 2`): the sum over registers `u` of the
selector times the pair state.

Why the pair state: Rust's register read checking claims these values against the register
value polynomial, which counts pair writes when the GF family is present. With zero high
increments they are the native tables `Rs1`, `Rs2` and `RdPre` (`registerRead_zero`).
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression` -/
def registerRead (r : Fin 3) (i : Fin 64) (j : Fin T) : R :=
  ∑ u : Fin 32, registerSelector widths bits pub r u j * pairState widths bits pub high u i j

/-- **The pair tag at each cycle**: the pair bit of the program row that the cycle fetches.

How to read it: the row's pair bit is `Configured.rowPair`, which is Rust's `BytecodeRow::pair`
(`Configured.rowPair_iff`). The fetch sums it against the cycle's bytecode address selector.
Rust's bytecode read checks the `Tag` opening against this bit.
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts`,
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::row_value` -/
def pairTag (j : Fin T) : R :=
  Protocol.Tables.fetch widths bits
    (fun k => Protocol.Tables.ofBool (Protocol.Configured.rowPair cfg pub k)) j

/-- **The register selectors at the paired register.** For `r = 0, 1, 2`, the selector of
`Rs1`, `Rs2` or `Rd` read at the partner of register `u`.

How to read it: `reflectedSelector r u j` is 1 when register `u` is the partner of the row's
register at cycle `j`. Rust adds each selector weight at the flipped index, in pairs.
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::with_lift` -/
def reflectedSelector (r : Fin 3) (u : Fin 32) (j : Fin T) : R :=
  registerSelector widths bits pub r (pairedRegister u) j

/-- **The reflected high words.** Bit `i` at cycle `j` of the high word of `Rs1` (`r = 0`),
`Rs2` (`r = 1`) or `RdPre` (`r = 2`): the pair state at the paired register, gated by the pair
tag.

How to read it: the sum over registers `u` of the paired selector, times the pair state at `u`,
times the tag. When cycle `j` fetches a pair row with base register `b`, it is bit `i` of
register `b ^^^ 1` before cycle `j`. When it fetches any other row, it is zero.

Why this form: Rust's register read checking has exactly these factors in its reflected terms,
with the selector opened at the reflected address point and the same register value as the
ordinary reads. `Memory.Read.highReadTable` is the same table over the read batch's tables.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression` -/
def reflectedRead (r : Fin 3) (i : Fin 64) (j : Fin T) : R :=
  ∑ u : Fin 32, reflectedSelector widths bits pub r u j *
    pairState widths bits pub high u i j * pairTag cfg widths bits pub j

end Tables

end BinaryJoltQed.Piop.Binary
