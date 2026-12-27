import BinaryJoltQed.Spec.Defs.Instance.Epoch1
import BinaryJoltQed.Spec.Full.Defs.Index

/-!
# The program index of an epoch-1 statement

The verifier knows the program in one of two ways. A public program comes with its decoded rows,
and the verifier evaluates the program table itself. A committed program comes as a key: metadata
words and a commitment to the table, which the verifier only queries.

This module defines the index and the checks that Rust makes on it before it reads a proof. The
metadata checks are those of `ProgramMetadata::validate`. The registration checks the program
mode and the table sizes. The shape checks that the key matches its dimensions and its record
capacities. The checks of a public program read the statement, so the instance states them.

## Main definitions

* `ValidMetadata`, `ProgramIndex`: the full-statement types `Full.ValidMetadata` and
  `Full.ProgramIndex`, reused here.
* `ProgramIndex.Admitted`: an epoch-1 registration accepts the program.
* `codeRamEnd`: the RAM word where the code ends.
* `KeyFits`, `ProgramIndex.Fits`: a committed key matches the shape.

## Main results

* `codeRamEnd_any_iff`: the code check in arithmetic form.
* `ProgramIndex.Admitted.programMode_eq`: an admitted index has the registration's mode.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-! ### Committed key metadata and the program index -/

/-- The metadata of a committed key for configuration `cfg`, with the checks Rust makes on it.
It is the full-statement type `Full.ValidMetadata`, which this module reuses.

A key holds eight metadata words and one record bound per family. Each further field is one
check: the families are the catalogue rows of `cfg`, each family bound is at most `2^32`
records, the first row sits at a multiple of four, the instructions fit the table, the PCs do
not wrap, the static table fits and the image exponent is between 2 and 26.

`crates/binary-jolt-verifier/src/key.rs::ProgramMetadata`,
`crates/binary-jolt-verifier/src/key.rs::ProgramMetadata::validate` -/
abbrev ValidMetadata (cfg : Configuration) : Type := Full.ValidMetadata cfg

/-- How the verifier knows the program: as public rows, or as a committed key. It is the
full-statement type `Full.ProgramIndex`, which this module reuses. `ProgramIndex cfg` is indexed
by the configuration, so a key always matches it. `Full.ProgramIndex.mode` gives its mode.

`crates/binary-jolt-verifier/src/program.rs::Program` -/
abbrev ProgramIndex (cfg : Configuration) : Type := Full.ProgramIndex cfg

/-- The registration `r` accepts the program index.

The WHIR parameter set is supported, and the program mode is the registration's one mode. A
committed key also has its table exponents in the registration's size masks. Read
`p.Admitted r` for an index `p` over the configuration of `r`.

`descriptor/domain.rs::RegistrationDescriptor::validate_metadata_restrictions` -/
def ProgramIndex.Admitted (r : Full.Epoch1.Registration) :
    ProgramIndex r.configuration → Prop
  | .publicProgram =>
    r.supportedSet = true ∧ r.programMode = .publicProgram
  | .committed key =>
    r.supportedSet = true ∧
      r.programMode = .committed ∧
      Full.maskContains r.sizes.bytecodeBits key.logKBytecode = true ∧
      Full.maskContains r.sizes.imageBits key.logImageWords = true ∧
      Full.maskContains r.sizes.staticRowBits key.staticRowBits = true

instance (r : Full.Epoch1.Registration) :
    (p : ProgramIndex r.configuration) → Decidable (p.Admitted r)
  | .publicProgram => inferInstanceAs (Decidable (_ ∧ _))
  | .committed _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The exclusive RAM word index where the code ends, `none` when the code starts below the
lowest RAM address. The code is `4 * extent` bytes from `pcBase`. RAM word `i` holds the bytes
from `lowestAddress + 8 i`, so the end rounds up to a whole word.

Read `codeRamEnd lowest pcBase extent`. Rust subtracts with `checked_sub`, which is the `none`
case here. Every instruction slot has four bytes, the stride `Stride::FULL`.

`crates/binary-jolt-verifier/src/statement/code_end.rs::code_ram_end`,
`crates/binary-jolt-arith/src/bytecode/grid.rs::Grid::code_bytes`,
`crates/binary-jolt-isa/src/grid.rs::Stride::FULL` -/
def codeRamEnd (lowest pcBase extent : ℕ) : Option ℕ :=
  if lowest ≤ pcBase then some ((pcBase - lowest + 4 * extent + 7) / 8) else none

/-- A committed key matches the shape's dimensions and record capacities.

* The key and the shape have the same program-table exponent.
* The image fits in RAM, and the instructions fit the program table.
* The lowest RAM address is word aligned, and RAM ends at or below `2^64`.
* The image words end inside the `2^logKRam` words of RAM.
* The code starts at or above the lowest RAM address and ends inside RAM.
* The key's family bounds admit every declared record capacity, and each family total.

Read `KeyFits key logKRam logKBytecode records`. A public program's layout comes from the
statement, so the instance checks it. Rust also checks that the image starts above the public
I/O region and that the key's lowest address is the memory layout's. The statement fixes both,
so the instance carries them: `Instance.keyAboveIo` and `Instance.keyLowestAddress`.

`descriptor/domain.rs::RegistrationDescriptor::validate_context`,
`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-arith/src/layout.rs::Layout::check_domain`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish`,
`crates/binary-jolt-verifier/src/format.rs::RecordBlock::read`,
`crates/binary-jolt-verifier/src/key.rs::FamilyEntry::admit_records` -/
structure KeyFits {cfg : Configuration} (key : ValidMetadata cfg) (logKRam logKBytecode : ℕ)
    (records : Full.Epoch1.RecordEntries) : Prop where
  /-- The key and the shape have the same program-table exponent. -/
  rows : key.logKBytecode = logKBytecode
  /-- The image exponent is at most the RAM exponent. -/
  image : key.logImageWords ≤ logKRam
  /-- The instructions fit the program table of the shape. -/
  extent : key.extent.toNat ≤ 2 ^ logKBytecode
  /-- The lowest RAM address is a multiple of the 8-byte word. -/
  aligned : key.lowestAddress.toNat % 8 = 0
  /-- The `2^logKRam` words from the lowest address end at or below `2^64`. -/
  aperture : key.lowestAddress.toNat + 8 * 2 ^ logKRam ≤ 2 ^ 64
  /-- The image words end inside RAM: Rust's `ImageOutsideRam` check passes. -/
  imageEnd : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam
  /-- The code starts in RAM and ends inside RAM: Rust's `CodeOutsideRam` check passes. -/
  codeEnd : (codeRamEnd key.lowestAddress.toNat key.pcBase.toNat key.extent.toNat).any
    (· ≤ 2 ^ logKRam) = true
  /-- The key's family bounds admit the shape's record entries. -/
  records : Full.Epoch1.admitRecords key.families records = true

instance {cfg : Configuration} (key : ValidMetadata cfg) (logKRam logKBytecode : ℕ)
    (records : Full.Epoch1.RecordEntries) : Decidable (KeyFits key logKRam logKBytecode records) :=
  decidable_of_iff
    (key.logKBytecode = logKBytecode ∧ key.logImageWords ≤ logKRam ∧
      key.extent.toNat ≤ 2 ^ logKBytecode ∧ key.lowestAddress.toNat % 8 = 0 ∧
      key.lowestAddress.toNat + 8 * 2 ^ logKRam ≤ 2 ^ 64 ∧
      key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam ∧
      (codeRamEnd key.lowestAddress.toNat key.pcBase.toNat key.extent.toNat).any
        (· ≤ 2 ^ logKRam) = true ∧
      Full.Epoch1.admitRecords key.families records = true)
    ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
      fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- The program index matches the shape's dimensions and records. A public program always does
here. A committed key must satisfy `KeyFits`. Read `ProgramIndex.Fits logKRam logKBytecode
records p`. -/
def ProgramIndex.Fits {cfg : Configuration} (logKRam logKBytecode : ℕ)
    (records : Full.Epoch1.RecordEntries) : ProgramIndex cfg → Prop
  | .publicProgram => True
  | .committed key => KeyFits key logKRam logKBytecode records

instance {cfg : Configuration} (logKRam logKBytecode : ℕ) (records : Full.Epoch1.RecordEntries) :
    (p : ProgramIndex cfg) → Decidable (ProgramIndex.Fits logKRam logKBytecode records p)
  | .publicProgram => inferInstanceAs (Decidable True)
  | .committed key => inferInstanceAs (Decidable (KeyFits key logKRam logKBytecode records))

/-- The code check in arithmetic form: the code starts at or above the lowest address, and its
bytes past the lowest address fit the `8 * 2^logKRam` bytes of RAM. -/
theorem codeRamEnd_any_iff (lowest pcBase extent logKRam : ℕ) :
    (codeRamEnd lowest pcBase extent).any (· ≤ 2 ^ logKRam) = true ↔
      lowest ≤ pcBase ∧ pcBase - lowest + 4 * extent ≤ 8 * 2 ^ logKRam := by
  unfold codeRamEnd
  split_ifs with h
  · simp only [Option.any_some, decide_eq_true_eq]
    constructor
    · intro hle; exact ⟨h, by omega⟩
    · rintro ⟨-, hle⟩; omega
  · simp [h]

/-- An admitted index has the program mode of its registration. -/
theorem ProgramIndex.Admitted.programMode_eq {r : Full.Epoch1.Registration}
    {p : ProgramIndex r.configuration} (h : p.Admitted r) : r.programMode = p.mode := by
  cases p with
  | publicProgram => exact h.2
  | committed key => exact h.2.1

end BinaryJoltQed.Spec.Full.Epoch1
