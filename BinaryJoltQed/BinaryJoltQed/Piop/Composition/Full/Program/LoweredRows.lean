import BinaryJoltQed.Piop.Composition.Full.Program.Statements
import BinaryJoltQed.Run.Sail.Offset

/-!
# Two row facts that a public program gets from admission

A public program passes admission. Admission gives today's proofs two facts that a committed
program must get another way.

* The rows satisfy the identities of `Protocol.Configured.RowsEncoded`. Rust's codec checks
  them when it encodes a row. `CommittedRowsEncoded` states that the rows of a committed table
  satisfy them. `fullSet_committedRowsEncoded` (in `Proofs/RowsEncoded.lean`) proves it for
  `fullSet` in every configuration.
* The base program is aligned (`Rv64i.Program.Aligned`): every listed PC is 4-aligned, and
  every branch and `JAL` offset is even. `EncodesSource.baseProgram_aligned` proves this for
  the base part of a committed `fullSet` source.

## Main definitions

* `CommittedRowsEncoded`: some rows that give the reading facts also satisfy `RowsEncoded`.

## Main statements

* `EncodesSource.baseProgram_aligned`: the base part of an encoded `fullSet` source is aligned.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet fullSet baseProgram)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata CommittedSource)

/-- **The rows of a committed table satisfy the codec identities.** Let `table` encode `source`
under `key`. Then some public rows give the reading facts (`ReadsCommittedRows`) and satisfy
`Protocol.Configured.RowsEncoded` at the key's lowest address.

`RowsEncoded` is what the epoch-1 proofs ask of public rows (`ValidInstance.encoded`). The
public path gets it from admission. Here it must come from the encoding.

It is stated for any instruction set `I`. `fullSet_committedRowsEncoded` proves it for
`fullSet cfg` in every configuration. That proof shows every lowered row passes Rust's codec
checks. It also chooses the rows zero outside the valid rows.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode`,
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
def CommittedRowsEncoded (I : InstructionSet) (cfg : Configuration) : Prop :=
  ∀ (key : ValidMetadata cfg) (table : CommittedTable (StaticShape.ofKey key))
    (source : CommittedSource I), EncodesSource key table source →
    ∃ pub : PublicRows 0 key.logKBytecode, ReadsCommittedRows key table source.code pub ∧
      Protocol.Configured.RowsEncoded cfg key.lowestAddress.toBitVec pub

/-- **The base part of an encoded `fullSet` source is aligned.** Let `table` encode a source of
`fullSet cfg` under `key`. Then its base part `baseProgram source.code` lists instructions only
at 4-aligned PCs, and each listed branch and `JAL` has an even offset.

This is `ValidInstance.programAligned` of a public program. The PC part comes from the key's
aligned PC base (`ReadsCommittedRows.aligned`). The offset part comes from decoding: the image
bytes at each listed PC decode to the instruction, and Jolt's decoder gives only even offsets
(`Run.evenOffset_of_sourceDecodes`).
`crates/binary-jolt-arith/src/bytecode/table.rs::Bytecode::check_aperture`,
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
theorem EncodesSource.baseProgram_aligned {cfg : Configuration} {key : ValidMetadata cfg}
    {table : CommittedTable (StaticShape.ofKey key)} {source : CommittedSource (fullSet cfg)}
    (enc : EncodesSource key table source) : Rv64i.Program.Aligned (baseProgram source.code) := by
  obtain ⟨pub, reads⟩ := enc.readsRows
  intro pc i listed
  unfold baseProgram at listed
  cases listedFull : source.code pc with
  | none => rw [listedFull] at listed; cases listed
  | some j =>
    rw [listedFull] at listed
    obtain ⟨⟨m, present⟩, j⟩ := j
    cases m <;> simp only [Option.bind_some, BinaryJoltQed.Full.baseInstr?,
      reduceCtorEq] at listed
    obtain rfl := Option.some.inj listed
    refine ⟨reads.aligned pc _ listedFull, ?_⟩
    obtain ⟨_, _, _, _, -, -, -, -, -, decodes, -, -⟩ := enc.encodes.decodes pc _ listedFull
    have even := Run.evenOffset_of_sourceDecodes decodes
    revert even
    cases j <;> simp [Run.evenOffset]

end BinaryJoltQed.Piop.Composition.Full.Program
