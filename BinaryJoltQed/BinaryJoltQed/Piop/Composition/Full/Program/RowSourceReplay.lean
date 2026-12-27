import BinaryJoltQed.Piop.Composition.Full.Program.FamilyReplay
import BinaryJoltQed.Piop.Ports.Proofs.Run.Selected.Replay
import BinaryJoltQed.Run.Bridge.Program

/-!
# The base family's replay from the rows that the bytecode batch reads

The parity theorems hold only on plain shapes, which have a public program. The base family's
replay premise `FamilyReplayedOnAccept` is about a committed key. This module records where the
epoch-1 replay reads the public program, and restates the replay over an abstract source of rows.

## Where the epoch-1 replay reads the program

The replay is `Constraints.Run.Epoch1.replayAtSelected`. `SheetExtraction.replay_of_identities`
wraps it at an epoch-1 instance. It reads the program in three places, and nowhere else.

* The rows `b.pub` of the checked base `b`, reindexed to the selected widths. `EntryPc`,
  `FinalRowHalts`, `OutputsAgree`, `ProtectionHolds`, `LaneRowsHold` and `laneRow` read them.
  They are the rows at the fetched PCs.
* `listed : Spec.SourceProgram cfg b src`. Each listed instruction lowers to the valid row at its
  PC. Each valid row has a listed instruction. The code bytes at each listed PC decode to it.
* The admission facts of the rows: `RowsEncoded` and `PcRangeFits`, used through
  `selectedRowsOfFrame`.

The sheets and the record tables come from the message, not from the program. The checked base
holds a public `ConfiguredProgram`. That is why the epoch-1 instance, and so the parity theorems,
need a public program. The replay itself needs only the three facts above about some rows.

## The route

`ReadRowsLower` names the three facts for rows `pub`, a byte image and a program. A public program
has them from its table. A committed key has them from the encoding:
`EncodesSource.readRowsLower` proves it, with rows that the bytecode batch reads
(`ReadsCommittedRows`).

`Constraints.Run.Epoch1.replayOfRows` is the epoch-1 replay without the checked base. It takes
rows and a window at the selected widths with `ValidInstance`, an initial state that the first row
state represents, and protected words that cover the code. `replayAtSelected` is that theorem at
the base's facts. `ReadRowsLower.validInstance` gives `ValidInstance` from `ReadRowsLower` and the
frame's layout facts, for a base program.

The replay over read rows for a committed key needs three more facts. Each has a lemma now.

* Base rows: `replayOfRows` replays a base program. The base part of a committed source drops its
  extension instructions, so it lists nothing at their PCs. `ReadRowsLower.toBaseProgram`
  (`BaseSource.lean`) covers a source with only base instructions.
* Rows at the selected widths: `frameRows` and `ReadRowsLower.withRamColumns` (`FrameRows.lean`)
  add the frame's RAM columns and PCs. `selectedFrameRows` (`SelectedRows.lean`) moves them to
  the selected widths.
* Start facts: `startAndCodeOfFrame` (`FrameStart.lean`) gives them from a frame, and
  `selectedFrameRows_start` at the selected widths.

`replayOfBaseSource` (`BaseReplay.lean`) joins the three. It replays a base-only committed source
from the sheet identities `CommittedIdentities`.

`familyReplayedOnAccept_of_identities` (`DecodedReplay.lean`) gives the base family's premise for
a committed key. It reads the decoded run, not a free run, and the identities that acceptance
must give (`IdentitiesOnAccept`).

## Main definitions

* `ReadRowsLower`: the rows are the lowered rows of a program whose bytes decode to it.

## Main statements

* `ReadRowsLower.validInstance`: rows that list a base program give the replay's `ValidInstance`.
* `EncodesSource.readRowsLower`: an encoded source gives such rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Full (InstructionSet fullSet)
open BinaryJoltQed.Full.InstructionSet (CodeAt)
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Piop.Memory.Image (ImagePoint)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata CommittedSource Frame AdviceBytes Shape
  memoryOf)

/-! ### Rows that are the lowered rows of a program -/

/-- **The rows are the lowered rows of `code`, and the bytes decode to it.** Three facts, the
ones the epoch-1 replay reads from a public program.

* `program`: each listed instruction lowers to the valid row at its PC, each valid row has a
  listed instruction, and the bytes of `image` at each listed PC decode to the instruction.
* `encoded`: the rows satisfy the codec identities.
* `range`: the rows' PCs do not wrap.

Why the bytes: FENCE and `LUI x0, 0` lower to the same row. Only the bytes tell them apart.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
structure ReadRowsLower (I : InstructionSet) (cfg : Configuration) (lowestAddress : UInt64)
    {a b : ℕ} (pub : PublicRows a b) (image : ℕ → Option (BitVec 8)) (code : I.Program) :
    Prop where
  /-- The rows are the lowered rows of `code`, and the bytes decode to it. -/
  program : Spec.Full.Epoch1.SourceProgram I cfg lowestAddress pub image code
  /-- The rows satisfy the codec identities. -/
  encoded : Protocol.Configured.RowsEncoded cfg lowestAddress.toBitVec pub
  /-- The rows' PCs do not wrap. -/
  range : pub.PcRangeFits

variable {cfg : Configuration}

/-- **Rows that list a base program give the program premises of the replay.** Let `pub` be the
lowered rows of a base program `src`, at the widths `w`. Add the layout facts of the widths and
of the RAM window. Then `ValidInstance` holds, the premise that `Constraints.Run.Epoch1.replayOfRows`
reads.

Why the layout premises: `ValidInstance` also states the admitted exponents and window. They come
from the frame, not from the program.
`crates/binary-jolt-arith/src/layout.rs::Layout::check_domain`,
`crates/binary-jolt-verifier/src/program.rs::PublicProgram::lower` -/
theorem ReadRowsLower.validInstance {lowestAddress : UInt64} {logT : ℕ}
    {w : Protocol.Layout.ChunkWidths}
    {pub : PublicRows (Protocol.Tables.logKRam w) (Protocol.Tables.logKBytecode w)}
    {image : ℕ → Option (BitVec 8)} {src : Rv64i.Program}
    (rows : ReadRowsLower BinaryJoltQed.Full.rv64im cfg lowestAddress pub image src)
    (dims : Protocol.ExponentRange logT w) (checked : Exec.WidthsChecked w)
    (admissible : Protocol.Layout.Admissible w) (aligned : lowestAddress.toNat % 8 = 0)
    (fits : lowestAddress.toNat + 8 * 2 ^ Protocol.Tables.logKRam w ≤ 2 ^ 64) :
    Constraints.Run.ValidInstance cfg logT w pub lowestAddress.toBitVec src := by
  refine ⟨dims, checked, admissible, rows.encoded, rows.range, aligned, fits, ?_, ?_, ?_⟩
  · intro pc i found
    obtain ⟨_, _, index, _⟩ := rows.program.lowers pc i found
    refine ⟨BinaryJoltQed.Run.rowIndex_aligned index, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, decoded, _⟩ := rows.program.decodes pc i found
    have even := BinaryJoltQed.Run.evenOffset_of_sourceDecodes decoded
    cases i <;> first | trivial | exact (Bool.not_eq_true' _).mp even
  · intro k valid
    have index := BinaryJoltQed.Run.rowIndex_pc rows.range k
    obtain ⟨i, found⟩ := Option.isSome_iff_exists.mp (rows.program.listed _ k index valid)
    obtain ⟨j, row, lookup, lower, stored⟩ := rows.program.lowers _ i found
    obtain rfl := Option.some.inj (lookup.symm.trans index)
    exact ⟨i, row, found, lower, stored⟩
  · intro pc i found
    obtain ⟨k, row, index, lower, stored⟩ := rows.program.lowers pc i found
    exact ⟨k, row, BinaryJoltQed.Run.pc_of_rowIndex rows.range index, lower, stored⟩

/-- **An encoded source gives rows that the bytecode batch reads.** Let `table` encode `source`
under `key`. Let the bytes of `image` at each listed PC decode to the source's instruction. Then
some rows are read by the batch (`ReadsCommittedRows`), and they are the lowered rows of the
source. The read facts keep the key's PC base, text extent and grid PCs.

Why `codeBytes` is a premise: the byte image is the frame's initial RAM, which the key alone does
not fix. `EncodesSource.codeAt_ramImage` proves it at the frame's image, under the instance's
layout facts.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
theorem EncodesSource.readRowsLower {key : ValidMetadata cfg}
    {table : CommittedTable (StaticShape.ofKey key)} {source : CommittedSource (fullSet cfg)}
    (enc : EncodesSource key table source) {image : ℕ → Option (BitVec 8)}
    (codeBytes : ∀ pc i, source.code pc = some i → CodeAt image pc i) :
    ∃ pub : PublicRows 0 key.logKBytecode, ReadsCommittedRows key table source.code pub ∧
      ReadRowsLower (fullSet cfg) cfg key.lowestAddress pub image source.code := by
  obtain ⟨pub, reads, encoded⟩ := enc.sourceFacts.rows
  refine ⟨pub, reads, ⟨⟨fun pc i listed => ?_, fun pc k atPc valid => ?_, codeBytes⟩,
    encoded, reads.range⟩⟩
  · obtain ⟨k, row, hpc, lowered, stored⟩ := reads.lowers.covers pc i listed
    exact ⟨k, row, hpc ▸ BinaryJoltQed.Run.rowIndex_pc reads.range k, lowered, stored⟩
  · obtain ⟨i, -, hcode, -, -⟩ := reads.lowers.lists k valid
    rw [← BinaryJoltQed.Run.pc_of_rowIndex reads.range atPc, hcode]
    rfl

end BinaryJoltQed.Piop.Composition.Full.Program
