import BinaryJoltQed.Piop.Composition.Full.Program.BaseSource
import BinaryJoltQed.Piop.Composition.Full.Program.FrameStart

/-!
# A committed frame's rows and window at the selected widths

The epoch-1 replay `Constraints.Run.Epoch1.replayOfRows` reads rows and a RAM window indexed by
the selected chunk widths `w`. A frame indexes its rows by its own exponents, and a committed key
indexes its bytecode rows by the key's exponent. The exponents are equal, but not by definition.
This module moves the rows and the window along those equalities, and proves the replay's program
and start premises for them.

The premises come from three earlier facts.

* `frameRows` puts the frame's RAM columns, entry PC and final PC beside the committed rows.
* `ReadRowsLower.toBaseProgram` lists the base part of a source with only base instructions.
* `startAndCodeOfFrame` gives the start state and the code protection from the frame.

The frame names the key: the key's metadata and extent are the frame's. `Instance.keyMatches`
states this for every committed shape.

## Main definitions

* `PublicRows.reindex`, `Rv64i.Window.reindex`: the same rows or window at equal exponents.
* `selectedFrameRows`, `selectedFrameWindow`: the frame's rows and window at the widths `w`.

## Main statements

* `selectedFrameRows_validInstance`: the rows satisfy the replay's `ValidInstance`.
* `selectedFrameRows_start`: the frame's initial state represents the rows' first state, and
  protection covers every code word.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet fullSet baseProgram)
open BinaryJoltQed.Protocol (ProtectedWord)
open BinaryJoltQed.Protocol.Layout (ChunkWidths)
open BinaryJoltQed.Protocol.Tables (PublicRows logKRam logKBytecode)
open BinaryJoltQed.Run (initialState)
open BinaryJoltQed.Rv64i (CodeWord Program Represents Window)
open BinaryJoltQed.Spec.Full.Epoch1 (Frame ValidMetadata noRows)

/-! ### Moving rows and windows along equal exponents -/

section Reindex

variable {a b a' b' : ℕ}

/-- **The same rows at equal exponents.** Read `pub.reindex ha hb` as `pub`, with its RAM and
program-table exponents rewritten along `ha` and `hb`. No column changes. -/
def _root_.BinaryJoltQed.Protocol.Tables.PublicRows.reindex (ha : a = a') (hb : b = b')
    (pub : PublicRows a b) : PublicRows a' b' :=
  ha ▸ hb ▸ pub

/-- **The same window at an equal exponent.** No field changes. -/
def _root_.BinaryJoltQed.Rv64i.Window.reindex (ha : a = a') (W : Window (2 ^ a)) :
    Window (2 ^ a') :=
  ha ▸ W

/-- Reindexing keeps the PC base. -/
@[simp] theorem _root_.BinaryJoltQed.Protocol.Tables.PublicRows.reindex_pcBase (ha : a = a')
    (hb : b = b') (pub : PublicRows a b) : (pub.reindex ha hb).pcBase = pub.pcBase := by
  subst ha hb
  rfl

/-- Reindexing keeps the final PC. -/
@[simp] theorem _root_.BinaryJoltQed.Protocol.Tables.PublicRows.reindex_final (ha : a = a')
    (hb : b = b') (pub : PublicRows a b) : (pub.reindex ha hb).final = pub.final := by
  subst ha hb
  rfl

/-- Reindexing keeps the lowest address. -/
@[simp] theorem _root_.BinaryJoltQed.Rv64i.Window.reindex_lowestAddress (ha : a = a')
    (W : Window (2 ^ a)) : (W.reindex ha).lowestAddress = W.lowestAddress := by
  subst ha
  rfl

/-- Reindexing keeps the Zicclsm bit. -/
@[simp] theorem _root_.BinaryJoltQed.Rv64i.Window.reindex_zicclsm (ha : a = a')
    (W : Window (2 ^ a)) : (W.reindex ha).zicclsm = W.zicclsm := by
  subst ha
  rfl

/-- **The replay's program facts survive reindexing.** No column changes, so each fact is the
same fact. -/
theorem ReadRowsLower.reindex {I : InstructionSet} {cfg : Configuration} {lowestAddress : UInt64}
    {pub : PublicRows a b} {image : ℕ → Option (BitVec 8)} {code : I.Program}
    (rows : ReadRowsLower I cfg lowestAddress pub image code) (ha : a = a') (hb : b = b') :
    ReadRowsLower I cfg lowestAddress (pub.reindex ha hb) image code := by
  subst ha hb
  exact rows

/-- **The text extent survives reindexing.** -/
theorem TextRows.reindex {extent : ℕ} {pub : PublicRows a b} (text : TextRows extent pub)
    (ha : a = a') (hb : b = b') : TextRows extent (pub.reindex ha hb) := by
  subst ha hb
  exact text

/-- **Representation survives reindexing.** If an initial state represents the first state of
`pub` in window `W`, it represents the first state of the reindexed rows in the reindexed
window. -/
theorem represents_reindex {src : Program} {image : ℕ → Option (BitVec 8)} {W : Window (2 ^ a)}
    {pub : PublicRows a b} {init : SailState} (ha : a = a') (hb : b = b')
    (h : Represents src image W (initialState pub) init) :
    Represents src image (W.reindex ha) (initialState (pub.reindex ha hb)) init := by
  subst ha hb
  exact h

/-- **Code protection survives reindexing.** If protection covers every code word of `W`, it
covers every code word of the reindexed window. -/
theorem codeKept_reindex {src : Program} {W : Window (2 ^ a)} {protectedWords : List (ℕ × ℕ)}
    (ha : a = a') (h : ∀ k, CodeWord src W k → ProtectedWord protectedWords k) :
    ∀ k, CodeWord src (W.reindex ha) k → ProtectedWord protectedWords k := by
  subst ha
  exact h

end Reindex

/-! ### The frame's rows and window at the selected widths -/

variable {cfg : Configuration} (frame : Frame) {w : ChunkWidths}

/-- **The committed rows with the frame's RAM columns, at the widths `w`.** Take bytecode rows
`pub` at the key's exponent. Put the frame's RAM columns, entry PC and final PC beside them
(`frameRows`). Then index the result by the sums of `w`.

Why the equalities: the key, the frame and the widths each carry their own exponents. The
verifier admits the statement only when they agree.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points` -/
def selectedFrameRows {key : ValidMetadata cfg} (names : key.toProgramMetadata = frame.metadata)
    (ram : frame.logKRam = logKRam w) (bytecode : frame.logKBytecode = logKBytecode w)
    (pub : PublicRows 0 key.logKBytecode) (memory : ℕ → BitVec 64) :
    PublicRows (logKRam w) (logKBytecode w) :=
  (frameRows frame (pub.reindex rfl (congrArg Spec.ProgramMetadata.logKBytecode names))
    memory).reindex ram bytecode

/-- **The frame's RAM window, at the widths `w`.** The window starts at the frame's lowest
address, and crossing accesses follow the configuration's Zicclsm bit.
`crates/binary-jolt-arith/src/layout.rs::Layout::check_domain` -/
def selectedFrameWindow (cfg : Configuration) (ram : frame.logKRam = logKRam w) :
    Window (2 ^ logKRam w) :=
  (frame.ramWindow cfg).reindex ram

variable {frame}

/-- The selected window starts at the frame's lowest address. -/
@[simp] theorem selectedFrameWindow_lowestAddress (ram : frame.logKRam = logKRam w) :
    (selectedFrameWindow frame cfg ram).lowestAddress = frame.lowestAddress.toBitVec := by
  simp only [selectedFrameWindow, Rv64i.Window.reindex_lowestAddress]
  rfl

/-- The selected window follows the configuration's Zicclsm bit. -/
@[simp] theorem selectedFrameWindow_zicclsm (ram : frame.logKRam = logKRam w) :
    (selectedFrameWindow frame cfg ram).zicclsm = cfg.zicclsm := by
  simp only [selectedFrameWindow, Rv64i.Window.reindex_zicclsm]
  rfl

variable {key : ValidMetadata cfg} {names : key.toProgramMetadata = frame.metadata}
  {ram : frame.logKRam = logKRam w} {bytecode : frame.logKBytecode = logKBytecode w}
  {pub : PublicRows 0 key.logKBytecode} {memory : ℕ → BitVec 64}

/-- The selected rows keep the committed rows' PC base. -/
@[simp] theorem selectedFrameRows_pcBase :
    (selectedFrameRows frame names ram bytecode pub memory).pcBase = pub.pcBase := by
  simp [selectedFrameRows]

/-- The selected rows end at the frame's final PC. -/
@[simp] theorem selectedFrameRows_final :
    (selectedFrameRows frame names ram bytecode pub memory).final = frame.finalPc.toBitVec := by
  simp only [selectedFrameRows, PublicRows.reindex_final]
  rfl

/-- **The selected rows list the base part of a base-only source.** Let `pub` be the lowered
rows of `code` with the bytes `image`, and let every listed instruction be a base instruction.
Then the selected rows are the lowered rows of `baseProgram code`.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
theorem selectedFrameRows_readRowsLower {image : ℕ → Option (BitVec 8)}
    {code : (fullSet cfg).Program}
    (rows : ReadRowsLower (fullSet cfg) cfg key.lowestAddress pub image code)
    (only : BaseInstructionsOnly code) :
    ReadRowsLower Full.rv64im cfg key.lowestAddress
      (selectedFrameRows frame names ram bytecode pub memory) image (baseProgram code) := by
  unfold selectedFrameRows frameRows
  exact (((rows.reindex rfl (congrArg Spec.ProgramMetadata.logKBytecode names)).withRamColumns
    _ _ _ _ _).reindex ram bytecode).toBaseProgram only

/-- **The selected rows satisfy the replay's `ValidInstance`.** Let `pub` be the lowered rows of
a base-only source `code`, and let the frame name the key. Add the admitted exponents and
widths. Then `ValidInstance` holds for the selected rows, the base part of `code` and the
frame's lowest address.

Why each premise is there:
* `rows`, `only`: the rows list the base part of `code` (`selectedFrameRows_readRowsLower`).
* `names`: the frame's lowest address is the key's, and the frame's checks bound the RAM window.
* `dims`, `checked`, `admissible`: `ValidInstance` also states the admitted widths. They come
  from the placement, not from the program.
`crates/binary-jolt-arith/src/layout.rs::Layout::check_domain` -/
theorem selectedFrameRows_validInstance {logT : ℕ} {image : ℕ → Option (BitVec 8)}
    {code : (fullSet cfg).Program}
    (rows : ReadRowsLower (fullSet cfg) cfg key.lowestAddress pub image code)
    (only : BaseInstructionsOnly code) (dims : Protocol.ExponentRange logT w)
    (checked : Exec.WidthsChecked w) (admissible : Protocol.Layout.Admissible w) :
    Constraints.Run.ValidInstance cfg logT w
      (selectedFrameRows frame names ram bytecode pub memory) frame.lowestAddress.toBitVec
      (baseProgram code) := by
  have low : key.lowestAddress = frame.lowestAddress :=
    congrArg Spec.ProgramMetadata.lowestAddress names
  have fits : key.lowestAddress.toNat + 8 * 2 ^ logKRam w ≤ 2 ^ 64 := by
    rw [low, ← ram]
    exact frame.ramFits
  have aligned : key.lowestAddress.toNat % 8 = 0 := by
    rw [low]
    exact frame.ramAligned
  have valid := ReadRowsLower.validInstance
    (selectedFrameRows_readRowsLower (names := names) (ram := ram) (bytecode := bytecode)
      (memory := memory) rows only) dims checked admissible aligned fits
  rwa [low] at valid

/-- **The selected rows give the replay's start and code-protection facts.** Let `pub` be the
committed rows that the bytecode batch reads for a base-only source `code`. Let the rows be the
lowered rows of `code`, with the bytes of the frame's RAM image at `memory`. Let the frame name
the key. Then two facts hold.

* The frame's initial Sail state represents the first state of the selected rows, in the
  selected window.
* Every word of the selected window that holds a code byte is protected.

This is `startAndCodeOfFrame` at the selected widths.

Why each premise is there:
* `names`: the frame's metadata is the key's. The proof reads three of its equalities: the PC
  base, the lowest address and the program-table exponent.
* `extent`: the key's extent is the frame's. The metadata does not carry the extent, so this is
  a separate premise.
* `reads`: the rows start at the key's PC base, and their valid rows lie below the key's extent.
* `rows`, `only`: the rows list the base part of `code`.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem selectedFrameRows_start {code : (fullSet cfg).Program}
    {table : CommittedTable (StaticShape.ofKey key)}
    (extent : key.extent.toNat = frame.extent)
    (reads : ReadsCommittedRows key table code pub)
    (rows : ReadRowsLower (fullSet cfg) cfg key.lowestAddress pub (frame.ramImage memory) code)
    (only : BaseInstructionsOnly code) :
    Represents (baseProgram code) (frame.ramImage memory) (selectedFrameWindow frame cfg ram)
        (initialState (selectedFrameRows frame names ram bytecode pub memory))
        (frame.initial memory) ∧
      ∀ k, CodeWord (baseProgram code) (selectedFrameWindow frame cfg ram) k →
        ProtectedWord frame.protectedWords k := by
  have low : key.lowestAddress = frame.lowestAddress :=
    congrArg Spec.ProgramMetadata.lowestAddress names
  have hb := congrArg Spec.ProgramMetadata.logKBytecode names
  have base : (pub.reindex rfl hb).pcBase = frame.metadata.pcBase.toBitVec := by
    rw [PublicRows.reindex_pcBase, reads.base, ← names]
  have text : TextRows frame.extent (pub.reindex rfl hb) := by
    rw [← extent]
    exact reads.text.reindex rfl hb
  have moved := rows.reindex rfl hb
  rw [low] at moved
  obtain ⟨represented, kept⟩ :=
    startAndCodeOfFrame frame memory (moved.toBaseProgram only) base text
  refine ⟨represents_reindex (pub := frameRows frame (pub.reindex rfl hb) memory) ram bytecode
    represented, codeKept_reindex ram kept⟩

end BinaryJoltQed.Piop.Composition.Full.Program
