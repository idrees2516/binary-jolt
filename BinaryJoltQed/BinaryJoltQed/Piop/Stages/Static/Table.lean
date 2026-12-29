import BinaryJoltQed.Piop.Stages.Stage
import BinaryJoltQed.Protocol.Catalogue.Semantics
import BinaryJoltQed.Verifier.Admit

/-!
# The committed static table and the metadata of a committed program

In committed mode the verifier does not hold the program. It holds a program key: the metadata
of the program (`ProgramMetadata`, `crates/binary-jolt-verifier/src/key.rs:193-204`) and a WHIR
commitment to one static table, made offline. The table has 256 Boolean columns and two faces
(`StaticGeometry`, `Face`, `crates/binary-jolt-verifier/src/commitment.rs:47-58`):

* the bytecode face, one packed bytecode row per PC row, `2^b` rows with `b = log K_bytecode`;
* the image face, four 64-bit image words per row from `image_start`, `2^(m-2)` rows with
  `m = log_image_words`; word `w` of a row occupies columns `64 w … 64 w + 63`, bit `i` of the
  word in column `64 w + i`.

The verifier opens a face at a row point of `b` coordinates (bytecode) or `m - 2` coordinates
(image) (`StaticGeometry::embed`, `crates/binary-jolt-verifier/src/commitment.rs:150-186`).

This file defines the data a committed stage script may read (`CommittedMeta`), the table
(`StaticTable`) with the multilinear extension of its columns (`staticFaceColumns`), and the
relation `StaticEncodes` that says a table holds the rows and the image of an admitted program,
as the table of the honest key does. `StaticEncodes` constrains the table contents only, not the
serialized key, its static commitment or its program digest.

## Main definitions

* `StaticFace`, `StaticShape`, `StaticShape.rowBits`: the two faces, the dimensions of the table
  and the number of row coordinates of each face.
* `CommittedMeta`, `Admitted.committedMeta`: the metadata and statement fields of a committed
  program, without its bytecode rows or image words.
* `StaticTable`, `StaticTable.rows`, `staticFaceColumns`: the table, the Boolean rows of a face
  and the multilinear extension of a face's columns at a row point.
* `imageRowWord`: the RAM word `image_start + 4 r + w` stored as word `w` of image row `r`.
* `StaticEncodes`: the table is the table of the honest key: its bytecode face is the packed
  sheet of the admitted rows and its image face holds the admitted image words.

## Main statements

* `imageRowWord_lt`: the words of the image face lie in RAM.
* `committedMeta_rowBits_image`: the image face has `m - 2` row coordinates.

## Implementation notes

A committed verifier script should take `CommittedMeta`, never `Admitted`: `Admitted` holds the
public rows (`Admitted.pub`) and the image (`Admitted.program.image`), which the committed
verifier does not have. Only the claims of a stage and its soundness theorem take `Admitted`,
through `StaticEncodes`. Two scripts that the committed tail shares with the public tail do not
follow this yet: they read four fields of `Admitted.pub` that admission builds from the metadata
and the statement, not from the rows. `memory.read` reads `ioMask` and `valIo`
(`Piop/Stages/Memory/Read.lean:642-643`), and the input claim of `memory.bytecode` reads
`entry` and `final` (`Piop/Stages/Memory/Bytecode.lean:396-397`).

The fields of `CommittedMeta` are those of `ProgramMetadata` that a single-segment RV64I
verifier reads (the PC base, entry PC, lowest address, image start, and the geometry through
`widths` and `logImageWords`), and those of the statement and the header (`log T`, the final PC,
`panic`, the I/O words, the inputs and outputs, the protected RAM words). The profile, the
extent and the family entries of `ProgramMetadata` are left out. On RV64I without continuations the
stage formulas modeled here, which run after admission, read the extent only through the protected
words, which `Admitted` keeps already computed. Rust reads the extent in checks that no stage
script here models, among them the code range of the statement
(`crates/binary-jolt-verifier/src/statement.rs:120-127`, `CodeOutsideRam`),
`Bytecode::check_aperture` in the bytecode read relation
(`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:57-59`) and in the
bytecode geometry (`crates/binary-jolt-verifier/src/public/bytecode.rs:574`), and the extent bound
of registration (`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:203-207`). These
are deterministic admission or geometry checks. `CodeOutsideRam` reads `log_K_ram` from the
execution proof header (`crates/binary-jolt-verifier/src/proof/execution_header.rs:113`,
`crates/binary-jolt-verifier/src/statement.rs:742-743`), but none of them reads a later stage
message or challenge, so leaving them out of the stage scripts does not change the modeled
error. Public admission makes the code range check from the extent of the trusted program
(`Verifier/Admit.lean:712-714`), and `TrustedProgram.ofRows` makes the aperture check when it lowers
the rows (`crates/binary-jolt-arith/src/bytecode/lower.rs:396`). A committed program key makes the
aperture check when it validates its metadata (`crates/binary-jolt-verifier/src/key.rs:247-257`),
and Rust's code range check reads the extent of that metadata. `CommittedMeta` does not carry the
extent, so an admission of a committed program built on it would have to take both checks from the
key. No script reads `outputs` yet: the I/O check of `memory.read` reads the output words through
`Admitted.pub.valIo` (`Piop/Stages/Memory/Read.lean:643`), which admission builds from the
statement's outputs (`Verifier/Admit.lean:494-496`).
-/

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open Tables (ofBool)
open Layout (ChunkWidths)

/-- **A face of the static table**: the bytecode rows or the image words.
`crates/binary-jolt-verifier/src/commitment.rs:54-58` (`Face`) -/
inductive StaticFace
  /-- The packed bytecode rows. -/
  | bytecode
  /-- The image words, four per row. -/
  | image
  deriving DecidableEq

/-- **The dimensions of the static table**: `b = log K_bytecode` and `m = log_image_words`, with
`m ≥ 2` because a row holds four words.
`crates/binary-jolt-verifier/src/commitment.rs:48-51` (`StaticGeometry`) and
`crates/binary-jolt-verifier/src/commitment.rs:92-100` (`check_image_words`) -/
structure StaticShape where
  /-- `b`, the bytecode row exponent. -/
  logKBytecode : ℕ
  /-- `m`, the image word exponent. -/
  logImageWords : ℕ
  /-- `MIN_LOG_IMAGE_WORDS = LOG_ROW_WORDS = 2`. -/
  imageGeTwo : 2 ≤ logImageWords

/-- **The row coordinates of a face**: `b` for the bytecode face, `m - 2` for the image face,
whose rows hold four words. These are the row-point lengths that `StaticGeometry::embed`
checks. `crates/binary-jolt-verifier/src/commitment.rs:154-162` -/
def StaticShape.rowBits (shape : StaticShape) : StaticFace → ℕ
  | .bytecode => shape.logKBytecode
  | .image => shape.logImageWords - 2

/-- **The data a committed stage script reads**: the fields of the program key's metadata that
the modeled stages use, and fields of the statement and the header, with no bytecode rows and no
image words. It leaves out the profile, the extent and the family entries of `ProgramMetadata`
(`crates/binary-jolt-verifier/src/key.rs:193-204`), which the Rust verifier also reads (module
docstring). -/
structure CommittedMeta where
  /-- `log T`, the trace exponent of the header. -/
  logT : ℕ
  /-- The chunk widths; they give `log K_ram` and `b = log K_bytecode`. -/
  widths : ChunkWidths
  /-- `lowest_address`, the lowest RAM byte address. -/
  lowestAddress : UInt64
  /-- `pc_base`, the PC of bytecode row 0. -/
  pcBase : UInt64
  /-- `entry_pc`, the PC of the first cycle. -/
  entryPc : UInt64
  /-- The header's `final_pc`. -/
  finalPc : UInt64
  /-- `image_start`, the RAM word of image row 0, word 0. -/
  imageStart : ℕ
  /-- `m = log_image_words`. -/
  logImageWords : ℕ
  /-- `m ≥ 2` (`StaticGeometry::check_image_words`). -/
  imageGeTwo : 2 ≤ logImageWords
  /-- The image region ends by `2^(log K_ram)` words (`ImageOutsideRam`). -/
  imageInRam : imageStart + 2 ^ logImageWords ≤ 2 ^ Tables.logKRam widths
  /-- The final PC passed `check_final_pc`: it is 4-aligned, at or above `pc_base`, and its row
  lies below `2^b` (`FinalPcChecked`). -/
  finalChecked : FinalPcChecked pcBase (Tables.logKBytecode widths) finalPc
  /-- `device.panic`. -/
  panic : Bool
  /-- The I/O mask and segment word indices. -/
  io : PublicIo
  /-- `device.inputs`. -/
  inputs : ByteArray
  /-- `device.outputs`. -/
  outputs : ByteArray
  /-- The protected RAM word intervals `[s, e)` that `memory.read` weights. -/
  protectedWords : List (ℕ × ℕ)

/-- The dimensions of the static table of a committed program. -/
def CommittedMeta.shape (cm : CommittedMeta) : StaticShape :=
  ⟨Tables.logKBytecode cm.widths, cm.logImageWords, cm.imageGeTwo⟩

/-- `m ≥ 2` for an admitted program: `log_image_words` is at least `MIN_LOG_IMAGE_WORDS`
(`logImageWordsOf`). -/
theorem two_le_logImageWords (p : TrustedProgram) : 2 ≤ p.logImageWords :=
  le_max_right _ _

/-- **The committed metadata of an admitted program**: its fields read from the statement, the
header and the trusted program, leaving out the rows and the image. -/
def _root_.BinaryJoltQed.Verifier.Admitted.committedMeta (adm : Admitted) : CommittedMeta where
  logT := adm.logT
  widths := adm.widths
  lowestAddress := adm.lowestAddress
  pcBase := adm.program.pcBase
  entryPc := adm.program.entryPc
  finalPc := adm.finalPc
  imageStart := adm.program.imageStart
  logImageWords := adm.program.logImageWords
  imageGeTwo := two_le_logImageWords adm.program
  imageInRam := adm.imageInRam
  finalChecked := by rw [adm.bytecode]; exact adm.finalChecked
  panic := adm.statement.panic
  io := adm.io
  inputs := adm.statement.inputs
  outputs := adm.statement.outputs
  protectedWords := adm.protectedWords

/-- The image face of an admitted program's table has `m - 2` row coordinates. -/
theorem committedMeta_rowBits_image (adm : Admitted) :
    adm.committedMeta.shape.rowBits .image = adm.program.logImageWords - 2 :=
  rfl

/-- **The static table**: the Boolean rows of the bytecode face, `2^b` rows, and of the image
face, `2^(m-2)` rows, of 256 columns each. Rust stores both faces in one table of `2^(b_s)` rows,
`b_s = 1 + max(b, m - 2)` (`StaticGeometry::log_rows`,
`crates/binary-jolt-verifier/src/commitment.rs:122-127`), with the face as the highest row bit
(`StaticGeometry::face_offset`,
`crates/binary-jolt-verifier/src/commitment.rs:139-144`) and zero rows past each face; a face
opening fixes the padding coordinates to zero (`embed`, `commitment.rs:181-184`), so it reads
only these rows. -/
structure StaticTable (shape : StaticShape) where
  /-- Row `k` of the bytecode face. -/
  bytecode : Fin (2 ^ shape.logKBytecode) → Fin 256 → Bool
  /-- Row `r` of the image face. -/
  image : Fin (2 ^ (shape.logImageWords - 2)) → Fin 256 → Bool

/-- The rows of a face. -/
def StaticTable.rows {shape : StaticShape} (tbl : StaticTable shape) :
    (face : StaticFace) → Fin (2 ^ shape.rowBits face) → Fin 256 → Bool
  | .bytecode => tbl.bytecode
  | .image => tbl.image

/-- **The columns of a face at a row point** `u`: column `c` is `∑_k eq(u, k) T_face(k, c)`, the
multilinear extension of the face's column `c`. These are the 256 values a stage claims before
the face opening (`FaceClaim::columns`,
`crates/binary-jolt-verifier/src/commitment.rs:335-339`). -/
def staticFaceColumns {shape : StaticShape} (tbl : StaticTable shape) (face : StaticFace)
    (u : Fin (shape.rowBits face) → F128) (c : Fin 256) : F128 :=
  mleAt u fun k => ofBool (tbl.rows face k c)

/-- Word `w` of image row `r` is a RAM word: `image_start + 4 r + w < 2^(log K_ram)`. -/
theorem imageRowWord_lt (adm : Admitted) (r : Fin (2 ^ (adm.program.logImageWords - 2)))
    (w : Fin 4) : adm.program.imageStart + 4 * r.val + w.val < 2 ^ adm.logKRam := by
  have hm : 2 ^ adm.program.logImageWords = 4 * 2 ^ (adm.program.logImageWords - 2) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (two_le_logImageWords adm.program)
    rw [hj, Nat.add_sub_cancel]
    ring
  have : adm.program.imageStart + 2 ^ adm.program.logImageWords ≤ 2 ^ adm.logKRam :=
    adm.imageInRam
  have := r.isLt
  have := w.isLt
  omega

/-- **The RAM word stored as word `w` of image row `r`**: `image_start + 4 r + w`. The key puts
image word `index` at row `(index - image_start) / 4`, word `(index - image_start) % 4`.
`crates/binary-jolt-prover/src/key.rs:475-480` -/
def imageRowWord (adm : Admitted) (r : Fin (2 ^ (adm.program.logImageWords - 2))) (w : Fin 4) :
    Fin (2 ^ adm.logKRam) :=
  ⟨adm.program.imageStart + 4 * r.val + w.val, imageRowWord_lt adm r w⟩

/-- **The table is the table of the honest key of the admitted program.** Row `k` of the bytecode
face is the packed sheet row `k` of the admitted rows, and column `64 w + i` of image row `r` is bit
`i` of the image word at RAM word `image_start + 4 r + w`. Rust packs a row of four words lane by
lane, lane `ℓ` in bit `ℓ % 64` of word `ℓ / 64` (`crates/binary-jolt-arith/src/codec.rs:288`); the
key fills the bytecode face with the encoded rows and the image face with the image words
(`fill_static_rows`, `crates/binary-jolt-prover/src/key.rs:464-484`). The relation holds for every
committed data `d`: the key is fixed before the proof. It speaks of the ideal table that the static
oracle reads, not of the serialized key: it does not fix the key's static commitment, its program
digest or its metadata words, which the key digest binds
(`crates/binary-jolt-verifier/src/key.rs:293-305`, `write_key`). -/
structure StaticEncodes (admitted : Admitted) {O : OracleBundle}
    (staticOf : O.Data → StaticTable admitted.committedMeta.shape) : Prop where
  /-- The bytecode face is the packed sheet of the admitted rows. -/
  bytecode : ∀ d k c, (staticOf d).bytecode k c =
    packedSheet admitted.lowestAddress.toBitVec admitted.pub k c
  /-- The image face holds the admitted image words, bit `i` of word `w` in column `64 w + i`. -/
  image : ∀ d r (w : Fin 4) (i : Fin 64),
    (staticOf d).image r ⟨64 * w.val + i.val, by omega⟩ =
      (admitted.imageRam (imageRowWord admitted r w)).getLsbD i.val

end BinaryJoltQed.Piop.Stages
