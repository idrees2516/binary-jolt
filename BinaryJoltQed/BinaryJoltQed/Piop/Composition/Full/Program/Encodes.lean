import BinaryJoltQed.Constraints.Run.Defs.Rows
import BinaryJoltQed.InstructionSet.Defs
import BinaryJoltQed.Piop.Composition.Full.Program.Oracle
import BinaryJoltQed.Protocol.Catalogue.Semantics

/-!
# When a committed table encodes a program

With a committed program the verifier holds a key and queries a committed table. It never checks
that the table is the encoding of any program. The theorem for committed programs is therefore
conditional: if the table encodes a program, then that program has a halting run. This module
defines the condition, `Encodes`.

A program here is its instructions by PC and its image words. The table encodes it when four
things hold.

* The bytecode face is the packed sheet of the program's lowered rows.
* The valid rows are the text rows that Rust's lowering produces for the key's extent.
* The image face holds the image words.
* The image bytes at each listed PC decode to the listed instruction.

The last condition matters because lowering forgets bytes. `FENCE` and `LUI x0, 0` lower to the
same row, and a run fetches bytes from memory. `Program/Proofs/Encodes.lean` connects the image
bytes to the run's initial memory.

## Main definitions

* `CommittedProgram`: a program as a committed key holds it.
* `LowersTo`: public rows are the lowering of a program.
* `TextRows`: the valid rows are the text rows of an extent.
* `committedImage`: the bytes of the committed image, at absolute addresses.
* `ImageInRam`: a RAM holds the committed image at the key's image start.
* `Encodes`: the committed table encodes the program.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (Bytes)

/-- A program as a committed key holds it: the instructions by PC and the image words. Word `t`
of `imageWord` is the initial word at RAM word index $s + t$. Here $s$ is the key's image start.
Only the first $2^m$ words are committed, for the key's image exponent $m$. The definitions below
read no other word. -/
structure CommittedProgram (I : BinaryJoltQed.Full.InstructionSet) where
  /-- The instruction at each PC that has one. -/
  code : I.Program
  /-- The initial image word at each offset from the image start. -/
  imageWord : ℕ → BitVec 64

/-- The public rows `pub` are the lowering of `code` under `cfg`. Each valid row stores the lowered
row of the instruction at its PC (`lists`). Each instruction has a row at its PC that stores its
lowered row (`covers`). Rows are stored as `Constraints.Run.StoresRow` says. These are
`Constraints.Run.ListsProgram` and `Constraints.Run.ProgramRows` for an instruction set `I`.
Lowering fails on an instruction that `cfg` disables, so then `covers` fails.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::lower` -/
structure LowersTo (I : BinaryJoltQed.Full.InstructionSet) (cfg : Configuration)
    (lowestAddress : BitVec 64) (code : I.Program) {a b : ℕ} (pub : PublicRows a b) : Prop where
  /-- Every valid row stores the lowered row of the instruction at its PC. -/
  lists : ∀ k, pub.valid k = true → ∃ i row, code (pub.pc k) = some i ∧
    I.lower cfg lowestAddress (pub.pc k) i = some row ∧ Constraints.Run.StoresRow cfg pub k row
  /-- Every instruction has a row at its PC that stores its lowered row. -/
  covers : ∀ pc i, code pc = some i → ∃ k row, pub.pc k = pc ∧
    I.lower cfg lowestAddress pc i = some row ∧ Constraints.Run.StoresRow cfg pub k row

/-- **The valid rows are the text rows of extent `extent`.** Rust's lowering puts the first
instruction at row 0, so the table's PC base is its PC. The extent is one past the row of the
last instruction. Rows in between may be empty.

* `first`: row 0 is valid. So the program is not empty.
* `last`: some valid row is the last one below the extent.
* `below`: every valid row lies below the extent.

Why this matters: under `ap`, Rust gives row $k$ at or past the extent the odd PC
$\mathrm{pc}_{\rm base} + 4k + 1$. That PC lies outside the text. `PublicRows.pc` gives every row
$\mathrm{pc}_{\rm base} + 4k$. The two agree on the rows below the extent.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::place_sorted`,
`crates/binary-jolt-arith/src/bytecode/grid.rs::Grid::pc_at` -/
structure TextRows {a b : ℕ} (extent : ℕ) (pub : PublicRows a b) : Prop where
  /-- Row 0 holds an instruction. -/
  first : pub.valid ⟨0, Nat.two_pow_pos b⟩ = true
  /-- The row just below the extent holds an instruction. -/
  last : ∃ k, pub.valid k = true ∧ k.val + 1 = extent
  /-- No row at or past the extent holds an instruction. -/
  below : ∀ k, pub.valid k = true → k.val < extent

/-- The byte address of the first committed image word: the lowest RAM address plus eight bytes
per word below the image start. -/
def imageBase {cfg : Configuration} (key : Spec.Full.Epoch1.ValidMetadata cfg) : ℕ :=
  key.lowestAddress.toNat + 8 * key.imageStart.toNat

/-- **The committed image as bytes.** Let $t < 2^m$ and $j < 8$. Address $\ell + 8(s + t) + j$
holds byte $j$ of image word $t$. Here $\ell$ is the lowest RAM address and $s$ the image start.
Byte 0 holds the eight least significant bits. Every other address holds no byte (`none`). So an
instruction outside the committed image has no bytes and cannot satisfy `InstructionSet.CodeAt`.
`crates/binary-jolt-isa/src/elf.rs::image_words_from_bytes`,
`crates/binary-jolt-verifier/src/program.rs::describe` -/
def committedImage {I : BinaryJoltQed.Full.InstructionSet} {cfg : Configuration}
    (key : Spec.Full.Epoch1.ValidMetadata cfg) (program : CommittedProgram I) : Bytes :=
  fun address =>
    if imageBase key ≤ address ∧ (address - imageBase key) / 8 < 2 ^ key.logImageWords then
      some ((program.imageWord ((address - imageBase key) / 8) >>>
        (8 * ((address - imageBase key) % 8))).setWidth 8)
    else none

/-- **A RAM holds the committed image.** RAM word $s + t$ is image word $t$ for every $t < 2^m$.
Read `ImageInRam key program ram` for the RAM words `ram` of a run's initial state.

Rust's initial RAM is the sum of the input words and the image words. The statement check puts
the image start at or above the word of `RAM_START_ADDRESS` and the image end inside RAM. So the
initial RAM of a run satisfies this when no input word lies in the image range.
`crates/binary-jolt-verifier/src/statement.rs:110-116` (`ImageInsideIo`, `ImageOutsideRam`),
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::from_upstream` -/
def ImageInRam {I : BinaryJoltQed.Full.InstructionSet} {cfg : Configuration}
    (key : Spec.Full.Epoch1.ValidMetadata cfg) (program : CommittedProgram I) {K : ℕ}
    (ram : Fin K → BitVec 64) : Prop :=
  ∀ t < 2 ^ key.logImageWords, ∀ k : Fin K, k.val = key.imageStart.toNat + t →
    ram k = program.imageWord t

/-- **The committed table encodes the program.** This is what honest key generation produces. The
verifier never checks it, and the theorem for committed programs assumes it as a hypothesis.

* `rows`: some public rows with the key's PC base are the lowering of the program's code. Their
  valid rows are the text rows of the key's extent. The bytecode face is their packed sheet
  (`Protocol.Configured.packedSheet`).
* `image`: bit `c` of image row `j` is bit $c \bmod 64$ of image word $4j + \lfloor c/64 \rfloor$.
* `decodes`: the four committed image bytes at each listed PC decode to the listed instruction.

Why each clause is needed:
* `rows` lets a step read its instruction from the row that the trace fetches. The extent clause
  makes the row's PC in Lean the PC that Rust's grid gives it.
* `image` fixes the initial memory that the image face commits to.
* `decodes` ties the bytes in memory to the instructions. Rows alone cannot, since two
  instructions can lower to the same row. Without it, an all-zero image would encode a program.

The rows in `rows` are only a projection on the bytecode table. Their entry PC, final PC and RAM
fields are unused. A run takes its entry PC from the key and its final PC from the statement.
The packed sheet leaves the `Exit` lane clear, which fits a key without continuations.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey`,
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::place_sorted`,
`crates/binary-jolt-arith/src/codec.rs::Codec::encode`,
`crates/binary-jolt-verifier/src/public/image_init.rs::word_weights` -/
structure Encodes {I : BinaryJoltQed.Full.InstructionSet} {cfg : Configuration}
    (key : Spec.Full.Epoch1.ValidMetadata cfg) (table : CommittedTable (StaticShape.ofKey key))
    (program : CommittedProgram I) : Prop where
  /-- The bytecode face is the packed sheet of the program's lowered text rows. -/
  rows : ∃ pub : PublicRows 0 key.logKBytecode, pub.pcBase = key.pcBase.toBitVec ∧
    LowersTo I cfg key.lowestAddress.toBitVec program.code pub ∧
    TextRows key.extent.toNat pub ∧
    ∀ k y, table .bytecode k y =
      Protocol.Configured.packedSheet cfg key.lowestAddress.toBitVec pub k y
  /-- The image face holds the image words, four per row, least significant bit first. -/
  image : ∀ j y, table .image j y =
    (program.imageWord (4 * j.val + y.val / 64)).getLsbD (y.val % 64)
  /-- The image bytes at each listed PC decode to its instruction. -/
  decodes : ∀ pc i, program.code pc = some i →
    BinaryJoltQed.Full.InstructionSet.CodeAt (committedImage key program) pc i

end BinaryJoltQed.Piop.Composition.Full.Program
