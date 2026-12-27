import BinaryJoltQed.Piop.Composition.Full.Program.Encodes
import BinaryJoltQed.Spec.Full.Epoch1.Instance

/-!
# The committed oracle of the full relation

The full relation `Spec.Full.Epoch1.ProgramRuns` takes the committed tables and their encoding
predicate as a parameter, `Spec.Full.Epoch1.CommittedOracle`. It says that every program the
table encodes has a halting run. This module gives that parameter: the table is `CommittedTable`
and the predicate is `Encodes`.

The relation names a program as a `Spec.Full.Epoch1.CommittedSource`. Its image words are indexed
by RAM word, and the run starts from all of them. `Encodes` reads only the $2^m$ committed words
from the image start. So the predicate here also asks that every other image word is zero.
Otherwise a program could differ from the table outside the committed range and still count as
encoded.

## Main definitions

* `CommittedProgram.ofSource`: the committed image words of a source, from the image start.
* `EncodesSource`: the table encodes a source, and the source has no word outside the range.
* `committedOracle`: the committed oracle of the full relation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata CommittedSource CommittedOracle)

/-- The program of `source` as the key holds it. Word `t` is the source's image word at RAM word
$s + t$, where $s$ is the key's image start. -/
def CommittedProgram.ofSource {I : InstructionSet} {cfg : Configuration}
    (key : ValidMetadata cfg) (source : CommittedSource I) : CommittedProgram I :=
  ⟨source.code, fun t => source.imageWord (key.imageStart.toNat + t)⟩

/-- **The table encodes the source.** Two conditions hold.

* `encodes`: the table encodes the source's code and its committed image words (`Encodes`).
* `outside`: every image word outside the committed range is zero.

Why `outside` is needed: the relation runs the source from all its image words. The table fixes
only the $2^m$ words from the image start. Rust picks the image start at the first nonzero word
and the range to cover the last one. So an honest image has no word outside it.
`crates/binary-jolt-verifier/src/program.rs::describe`,
`crates/binary-jolt-verifier/src/commitment.rs::StaticGeometry::for_image_words` -/
structure EncodesSource {I : InstructionSet} {cfg : Configuration} (key : ValidMetadata cfg)
    (table : CommittedTable (StaticShape.ofKey key)) (source : CommittedSource I) : Prop where
  /-- The table encodes the code and the committed image words. -/
  encodes : Encodes key table (CommittedProgram.ofSource key source)
  /-- No image word lies outside the committed range. -/
  outside : ∀ k, k < key.imageStart.toNat ∨ key.imageStart.toNat + 2 ^ key.logImageWords ≤ k →
    source.imageWord k = 0

/-- **The committed oracle of the full relation.** A key's table is its committed bit table, and
the table encodes a source by `EncodesSource`.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
def committedOracle (I : InstructionSet) : CommittedOracle I where
  Table key := CommittedTable (StaticShape.ofKey key)
  Encodes key table source := EncodesSource key table source

end BinaryJoltQed.Piop.Composition.Full.Program
