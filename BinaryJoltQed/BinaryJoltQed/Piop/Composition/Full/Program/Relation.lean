import BinaryJoltQed.Piop.Composition.Full.Program.CommittedOracle
import BinaryJoltQed.Spec.Full.Epoch1.Relation

/-!
# The halting relation at the committed oracle

`Spec.Full.Epoch1.HaltingRun` takes a `Supplement`: a record typing and committed tables for
each configuration. Any choice type-checks, but some choices empty the relation. An encoding
predicate that never holds makes every committed statement true. A typing that returns `none`
for every step removes every census bound.

This module fixes the committed tables to `committedOracle`. A statement about a committed key
then covers exactly the programs that the key's bit table encodes.

The record typing stays a parameter here. `FullHaltingRun` fixes it to `fullTyping`, which types
every add-on step by its record class. That is the relation for users.

## Main definitions

* `committedSupplement`: the supplement with `committedOracle` and a given typing.
* `CommittedHaltingRun`: the halting relation at that supplement.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (fullSet)
open BinaryJoltQed.Spec.Full.Epoch1 (RecordTyping Supplement Shape Instance Witness HaltingRun)

/-- The supplement whose committed tables are `committedOracle`, with record typing `typing`.

A committed key's table is then its committed bit table. A program counts as encoded exactly
when `EncodesSource` holds.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
def committedSupplement
    (typing : (configuration : Configuration) → RecordTyping (fullSet configuration)) :
    Supplement where
  typing := typing
  oracle configuration := committedOracle (fullSet configuration)

/-- The halting relation of a full shape at the committed oracle.

Read `CommittedHaltingRun typing i w` as `HaltingRun` at `committedSupplement typing`. The
instance `i` is built over the same oracle, so its committed table is a bit table that
`committedOracle` reads. For a committed key, every program that the table encodes must halt.

`FullHaltingRun` fixes `typing` to `fullTyping`. A partial typing weakens the census.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def CommittedHaltingRun
    (typing : (configuration : Configuration) → RecordTyping (fullSet configuration))
    {s : Shape}
    (i : Instance (fullSet s.configuration) (committedOracle (fullSet s.configuration)) s)
    (w : Witness s) : Prop :=
  HaltingRun (committedSupplement typing) i w

end BinaryJoltQed.Piop.Composition.Full.Program
