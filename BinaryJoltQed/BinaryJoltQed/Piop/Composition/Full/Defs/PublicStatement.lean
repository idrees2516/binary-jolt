import BinaryJoltQed.Piop.Composition.Full.Program.Oracle
import BinaryJoltQed.Piop.Composition.Full.Program.Relation

/-!
# The statement of the full verifier and its committed table

A committed program's static table is not part of the witness message. Key generation committed
it, and the key is part of the public statement. So the table enters the verifier as an input
oracle, beside the statement. The verifier can query it but never checks how it was made.

The table lives only in the input oracle. The statement holds every other public field: the
frame, the admission facts, and a public program when there is one. The relation reads the
instance that the two make together, `semanticInstance`. So there is one copy of the table, and
no statement can pair one table with an oracle that holds another.

## Main definitions

* `programBundleOf`, `programBundle`: the committed static table as an input oracle.
* `BitTableInstance`: the full instance at the committed bit tables, which the relation reads.
* `tableFreeOracle`, `PublicStatement`: the statement, with no committed table.
* `semanticInstance`: the instance of a statement and the input oracle's data.
* `publicStatementOf`, `programDataOf`: the statement and the input oracle's data of an instance.

## Main results

* `semanticInstance_publicStatementOf`: an instance is the semantic instance of its statement
  and its input oracle's data.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet fullSet)
open Spec.Full.Epoch1 (Shape Frame ProgramData ProgramIndex CommittedOracle)

/-! ### The committed static table -/

/-- The input oracle of a program index. A public program has none. A committed key gives oracle
access to its static table, with the column queries of `Program.programSlot`. -/
@[reducible]
def programBundleOf {configuration : Configuration} : ProgramIndex configuration → OracleBundle
  | .publicProgram => .empty
  | .committed key => (Program.programSlot (Program.StaticShape.ofKey key)).bundle

/-- **The input oracle of a shape.** With a committed program the verifier reads the static table
through this oracle. The key, which is public, fixes the table.
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` (static state) -/
@[reducible]
def programBundle (s : Shape) : OracleBundle :=
  programBundleOf s.index

/-- **The full instance that the relation reads at shape `s`.** Its committed tables are the
committed bit tables. For every record typing `typing` it is the host's instance type
`FullInstance (Program.committedSupplement typing) s`. -/
abbrev BitTableInstance (s : Shape) : Type :=
  Spec.Full.Epoch1.Instance (fullSet s.configuration)
    (Program.committedOracle (fullSet s.configuration)) s

/-! ### The statement without the table -/

/-- **The committed tables of a statement that holds none.** A committed key's table is `Unit`,
and no program counts as encoded.

Only the verifier's statement uses this oracle. No relation is ever read at it: the relation
reads `semanticInstance`, which takes the table from the input oracle. -/
def tableFreeOracle (I : InstructionSet) : CommittedOracle I where
  Table _ := Unit
  Encodes _ _ _ := False

/-- **The public statement of the full verifier at shape `s`.** It is a full instance with every
public field: the frame, the admission facts and a public program. It holds no committed table.
The verifier reads a committed key's table only through the input oracle `programBundle s`.
`crates/binary-jolt-verifier/src/statement.rs::Statement` -/
abbrev PublicStatement (s : Shape) : Type :=
  Spec.Full.Epoch1.Instance (fullSet s.configuration) (tableFreeOracle (fullSet s.configuration)) s

/-- The program of the semantic instance. A public program comes from the statement. A committed
key's table comes from the input oracle's data. -/
def programOfData {I : InstructionSet} {configuration : Configuration} {frame : Frame} :
    (index : ProgramIndex configuration) →
      ProgramData I (tableFreeOracle I) configuration frame index →
      (programBundleOf index).Data → ProgramData I (Program.committedOracle I) configuration
        frame index
  | .publicProgram, program, _ => program
  | .committed _, _, table => table

/-- The program part of an instance with its committed table dropped. -/
def dropTable {I : InstructionSet} {configuration : Configuration} {frame : Frame} :
    (index : ProgramIndex configuration) →
      ProgramData I (Program.committedOracle I) configuration frame index →
      ProgramData I (tableFreeOracle I) configuration frame index
  | .publicProgram, program => program
  | .committed _, _ => ()

/-- **The input oracle data of an instance.** A public program has none. A committed key gives
the instance's committed table. The honest prover's committed data starts with it. -/
def programDataOf {I : InstructionSet} {configuration : Configuration} {frame : Frame} :
    (index : ProgramIndex configuration) → ProgramData I (Program.committedOracle I) configuration
      frame index → (programBundleOf index).Data
  | .publicProgram, _ => ()
  | .committed _, table => table

/-- The registration asks nothing of a committed table, so the semantic program is registered
when the statement's program is. -/
theorem registered_programOfData {I : InstructionSet} (r : BinaryJoltQed.Full.Epoch1.Registration)
    {frame : Frame} :
    (index : ProgramIndex r.configuration) →
      (program : ProgramData I (tableFreeOracle I) r.configuration frame index) →
      (data : (programBundleOf index).Data) →
      ProgramData.Registered r index program →
        ProgramData.Registered r index (programOfData index program data)
  | .publicProgram, _, _, h => h
  | .committed _, _, _, _ => trivial

/-- Dropping the committed table keeps the registration of a public program. -/
theorem registered_dropTable {I : InstructionSet} (r : BinaryJoltQed.Full.Epoch1.Registration)
    {frame : Frame} :
    (index : ProgramIndex r.configuration) →
      (program : ProgramData I (Program.committedOracle I) r.configuration frame index) →
      ProgramData.Registered r index program →
        ProgramData.Registered r index (dropTable index program)
  | .publicProgram, _, h => h
  | .committed _, _, _ => trivial

/-- **The instance of a statement and the input oracle's data.** Every field but the program
comes from the statement. A committed key's table is the input oracle's data. This is the one
place where the table enters the relation. -/
def semanticInstance {s : Shape} (x : PublicStatement s) (data : (programBundle s).Data) :
    BitTableInstance s :=
  { x with
    program := programOfData s.index x.program data
    registered := registered_programOfData s.registration s.index x.program data x.registered }

/-- **The public statement of an instance:** the instance with its committed table dropped. The
honest prover sends this statement and `programDataOf` as the input oracle's data. -/
def publicStatementOf {s : Shape} (i : BitTableInstance s) : PublicStatement s :=
  { i with
    program := dropTable s.index i.program
    registered := registered_dropTable s.registration s.index i.program i.registered }

/-- Putting back the dropped table gives the program back. -/
theorem programOfData_dropTable {I : InstructionSet} {configuration : Configuration}
    {frame : Frame} :
    (index : ProgramIndex configuration) →
      (program : ProgramData I (Program.committedOracle I) configuration frame index) →
      programOfData index (dropTable index program) (programDataOf index program) = program
  | .publicProgram, _ => rfl
  | .committed _, _ => rfl

/-- **An instance is the semantic instance of its statement and its input oracle's data.** So
the honest statement and oracle data make the relation read the honest instance. -/
theorem semanticInstance_publicStatementOf {s : Shape} (i : BitTableInstance s) :
    semanticInstance (publicStatementOf i) (programDataOf s.index i.program) = i := by
  cases i
  simp only [semanticInstance, publicStatementOf]
  congr 1
  exact programOfData_dropTable _ _

end BinaryJoltQed.Piop.Composition.Full
