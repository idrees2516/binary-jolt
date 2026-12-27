import BinaryJoltQed.Piop.Composition.Full.Program.Relation

/-!
# A committed key with no row

Rust's key check permits a key whose extent is 0: `Bytecode::check_aperture` accepts an empty
extent for metadata validation, and `ProgramMetadata::validate_words` calls it.
`crates/binary-jolt-arith/src/bytecode/table.rs::Bytecode::check_aperture`,
`crates/binary-jolt-verifier/src/key.rs::ProgramMetadata::validate_words`

No program is encoded by such a key's table: an encoded program's rows are the text rows of the
key's extent, and their row 0 is valid and below the extent (`TextRows`). The full relation asks
a halting run only of the programs that the table encodes, so at such a key every witness
satisfies it. Soundness at such a key needs no admitted context, and no `TrustedProgram`, whose
row 0 is valid, describes it.

## Main results

* `not_encodesSource_of_extent_zero`: a table under a key with no row encodes no program.
* `committedHaltingRun_of_extent_zero`: at such a key every witness satisfies the halting
  relation, which is `FullRelation` at the semantic instance.
-/

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet fullSet)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata Shape Instance Witness ProgramData
  CommittedSource ProgramRuns RecordTyping)

variable {I : InstructionSet} {cfg : Configuration} {key : ValidMetadata cfg}

/-- **A table under a key with no row encodes no program.** An encoded program's row 0 is valid
and every valid row lies below the extent (`TextRows`), so the extent is at least 1. Rust's
lowering puts the first instruction at row 0 and sets the extent one past the last.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::place_sorted` -/
theorem not_encodesSource_of_extent_zero (empty : key.extent.toNat = 0)
    (table : CommittedTable (StaticShape.ofKey key)) (source : CommittedSource I) :
    ¬ EncodesSource key table source := by
  rintro ⟨⟨⟨pub, -, -, text, -⟩, -, -⟩, -⟩
  have := text.below _ text.first
  omega

/-- Every committed index with no row satisfies `ProgramRuns`, whatever the run asks. -/
private theorem programRuns_of_extent_zero (empty : key.extent.toNat = 0)
    (typing : RecordTyping I) (halts : BinaryJoltQed.Full.HaltSelector I) (panic : Bool) {t : ℕ}
    (header : Spec.Epoch1.Header cfg t) (frame : Spec.Full.Epoch1.Frame)
    {advice} (bytes : Spec.Full.Epoch1.AdviceBytes advice) (n : ℕ) :
    ∀ (index : Spec.Full.Epoch1.ProgramIndex cfg) (data : ProgramData I (committedOracle I) cfg
      frame index), index = .committed key →
      ProgramRuns I (committedOracle I) typing halts panic header frame advice bytes n index
        data := by
  rintro index data rfl source encodes
  exact absurd encodes (not_encodesSource_of_extent_zero empty data source)

/-- **At a key with no row every witness satisfies the halting relation.** The relation asks a
halting run of each program that the table encodes, and the table encodes none
(`not_encodesSource_of_extent_zero`). `FullRelation typing s x w` is this relation at the
semantic instance of `x`, so it holds too. Rust's statement checks do not reject such a key
without `ap` (`crates/binary-jolt-verifier/src/statement.rs::check_final_pc`); under
`ap` the instance excludes it (`Instance.extent_pos_of_ap`).
`crates/binary-jolt-verifier/src/key.rs::ProgramMetadata::validate_words` -/
theorem committedHaltingRun_of_extent_zero
    (typing : (configuration : Configuration) → RecordTyping (fullSet configuration)) {s : Shape}
    (x : Instance (fullSet s.configuration) (committedOracle (fullSet s.configuration)) s)
    {key : ValidMetadata s.configuration} (index : s.index = .committed key)
    (empty : key.extent.toNat = 0) (w : Witness s) :
    CommittedHaltingRun typing x w :=
  programRuns_of_extent_zero empty _ _ _ _ _ _ _ s.index x.program index

end BinaryJoltQed.Piop.Composition.Full.Program
