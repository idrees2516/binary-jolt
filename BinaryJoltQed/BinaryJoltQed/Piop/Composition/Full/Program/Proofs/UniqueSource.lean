import BinaryJoltQed.InstructionSet.Full.Union
import BinaryJoltQed.Piop.Composition.Full.Interface.HonestRun
import BinaryJoltQed.Piop.Composition.Full.Program.CommittedOracle

/-!
# A committed table encodes at most one program

For a committed key the full relation asks every program that the table encodes to halt, while
the honest input names one encoded program and its halting run. This module proves that the two
agree: a committed table encodes at most one source program (`EncodesSource.eq`).

The table fixes each part of the source.

* The image words. The image face holds every committed word, four per row, and `EncodesSource`
  makes every other word zero.
* The listed PCs. A row is valid exactly when its packed sheet row has a set lane, since a valid
  row sets its variant's selector lane and an invalid row is zero. Rows are at fixed PCs from the
  key's PC base. So the listed PCs are the PCs of the valid rows.
* The instruction at each listed PC. The committed image bytes at the PC decode to it, and a word
  decodes to at most one instruction (`InstructionSet.Lawful.unique`).

Rows alone would not suffice: `FENCE` and `LUI x0, 0` lower to the same row. The bytes decide.

## Main results

* `packedSheet_of_storesRow`: a stored row sets a lane of the packed sheet.
* `EncodesSource.imageWord_eq`: two encoded sources have the same image words.
* `EncodesSource.code_eq`: two encoded sources have the same code.
* `EncodesSource.eq`: a committed table encodes at most one source program.
* `committedOracle_encodes_eq`: the same for the instruction set of a configuration.
* `programRuns_of_honestProgramRun`: the honest run of a program is a run of the relation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet fullSet fullSet_lawful)
open BinaryJoltQed.Protocol.Configured (packedSheet variantAt variantCount variantCount_eq)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata CommittedSource)

variable {a b : ℕ}

/-- **A stored row sets a lane of the packed sheet**: the selector lane of its variant. So a
valid text row is never all zero in the committed bytecode face.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode` -/
theorem packedSheet_of_storesRow {cfg : Configuration} {lowestAddress : BitVec 64}
    {pub : PublicRows a b} {k : Fin (2 ^ b)} {row : Bytecode.BytecodeRow}
    (stores : Constraints.Run.StoresRow cfg pub k row) :
    ∃ y, packedSheet cfg lowestAddress pub k y = true := by
  obtain ⟨q, v, hq, -, hsel⟩ := stores.variant
  have lt : q.val < variantCount cfg := by
    rw [variantCount_eq]
    exact (List.getElem?_eq_some_iff.1 hq).1
  refine ⟨⟨q.val, by omega⟩, ?_⟩
  simp [packedSheet, stores.valid, lt, hsel]

/-- Two public rows with the same packed sheet row: if a row of the first stores a bytecode row,
the same row of the second is valid. -/
theorem valid_of_packedSheet_eq {cfg : Configuration} {lowestAddress : BitVec 64}
    {pub pub' : PublicRows a b} {k : Fin (2 ^ b)} {row : Bytecode.BytecodeRow}
    (stores : Constraints.Run.StoresRow cfg pub k row)
    (same : ∀ y, packedSheet cfg lowestAddress pub k y = packedSheet cfg lowestAddress pub' k y) :
    pub'.valid k = true := by
  obtain ⟨y, hy⟩ := packedSheet_of_storesRow (lowestAddress := lowestAddress) stores
  rw [same] at hy
  cases hv : pub'.valid k
  · simp [packedSheet, hv] at hy
  · rfl

/-- **The packed sheet fixes the listed PCs.** Suppose `code` and `code'` lower to rows with the
same PC base and the same packed sheet. Then every PC that `code` lists, `code'` lists too. -/
theorem LowersTo.isSome_of_packedSheet_eq {I : InstructionSet} {cfg : Configuration}
    {lowestAddress : BitVec 64} {code code' : I.Program} {pub pub' : PublicRows a b}
    (lowers : LowersTo I cfg lowestAddress code pub)
    (lowers' : LowersTo I cfg lowestAddress code' pub') (base : pub.pcBase = pub'.pcBase)
    (same : ∀ k y, packedSheet cfg lowestAddress pub k y = packedSheet cfg lowestAddress pub' k y)
    {pc : BinaryJoltQed.Rv64i.Word} {i : I.Instr} (listed : code pc = some i) :
    (code' pc).isSome := by
  obtain ⟨k, row, rfl, -, stores⟩ := lowers.covers pc i listed
  obtain ⟨j, -, listed', -, -⟩ := lowers'.lists k (valid_of_packedSheet_eq stores (same k))
  have pc_eq : pub'.pc k = pub.pc k := by simp only [PublicRows.pc, base]
  rw [← pc_eq, listed']
  rfl

/-- **The image bytes fix the instruction.** If a word decodes to at most one instruction, an
image holds the code of at most one instruction at each PC. -/
theorem codeAt_unique {I : InstructionSet} (lawful : I.Lawful) {image : BinaryJoltQed.Full.Bytes}
    {pc : BinaryJoltQed.Rv64i.Word} {i j : I.Instr} (first : I.CodeAt image pc i)
    (second : I.CodeAt image pc j) : i = j := by
  obtain ⟨b0, b1, b2, b3, e0, e1, e2, e3, -, d, -⟩ := first
  obtain ⟨c0, c1, c2, c3, f0, f1, f2, f3, -, d', -⟩ := second
  obtain rfl := Option.some.inj (e0.symm.trans f0)
  obtain rfl := Option.some.inj (e1.symm.trans f1)
  obtain rfl := Option.some.inj (e2.symm.trans f2)
  obtain rfl := Option.some.inj (e3.symm.trans f3)
  exact lawful.unique d d'

/-- Word `t < 2^m` of the committed image lies in image row `t / 4`. -/
theorem div_four_lt_imageRows {m t : ℕ} (lt : t < 2 ^ m) :
    t / 4 < 2 ^ (m - BinaryJoltQed.Full.minLogImageWords) := by
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  calc t < 2 ^ m := lt
    _ ≤ 2 ^ (m - 2 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ (m - BinaryJoltQed.Full.minLogImageWords) * 4 := by rw [pow_add]; rfl

variable {I : InstructionSet} {cfg : Configuration} {key : ValidMetadata cfg}
  {table : CommittedTable (StaticShape.ofKey key)} {p q : CommittedSource I}

/-- **The table fixes the image words.** Two sources that the table encodes have the same image
word at every RAM word index: the image face holds the committed words, and both sources are
zero outside them.
`crates/binary-jolt-verifier/src/public/image_init.rs::word_weights` -/
theorem EncodesSource.imageWord_eq (hp : EncodesSource key table p)
    (hq : EncodesSource key table q) : p.imageWord = q.imageWord := by
  funext k
  by_cases out : k < key.imageStart.toNat ∨ key.imageStart.toNat + 2 ^ key.logImageWords ≤ k
  · rw [hp.outside k out, hq.outside k out]
  obtain ⟨t, rfl⟩ : ∃ t, k = key.imageStart.toNat + t := ⟨k - key.imageStart.toNat, by omega⟩
  have row := div_four_lt_imageRows (m := key.logImageWords) (t := t) (by omega)
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have e := (hp.encodes.image ⟨t / 4, row⟩ ⟨64 * (t % 4) + i, by omega⟩).symm.trans
    (hq.encodes.image ⟨t / 4, row⟩ ⟨64 * (t % 4) + i, by omega⟩)
  have word : 4 * (t / 4) + (64 * (t % 4) + i) / 64 = t := by omega
  have bit : (64 * (t % 4) + i) % 64 = i := by omega
  simpa only [word, bit, CommittedProgram.ofSource] using e

/-- **The table fixes the code.** Two sources that the table encodes list the same instruction
at every PC, if a word decodes to at most one instruction. -/
theorem EncodesSource.code_eq (lawful : I.Lawful) (hp : EncodesSource key table p)
    (hq : EncodesSource key table q) : p.code = q.code := by
  have image : committedImage key (CommittedProgram.ofSource key p) =
      committedImage key (CommittedProgram.ofSource key q) := by
    simp only [CommittedProgram.ofSource, hp.imageWord_eq hq]
    rfl
  obtain ⟨pubP, baseP, lowersP, -, sheetP⟩ := hp.encodes.rows
  obtain ⟨pubQ, baseQ, lowersQ, -, sheetQ⟩ := hq.encodes.rows
  change LowersTo I cfg _ p.code pubP at lowersP
  change LowersTo I cfg _ q.code pubQ at lowersQ
  have same : ∀ k y, packedSheet cfg key.lowestAddress.toBitVec pubP k y =
      packedSheet cfg key.lowestAddress.toBitVec pubQ k y := fun k y =>
    (sheetP k y).symm.trans (sheetQ k y)
  have base : pubP.pcBase = pubQ.pcBase := baseP.trans baseQ.symm
  funext pc
  cases hP : p.code pc with
  | none =>
    cases hQ : q.code pc with
    | none => rfl
    | some j =>
      have := lowersQ.isSome_of_packedSheet_eq lowersP base.symm (fun k y => (same k y).symm) hQ
      rw [hP] at this
      exact absurd this (by simp)
  | some i =>
    obtain ⟨j, hQ⟩ := Option.isSome_iff_exists.1
      (lowersP.isSome_of_packedSheet_eq lowersQ base same hP)
    have first := hp.encodes.decodes pc i hP
    rw [image] at first
    rw [hQ, codeAt_unique lawful first (hq.encodes.decodes pc j hQ)]

/-- **A committed table encodes at most one source program**, if a word decodes to at most one
instruction. So the conditional relation for a committed key, which asks every encoded program
to halt, and the honest input, which names one encoded program, are about the same program.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey`,
`crates/binary-jolt-verifier/src/program.rs::describe` -/
theorem EncodesSource.eq (lawful : I.Lawful) (hp : EncodesSource key table p)
    (hq : EncodesSource key table q) : p = q := by
  have code := hp.code_eq lawful hq
  have word := hp.imageWord_eq hq
  cases p
  cases q
  cases code
  cases word
  rfl

/-- **A committed table of the instruction set of a configuration encodes at most one source
program.** The decoder of `fullSet` is unique (`fullSet_lawful`).
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
theorem committedOracle_encodes_eq (setCfg : Configuration)
    {table : (committedOracle (fullSet setCfg)).Table key} {p q : CommittedSource (fullSet setCfg)}
    (hp : (committedOracle (fullSet setCfg)).Encodes key table p)
    (hq : (committedOracle (fullSet setCfg)).Encodes key table q) : p = q :=
  EncodesSource.eq (fullSet_lawful setCfg) hp hq

end BinaryJoltQed.Piop.Composition.Full.Program

namespace BinaryJoltQed.Piop.Composition.Full

open Bytecode
open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Spec.Full.Epoch1

/-- **The honest run of a program is a run of the relation at the committed oracle**, if a word
decodes to at most one instruction. For a public program both are halting runs of the source.
For a committed table the honest run names one encoded program and its halting run, and the
relation asks every encoded program to halt. The table encodes only that one
(`Program.EncodesSource.eq`).
`crates/binary-jolt-verifier/src/program.rs::Program`,
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
theorem programRuns_of_honestProgramRun {I : InstructionSet} (lawful : I.Lawful)
    {typing : RecordTyping I} {halts : BinaryJoltQed.Full.HaltSelector I} {panic : Bool}
    {configuration : Configuration} {t : ℕ}
    {header : BinaryJoltQed.Spec.Epoch1.Header configuration t} {frame : Frame}
    {advice : Option AdviceShape} {bytes : AdviceBytes advice} {n : ℕ} :
    (index : ProgramIndex configuration) →
      (program : ProgramData I (Program.committedOracle I) configuration frame index) →
      HonestProgramRun I (Program.committedOracle I) typing halts panic header frame advice bytes
        n index program →
      ProgramRuns I (Program.committedOracle I) typing halts panic header frame advice bytes n
        index program
  | .publicProgram, _, honest => runsTo_of_honestProgramRun_publicProgram honest
  | .committed _, _, ⟨x⟩ =>
    programRuns_of_committedExecution x fun _ encodes => x.encodes.eq lawful encodes |>.symm

end BinaryJoltQed.Piop.Composition.Full
