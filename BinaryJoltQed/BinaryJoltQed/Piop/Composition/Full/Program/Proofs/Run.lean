import BinaryJoltQed.Piop.Composition.Full.Program.CommittedOracle
import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.ImageAboveIo
import BinaryJoltQed.Spec.Full.Epoch1.Relation

/-!
# What the relation's run of a committed program reads

The full relation runs a committed program from the frame's initial memory. That memory is the
program's image words XOR the input words XOR the advice words. `Encodes` reads instructions from
the image words alone. This module proves that the two agree on the code bytes, and that the run
starts at the key's entry PC and ends at the statement's final PC.

The agreement needs the key's image to start at or above the RAM word of `RAM_START_ADDRESS`.
Rust checks it (`ImageInsideIo`), and the instance carries it as `Instance.keyAboveIo`.

## Main results

* `ramImage_of_committedImage`: where the committed image has a byte, the run's initial
  memory has the same byte.
* `EncodesSource.codeAt_ramImage`, `codeAt_ramImage_of_instance`: each listed instruction is
  encoded in the run's initial memory.
* `sailPc_initial`: the frame's initial state is at the entry PC.
* `committed_run_pcs`: the run of a committed program starts at the key's entry PC and
  ends at the header's final PC.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Verifier (ramStart)
open BinaryJoltQed.Protocol (ProtectedWord)
open BinaryJoltQed.Spec.Full.Epoch1 (Frame AdviceShape AdviceBytes memoryOf ValidMetadata
  CommittedSource CommittedOracle ProgramRuns Instance Shape KeyFits ProgramIndex noRows)

variable {I : InstructionSet} {cfg : Configuration}

/-! ### The code bytes -/

/-- The run's initial byte at an address inside the RAM window: byte `b` of the initial word
`w`, where the address is `b` bytes past word `w`. -/
theorem ramImage_eq_some (frame : Frame) (memory : ℕ → BitVec 64) {address : ℕ}
    (inside : frame.ramByteAddress 0 0 ≤ address ∧
      (address - frame.ramByteAddress 0 0) / 8 < 2 ^ frame.logKRam) :
    frame.ramImage memory address = some (Spec.wordByte
      (frame.initialRam memory ⟨_, inside.2⟩) ((address - frame.ramByteAddress 0 0) % 8)) := by
  unfold Spec.Full.Epoch1.Frame.ramImage
  exact dif_pos inside

/-- **The run's initial memory holds the committed image bytes.** Let the run's initial RAM hold
the committed image words (`ImageInRam`). Then every byte of `committedImage` is the run's
initial byte at the same address.

Why the premises are there: `lowest` puts the run's RAM at the key's lowest address, as
`Instance.keyMatches` does. `fits` keeps the image inside RAM, as `KeyFits.imageEnd` does.
`crates/binary-jolt-verifier/src/statement.rs:114-116` (`ImageOutsideRam`) -/
theorem ramImage_of_committedImage {frame : Frame} {key : ValidMetadata cfg}
    {program : CommittedProgram I} {memory : ℕ → BitVec 64}
    (lowest : key.lowestAddress = frame.lowestAddress)
    (fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ frame.logKRam)
    (ram : ImageInRam key program (frame.initialRam memory)) {address : ℕ} {v : BitVec 8}
    (hv : committedImage key program address = some v) :
    frame.ramImage memory address = some v := by
  unfold committedImage at hv
  split_ifs at hv with inside
  obtain ⟨above, within⟩ := inside
  have low : key.lowestAddress.toNat = frame.lowestAddress.toNat := by rw [lowest]
  have hin : frame.ramByteAddress 0 0 ≤ address ∧
      (address - frame.ramByteAddress 0 0) / 8 < 2 ^ frame.logKRam := by
    simp only [Spec.Full.Epoch1.Frame.ramByteAddress, imageBase] at above within ⊢
    omega
  have hw : (address - frame.ramByteAddress 0 0) / 8 =
      key.imageStart.toNat + (address - imageBase key) / 8 := by
    simp only [Spec.Full.Epoch1.Frame.ramByteAddress, imageBase] at above within ⊢
    omega
  have hb : (address - frame.ramByteAddress 0 0) % 8 = (address - imageBase key) % 8 := by
    simp only [Spec.Full.Epoch1.Frame.ramByteAddress, imageBase] at above within ⊢
    omega
  rw [ramImage_eq_some frame memory hin, ram _ within ⟨_, hin.2⟩ hw, hb, ← hv]
  rfl

/-- **Each listed instruction is encoded in the run's initial memory.** Let the table encode the
source. Then the four bytes at each listed PC of the run's initial memory decode to the listed
instruction. That memory is the image words XOR the input words XOR the advice words.

Why the premises are there:
* `lowest`, `fits`: the key's RAM is the frame's, and its image ends inside RAM.
* `hadvice`: the advice region sits where `Instance.adviceMatches` puts it.
* `hfloor`, `aboveIo`: the image starts at or above the RAM start's word `floor`. Below it lie
  the input and advice words. The instance carries this fact as `Instance.keyAboveIo`.
`crates/binary-jolt-verifier/src/statement.rs:111-113` (`ImageInsideIo`),
`common/src/jolt_device.rs::validate_io_segments` -/
theorem EncodesSource.codeAt_ramImage {frame : Frame} {key : ValidMetadata cfg}
    {table : CommittedTable (StaticShape.ofKey key)} {source : CommittedSource I}
    (enc : EncodesSource key table source) {advice : Option AdviceShape}
    (bytes : AdviceBytes advice) (lowest : key.lowestAddress = frame.lowestAddress)
    (fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ frame.logKRam)
    (hadvice : ∀ a, advice = some a →
      frame.memoryLayout.remapped frame.memoryLayout.untrustedAdviceStart.toNat =
        .ok a.startWord.toNat ∧ a.capacityBytes = frame.memoryLayout.maxUntrustedAdviceSize)
    {floor : ℕ} (hfloor : frame.memoryLayout.remapped ramStart = .ok floor)
    (aboveIo : floor ≤ key.imageStart.toNat) {pc} {i} (listed : source.code pc = some i) :
    BinaryJoltQed.Full.InstructionSet.CodeAt
      (frame.ramImage (memoryOf advice source.imageWord bytes)) pc i := by
  have ram : ImageInRam key (CommittedProgram.ofSource key source)
      (frame.initialRam (memoryOf advice source.imageWord bytes)) := by
    intro t _ k hk
    show frame.initialRam (memoryOf advice source.imageWord bytes) k =
      source.imageWord (key.imageStart.toNat + t)
    rw [initialRam_memoryOf frame bytes source.imageWord hfloor hadvice k (by omega), hk]
  have img : ∀ {a : ℕ} {v : BitVec 8},
      committedImage key (CommittedProgram.ofSource key source) a = some v →
      frame.ramImage (memoryOf advice source.imageWord bytes) a = some v :=
    fun h => ramImage_of_committedImage lowest fits ram h
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rest⟩ := enc.encodes.decodes pc i listed
  exact ⟨b0, b1, b2, b3, img h0, img h1, img h2, img h3, rest⟩

/-- **Each listed instruction is encoded in the run's initial memory, for an instance.** This is
`EncodesSource.codeAt_ramImage` with the frame facts that the instance carries. The table can be
any table the source is encoded in.
`crates/binary-jolt-verifier/src/statement.rs:111-113` (`ImageInsideIo`) -/
theorem codeAt_ramImage_of_instance {oracle : CommittedOracle I} {s : Shape}
    (inst : Instance I oracle s) {key : ValidMetadata s.configuration}
    (hidx : s.index = .committed key) {table : CommittedTable (StaticShape.ofKey key)}
    {source : CommittedSource I} (enc : EncodesSource key table source)
    (bytes : AdviceBytes s.adviceRegion) {pc} {i} (listed : source.code pc = some i) :
    BinaryJoltQed.Full.InstructionSet.CodeAt
      (inst.frame.ramImage (memoryOf s.adviceRegion source.imageWord bytes)) pc i := by
  have keyFits : KeyFits key s.logKRam.toNat s.logKBytecode s.records := by
    have h := inst.admitted.fits
    rw [show s.program = .committed key from hidx] at h
    exact h
  obtain ⟨floor, hfloor, aboveIo⟩ := inst.keyAboveIo key hidx
  refine enc.codeAt_ramImage bytes ?_ ?_ inst.adviceMatches hfloor aboveIo listed
  · exact congrArg (·.lowestAddress) (inst.keyMatches key hidx).1
  · rw [inst.ramExponent]
    exact keyFits.imageEnd

/-! ### The entry and final PC -/

/-- **The frame's initial state is at the entry PC.** Its PC register holds the frame's entry
PC. `crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::entry_pc` -/
theorem sailPc_initial (frame : Frame) (memory : ℕ → BitVec 64) :
    Spec.sailPc (frame.initial memory) = some frame.metadata.entryPc.toBitVec := by
  simp only [Spec.sailPc, Spec.Full.Epoch1.Frame.initial, WholeRun.sailRegs,
    Step.setReg_get?_ne _ _ (show Register.htif_tohost_base ≠ Register.PC by decide),
    Step.setReg_get?_ne _ _ (show Register.misa ≠ Register.PC by decide),
    Step.setReg_get?_ne _ _ (show Register.pma_regions ≠ Register.PC by decide),
    Step.setReg_get?_ne _ _ (show Register.minstret_increment ≠ Register.PC by decide),
    Step.setReg_get?_ne _ _ (show Register.minstret ≠ Register.PC by decide)]
  exact Std.ExtDHashMap.get?_insert_self

/-- **The run of a committed program starts at the key's entry PC and ends at the final PC.**
Let the relation hold for a committed key, and let the table encode `source`. Then the source
has an admissible run of `n ≤ 2^t` steps from the frame's initial memory. Its first state is at
the key's entry PC, and its last state is at the header's final PC.

Read the header's final PC as the statement's: `HaltingRun` passes the header
`s.headerAt frame.finalPc`, whose final PC is `frame.finalPc`. The premise `entry` is the entry
part of `Instance.keyMatches`.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::entry_pc`,
`crates/binary-jolt-verifier/src/proof/execution_header.rs::RegisteredHeaderLayout::read` -/
theorem committed_run_pcs {oracle : CommittedOracle I} {typing : Spec.Full.Epoch1.RecordTyping I}
    {halts : BinaryJoltQed.Full.HaltSelector I} {panic : Bool} {t : ℕ}
    {header : Spec.Epoch1.Header cfg t} {frame : Frame} {advice : Option AdviceShape}
    {bytes : AdviceBytes advice} {n : ℕ} {key : ValidMetadata cfg} {table : oracle.Table key}
    (runs : ProgramRuns I oracle typing halts panic header frame advice bytes n (.committed key)
      table)
    (entry : key.entryPc = frame.metadata.entryPc) {source : CommittedSource I}
    (enc : oracle.Encodes key table source) :
    n ≤ 2 ^ t ∧ ∃ st : Fin (n + 1) → SailState,
      Spec.sailPc (st 0) = some key.entryPc.toBitVec ∧
      Spec.sailPc (st (Fin.last n)) = some header.finalPc.toBitVec ∧
      BinaryJoltQed.Full.AdmissibleRun I source.code
        (frame.ramImage (memoryOf advice source.imageWord bytes)) (frame.ramWindow cfg)
        (frame.pub noRows (memoryOf advice source.imageWord bytes)) halts panic
        (ProtectedWord frame.protectedWords) n st := by
  obtain ⟨hn, st, h0, adm, -, hlast⟩ := runs source enc
  refine ⟨hn, st, ?_, hlast, adm⟩
  rw [h0, entry]
  exact sailPc_initial frame _

end BinaryJoltQed.Piop.Composition.Full.Program
