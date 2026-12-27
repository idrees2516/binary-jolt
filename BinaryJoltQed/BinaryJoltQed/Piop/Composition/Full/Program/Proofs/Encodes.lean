import BinaryJoltQed.Piop.Composition.Full.Program.Encodes
import BinaryJoltQed.Protocol.Tables.Aperture

/-!
# What the encoding of a committed program gives a run

`Program/Encodes.lean` defines `Encodes`, the condition that the committed table encodes a
program. This module proves what a run needs from it. It also shows that `Encodes` rejects two
tables that an earlier, weaker form accepted.

## Main results

* `TextRows.pcAt_eq`: a valid row has the PC that Rust's grid gives it.
* `mem_of_committedImage`: a state whose RAM holds the image holds its bytes in memory.
* `Encodes.represents`: such a state represents the program with its committed image. This is
  the condition on the first state of a run.
* `Encodes.not_zero_image`: no program is encoded with an all-zero image.
* `TextRows.not_of_valid_ge`, `TextRows.not_of_empty`: rows past the extent, or no rows at all,
  are not the text rows of a key.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (StateAgrees)
open BinaryJoltQed.Rv64i (Window State)

variable {I : BinaryJoltQed.Full.InstructionSet} {cfg : Configuration}

/-! ### The extent -/

/-- **A valid text row has Rust's PC.** On the text rows of extent `extent`, the PC column of
`PublicRows` equals the grid PC `Full.pcAt`, which adds one in the odd tail of `ap`. So a
valid row never has the odd PC that Rust gives a row past the extent.
`crates/binary-jolt-arith/src/bytecode/grid.rs::Grid::pc_at` -/
theorem TextRows.pcAt_eq {a b extent : ℕ} {pub : PublicRows a b} (text : TextRows extent pub)
    (cfg : Configuration) {k : Fin (2 ^ b)} (valid : pub.valid k = true) :
    BinaryJoltQed.Full.pcAt cfg extent pub k = pub.pc k :=
  BinaryJoltQed.Full.pcAt_of_lt_extent cfg pub (text.below k valid)

/-- **A valid row at or past the extent is no text row.** This rejects a table whose valid row
sits in the odd tail, where Rust's PC and Lean's PC differ. -/
theorem TextRows.not_of_valid_ge {a b extent : ℕ} {pub : PublicRows a b} {k : Fin (2 ^ b)}
    (valid : pub.valid k = true) (past : extent ≤ k.val) : ¬ TextRows extent pub :=
  fun text => absurd (text.below k valid) (by omega)

/-- **Rows without an instruction are no text rows.** This rejects the empty program, which
Rust's lowering refuses. `crates/binary-jolt-arith/src/bytecode/lower.rs:391` -/
theorem TextRows.not_of_empty {a b extent : ℕ} {pub : PublicRows a b}
    (empty : ∀ k, pub.valid k = false) : ¬ TextRows extent pub :=
  fun text => by simpa [empty] using text.first

/-! ### The image in memory -/

/-- **A state that holds the image holds its bytes.** Let the RAM of `σ` hold the committed
image (`ImageInRam`), and let the Sail state `s` agree with `σ`. Then every byte of
`committedImage` is in the memory of `s` at the same address.

Why the premises are there: `base` puts the run's RAM at the key's lowest address. `fits` is
the shape check on the key. Its image-end field keeps the image inside the `2^a` RAM words, as
Rust's `ImageOutsideRam` check does.
`crates/binary-jolt-verifier/src/statement.rs:114-116` -/
theorem mem_of_committedImage {key : Spec.Full.Epoch1.ValidMetadata cfg}
    {program : CommittedProgram I} {logKRam logKBytecode : ℕ}
    {records : BinaryJoltQed.Full.Epoch1.RecordEntries} {w : Window (2 ^ logKRam)}
    {σ : State (2 ^ logKRam)} {s : SailState}
    (agrees : StateAgrees w σ s) (base : w.lowestAddress = key.lowestAddress.toBitVec)
    (fits : Spec.Full.Epoch1.KeyFits key logKRam logKBytecode records)
    (ram : ImageInRam key program σ.ram) {address : ℕ} {v : BitVec 8}
    (hv : committedImage key program address = some v) : s.mem.get? address = some v := by
  unfold committedImage at hv
  split_ifs at hv with inside
  obtain ⟨above, within⟩ := inside
  have lowest : w.lowestAddress.toNat = key.lowestAddress.toNat := by rw [base]; rfl
  have hend := fits.imageEnd
  have hk : key.imageStart.toNat + (address - imageBase key) / 8 < 2 ^ logKRam := by omega
  have word := ram _ within ⟨_, hk⟩ rfl
  have byte := agrees.ram ⟨_, hk⟩ ((address - imageBase key) % 8) (Nat.mod_lt _ (by decide))
  have addr : w.lowestAddress.toNat + 8 * (⟨_, hk⟩ : Fin (2 ^ logKRam)).val +
      (address - imageBase key) % 8 = address := by
    rw [Fin.val_mk]
    simp only [imageBase] at above ⊢
    omega
  rw [addr, word] at byte
  rw [byte, ← hv]

/-- **The first state of a run represents the program.** Let `s` agree with `σ`, whose RAM holds
the committed image. Then `s` represents the program with the image `committedImage`. Its bytes
are in memory, and they decode to each listed instruction. This is the `initial` condition of
`Full.AdmissibleRun` for the image `committedImage key program`.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
theorem Encodes.represents {key : Spec.Full.Epoch1.ValidMetadata cfg}
    {table : CommittedTable (StaticShape.ofKey key)} {program : CommittedProgram I}
    (enc : Encodes key table program) {logKRam logKBytecode : ℕ}
    {records : BinaryJoltQed.Full.Epoch1.RecordEntries} {w : Window (2 ^ logKRam)}
    {σ : State (2 ^ logKRam)} {s : SailState}
    (agrees : StateAgrees w σ s) (base : w.lowestAddress = key.lowestAddress.toBitVec)
    (fits : Spec.Full.Epoch1.KeyFits key logKRam logKBytecode records)
    (ram : ImageInRam key program σ.ram) :
    BinaryJoltQed.Full.InstructionSet.Represents program.code (committedImage key program) w σ s
    where
  state := agrees
  code := enc.decodes
  intact _ _ _ _ _ _ hv := mem_of_committedImage agrees base fits ram hv

/-! ### Rejected tables -/

/-- Every byte of an all-zero image is zero. -/
private theorem committedImage_of_zero {key : Spec.Full.Epoch1.ValidMetadata cfg}
    {program : CommittedProgram I} (zero : ∀ t, program.imageWord t = 0) {address : ℕ}
    {v : BitVec 8} (h : committedImage key program address = some v) : v = 0 := by
  unfold committedImage at h
  split_ifs at h
  simp [zero] at h
  exact h.symm

/-- **No program is encoded with an all-zero image.** Row 0 holds an instruction, and its first
byte must end in the bits `11` of an uncompressed word. A zero byte does not. -/
theorem Encodes.not_zero_image {key : Spec.Full.Epoch1.ValidMetadata cfg}
    {table : CommittedTable (StaticShape.ofKey key)} {program : CommittedProgram I}
    (enc : Encodes key table program) : ¬ ∀ t, program.imageWord t = 0 := by
  intro zero
  obtain ⟨pub, -, lowers, text, -⟩ := enc.rows
  obtain ⟨i, -, listed, -⟩ := lowers.lists _ text.first
  obtain ⟨b0, b1, -, -, h0, h1, -, -, low, -⟩ := enc.decodes _ i listed
  rw [committedImage_of_zero zero h0, committedImage_of_zero zero h1] at low
  exact absurd low (by decide)

-- keep: (e) A table with a SUCCESS row and an all-zero image encodes no program.
example {key : Spec.Full.Epoch1.ValidMetadata cfg} {table : CommittedTable (StaticShape.ofKey key)}
    {program : CommittedProgram I} (zero : ∀ t, program.imageWord t = 0) :
    ¬ Encodes key table program :=
  fun enc => enc.not_zero_image zero

-- keep: (e) With extent 1, a valid row at index 1 is rejected, so no row has Rust's odd PC.
example {a b : ℕ} (pub : PublicRows a (b + 1))
    (valid : pub.valid ⟨1, Nat.one_lt_two_pow (Nat.succ_ne_zero b)⟩ = true) :
    ¬ TextRows 1 pub :=
  TextRows.not_of_valid_ge valid le_rfl

end BinaryJoltQed.Piop.Composition.Full.Program
