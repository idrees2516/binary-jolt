import Batteries.Data.BitVec.Lemmas
import BinaryJoltQed.Piop.Memory.Read.Defs.PortTables
import BinaryJoltQed.Piop.Ports.Defs.Memory
import BinaryJoltQed.Spec.Full.Epoch1.Frame

/-!
# The RAM history of a run, read from the memory read batch

The port tables need the RAM word history: the word at each record's `base + lane` before the
record's cycle. Rust commits no RAM history. The memory read batch certifies it instead: its
output language gives the RAM bits before each cycle, port writes included, as `portRamVal`.

This file reads that history as RAM words.

* `frameReadConfig` is the public data of the memory read batch over a full run's frame.
* `historyRam` reads the words of `portRamVal`. Bit `i` of word `k` before cycle `j` is set
  when the value there is one.
* `historyRam_bit` shows that the reading loses nothing when every value is a bit.
  `historyBoolean_of_bits` proves that from the bits of the RAM table and of the port writes.

## Where it is used

The history here takes the port hooks as an argument. `Defs/MemoryPorts.lean` builds the hooks
of a full run (`committedHooks`), and `Defs/PortExit.lean` reads the run's inventory history
through `historyRam`.

## Main definitions

* `frameReadConfig`: the read batch's public data over a frame.
* `IsBit`, `HistoryBoolean`: a field value is a bit, and every history value is.
* `historyWord`, `historyRam`: the history as RAM words.

## Main statements

* `historyRam_bit`: under `HistoryBoolean`, each bit of `historyRam` is the history value.
* `historyBoolean_of_bits`: the history is Boolean when the RAM table and the port writes are.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Memory.Read (ReadConfig PortHooks PortPlan ReadBits portRamVal
  portWrites readFieldTable)
open BinaryJoltQed.Piop.Ports (Ram)
open Spec.Full.Epoch1 (Frame)

/-- **The public data of the memory read batch over a full run's frame.** The trace has `2 ^ logT`
cycles. The frame gives the chunk widths, the protected words and the public RAM columns. The
bytecode rows `rows` and the initial memory `memory` give the program and RAM rows.

Why the premise: `ramBound` is the read batch's own premise that five address coordinates select
a register. The frame's field `bytecodeAgree` gives its public rows the read batch's domains.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` -/
def frameReadConfig (logT : ℕ) (frame : Frame) (rows : Verifier.BytecodeRows)
    (memory : ℕ → BitVec 64) (ramBound : 5 ≤ Protocol.Tables.logKRam frame.widths) :
    ReadConfig where
  logT := logT
  widths := frame.widths
  pub := cast (congrArg (Protocol.Tables.PublicRows _) frame.bytecodeAgree.symm) (frame.pub rows memory)
  protectedWords := frame.protectedWords
  ramBound := ramBound

/-- **A field value is a bit**: it is zero or one. -/
def IsBit (x : F128) : Prop :=
  x = 0 ∨ x = 1

section History

variable (config : ReadConfig) {O : OracleBundle} {plan : PortPlan}
  (hooks : PortHooks config O plan) (bits : ReadBits config) (data : O.Data)

/-- **Every value of the RAM history is a bit.** The read batch's history `portRamVal` is a field
value. This says that at every word, bit and cycle it is zero or one. -/
def HistoryBoolean : Prop :=
  ∀ k bit cycle, IsBit (portRamVal config hooks bits data k bit cycle)

/-- **Word `k` of the RAM history before cycle `cycle`.** Bit `i` is set when the history value
at word `k`, bit `i` and that cycle is one. -/
def historyWord (k : Fin (2 ^ config.logKRam)) (cycle : Fin (2 ^ config.logT)) : BitVec 64 :=
  BitVec.ofFnLE fun i : Fin 64 => decide (portRamVal config hooks bits data k i cycle = 1)

/-- **The RAM history as RAM words**: `historyRam j k` is word `k` before cycle `j`. A word or
cycle outside the read batch's domains reads as zero. -/
def historyRam : ℕ → Ram := fun j k =>
  if hj : j < 2 ^ config.logT then
    if hk : k < 2 ^ config.logKRam then historyWord config hooks bits data ⟨k, hk⟩ ⟨j, hj⟩
    else 0
  else 0

/-- **The history words keep every history value.** When every history value is a bit, bit `i`
of word `k` before cycle `j`, read back as a field value, is the history value there.

Why the premise: `HistoryBoolean` rules out values other than zero and one, which a word cannot
hold. -/
theorem historyRam_bit (boolean : HistoryBoolean config hooks bits data) {j k : ℕ}
    (hj : j < 2 ^ config.logT) (hk : k < 2 ^ config.logKRam) (i : Fin 64) :
    (if (historyRam config hooks bits data j k).getLsbD i.val then (1 : F128) else 0) =
      portRamVal config hooks bits data ⟨k, hk⟩ i ⟨j, hj⟩ := by
  have bit : (historyRam config hooks bits data j k).getLsbD i.val =
      decide (portRamVal config hooks bits data ⟨k, hk⟩ i ⟨j, hj⟩ = 1) := by
    simp only [historyRam, historyWord, hj, hk, dite_true, BitVec.getLsbD_ofFnLE, i.isLt]
  rw [bit]
  rcases boolean ⟨k, hk⟩ i ⟨j, hj⟩ with h | h <;> simp [h]

/-- A sum of two bits is a bit, since one plus one is zero in `F128`. -/
theorem IsBit.add {x y : F128} (hx : IsBit x) (hy : IsBit y) : IsBit (x + y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact .inl (add_zero 0)
  · exact .inr (zero_add 1)
  · exact .inr (add_zero 1)
  · exact .inl (CharTwo.add_self_eq_zero 1)

/-- A product of two bits is a bit. -/
theorem IsBit.mul {x y : F128} (hx : IsBit x) (hy : IsBit y) : IsBit (x * y) := by
  rcases hx with rfl | rfl
  · exact .inl (zero_mul y)
  · simpa using hy

/-- A finite sum of bits is a bit. -/
theorem IsBit.sum {ι : Type*} (s : Finset ι) (f : ι → F128) (h : ∀ i ∈ s, IsBit (f i)) :
    IsBit (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsBit (fun _ _ => IsBit.add) (.inl rfl) h

/-- **The history is Boolean when its parts are.** If every value of the RAM table and of each
port write is a bit, so is every history value.

Why each premise: the history is the RAM table plus the port writes of the earlier cycles. Bits
stay bits under sums and products in `F128`. -/
theorem historyBoolean_of_bits
    (ram : ∀ k bit cycle, IsBit (Protocol.Tables.ramVal config.widths (readFieldTable bits)
      config.pub k bit cycle))
    (writes : ∀ writer k bit cycle, IsBit (hooks.writeTable writer data k bit cycle)) :
    HistoryBoolean config hooks bits data := by
  intro k bit cycle
  refine (ram k bit cycle).add (IsBit.sum _ _ fun earlier _ => IsBit.mul ?_ ?_)
  · split_ifs
    · exact .inr rfl
    · exact .inl rfl
  · exact IsBit.sum _ _ fun writer _ => writes writer k bit earlier

end History

end BinaryJoltQed.Piop.Composition.Full
