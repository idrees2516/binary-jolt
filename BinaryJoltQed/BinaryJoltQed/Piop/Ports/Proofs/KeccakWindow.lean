import BinaryJoltQed.Piop.Ports.Proofs.KeccakStep
import BinaryJoltQed.InstructionSet.Sets.Keccak

/-!
# Keccak port records and the Xkeccak machine step

The record relation reads byte-addressed memory by RAM word index (`Ram.ofMem`). The Xkeccak
machine step turns the RAM words of the machine into byte-addressed memory (`Ext.ramView`). Both
use the window condition `Ext.PortsInWindow`. This file proves that a matching record fixes the
RAM after a machine step.

## Main results

* `ofMem_ramView`: reading the machine's memory view by word index gives back the RAM words.
* `KeccakPortRecord.Matches.exec_ram`: a matching record fixes the RAM after a machine step.
-/

namespace BinaryJoltQed.Piop.Ports

open BinaryJoltQed.Ext
open Rv64i (Reg Word Window State)

variable {K : ℕ}

/-- **Reading the machine's memory view by word index gives back the RAM words.** The premise
`k < K` keeps the word inside RAM. Past RAM the view reads zero or wraps. This fact is Lean only. -/
theorem ofMem_ramView (window : Window K) (ram : Fin K → Word) {k : ℕ} (hk : k < K) :
    Ram.ofMem window (ramView window ram) k = ram ⟨k, hk⟩ := by
  have ht := toNat_windowWord window hk
  unfold Ram.ofMem ramView
  split
  · congr 1
    simp only [Fin.mk.injEq]
    omega
  · rename_i hc
    exact absurd ⟨by omega, by omega⟩ hc

/-- **A matching record fixes the RAM after a machine step.** `σ` is the machine state before an
Xkeccak instruction and `σ'` the state after it. The record matches the call on the registers of
`σ` and the memory view of its RAM. Then RAM word `k` of `σ'` is RAM word `k` of `σ`, XOR the
record's addressed increment at `k`.
`claims/val_evaluation.rs::RamValEvaluationSymbolic::with_port_writes` -/
theorem KeccakPortRecord.Matches.exec_ram {window : Window K} {call : Keccak.Call} {cycle : ℕ}
    {σ σ' : State K} {record : KeccakPortRecord}
    (h : record.Matches window call cycle σ.read (ramView window σ.ram))
    (hexec : Full.Keccak.exec window call σ = some σ') (k : Fin K) :
    σ'.ram k = σ.ram k ^^^ (PortRecord.keccak (keccakSponge call) record).writeAt k.val := by
  unfold Full.Keccak.exec at hexec
  split at hexec
  · obtain ⟨mem', hstep, rfl⟩ := Option.map_eq_some_iff.1 hexec
    show mem' (wordAddress window.lowestAddress k.val) = _
    have hram := h.ram_step hstep k.isLt
    simp only [Ram.ofMem] at hram
    rw [hram]
    exact congrArg (· ^^^ _) (ofMem_ramView window σ.ram k.isLt)
  · cases hexec

end BinaryJoltQed.Piop.Ports
