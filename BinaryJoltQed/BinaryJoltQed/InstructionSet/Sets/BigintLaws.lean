import BinaryJoltQed.InstructionSet.Sets.Bigint
import BinaryJoltQed.InstructionSet.Laws
import BinaryJoltQed.InstructionSet.Clause
import BinaryJoltQed.Ext.Bigint.Proofs.Step
import BinaryJoltQed.Refinement.Store.Execute
import BinaryJoltQed.Refinement.Simulation
import BinaryJoltQed.Refinement.Fetch
import BinaryJoltQed.Hart.Run

/-!
# The laws of the Xbigint instruction set

`bigintSet_lawful` proves the five laws of `InstructionSet.Lawful` for `bigintSet`.

* A word encodes at most one instruction, since the decoder is a function.
* Lowering accepts exactly the instructions of a configuration with Xbigint, and never sets
  `Exit`.
* Machine step to clause (`Bigint.retires_of_exec`). Let a Sail state agree with the machine
  state. If the machine step `Bigint.exec` succeeds, the hart retires the instruction through the
  clause `Bigint.execute`. The two next states agree.
* Clause to machine step (`Bigint.exec_isSome_of_retires`). This direction has two premises. The
  Sail state agrees with the machine state. Every port lies in the window
  (`Ext.AccessesInWindow`). The clause takes no window, so it cannot check the second premise
  itself. Under both premises, a retirement through the clause means the machine step succeeds.

The result of an instruction is a write of four words to memory. `MULMOD` writes them at the
address in `x12`, and `INVMOD` at the address in `x11`. The clause writes them through Sail's
`write_ram` (`Bigint.storeInteger`).

Two conditions on a port differ. The clause checks only that the port is a run of aligned words
below `2^64` (`Ext.Port.Addressable`). Window containment (`Ext.PortInWindow`) asks more: every
word lies in RAM. Rust's tracer applies the stronger policy and refuses a call outside RAM
(`InstructionTable::check_port`). The set carries window containment as its access condition.

The proof of the first direction follows the base set (`Rv64im.retires_of_exec`). The clause runs
on the state after Sail's prelude, and Sail's finish then copies the next PC into the PC. The
clause reads the window words that the machine reads (`Bigint.execute_eq`). Its writes change
exactly the bytes of the window words that the machine changes (`Bigint.storeInteger`).
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i
open BinaryJoltQed.Ext (Port wordAddress PortInWindow PortsInWindow ramView ramWords portRegisters
  toNat_wordAddress_of_lt toNat_windowWord ramView_of_toNat ramView_windowWord)
open BinaryJoltQed.Ext.Bigint (Call)

noncomputable section

namespace BinaryJoltQed.Full

namespace Bigint

open private Rv64i.read_ram_dword from BinaryJoltQed.Refinement.Load.Execute
open private Rv64i.storeMem_get from BinaryJoltQed.Refinement.Store.Execute
open private Rv64i.read_transfer from BinaryJoltQed.Refinement.Preservation

variable {K : ℕ}

/-- The Sail state after `writeInteger base n`: the four words of `n` stored from `base`
upwards, one byte at a time. -/
def storeInteger (s : SailState) (base : Word) (n : ℕ) : SailState :=
  let v := Ext.Bigint.ofNat n
  let s1 := { s with mem := storeMem s (wordAddress base 0).toNat v[0] 8 }
  let s2 := { s1 with mem := storeMem s1 (wordAddress base 1).toNat v[1] 8 }
  let s3 := { s2 with mem := storeMem s2 (wordAddress base 2).toNat v[2] 8 }
  { s3 with mem := storeMem s3 (wordAddress base 3).toNat v[3] 8 }

/-! ### Addresses -/

/-- A port in the window starts at window word `j`, and its words are window words. -/
private theorem portInWindow_index {w : Window K} {base : Word} {words : ℕ}
    (h : PortInWindow w base words) :
    ∃ j, base.toNat = w.lowestAddress.toNat + 8 * j ∧ j + words ≤ K := by
  obtain ⟨aligned, low, high⟩ := h
  have := w.aligned
  exact ⟨(base.toNat - w.lowestAddress.toNat) / 8, by omega, by omega⟩

/-- The output port lies in the window when every port does. -/
private theorem outputPort_inWindow {w : Window K} {regs : Reg → Word} {c : Call}
    (h : PortsInWindow w regs c.ports) : PortInWindow w (regs c.outputBase) 4 := by
  cases c with
  | mulmod m => exact h ⟨12, 0, 4, .write⟩ (by simp [Ext.Bigint.Call.ports])
  | invmod m => exact h ⟨11, 0, 4, .write⟩ (by simp [Ext.Bigint.Call.ports])

/-! ### Sail's reads and writes -/

/-- Sail reads window word `k` at its address. -/
private theorem readWord_eq {prog : Program} {image : ℕ → Option (BitVec 8)} {w : Window K}
    {σ : State K} {u : SailState} (rep : Rv64i.Represents prog image w σ u) {a : Word}
    {k : Fin K} (h : a.toNat = w.lowestAddress.toNat + 8 * k.val) :
    readWord a u = .ok (σ.ram k) u := by
  have := w.fits
  have fits : a.toNat + 8 ≤ 2 ^ 64 := by omega
  have read := Rv64i.read_ram_dword (s := u) a (σ.ram k) fits
    (fun j hj => by rw [h]; exact rep.ram k j hj)
  simp only [readWord, bind, EStateM.bind, read, pure, EStateM.pure]

/-- Sail reads the integer of a port in the window from the window words. -/
private theorem readInteger_eq {prog : Program} {image : ℕ → Option (BitVec 8)}
    {w : Window K} {σ : State K} {u : SailState} (rep : Rv64i.Represents prog image w σ u)
    {base : Word} (inWindow : PortInWindow w base 4) :
    readInteger base u =
      .ok (Ext.Bigint.toNat (Ext.readWords (ramView w σ.ram) base 4)) u := by
  obtain ⟨j, hbase, hj⟩ := portInWindow_index inWindow
  have word (i : ℕ) (hi : i < 4) :
      readWord (wordAddress base i) u = .ok (ramView w σ.ram (wordAddress base i)) u := by
    have address : (wordAddress base i).toNat =
        w.lowestAddress.toNat + 8 * (⟨j + i, by omega⟩ : Fin K).val := by
      have := w.fits
      rw [toNat_wordAddress_of_lt (by omega)]
      simp only
      omega
    rw [readWord_eq rep address, ramView_of_toNat w σ.ram address]
  simp only [readInteger, bind, EStateM.bind, word 0 (by omega), word 1 (by omega),
    word 2 (by omega), word 3 (by omega), pure, EStateM.pure]
  simp [Ext.Bigint.toNat]

/-- **Sail's physical write of a doubleword is a direct update of Sail memory.** It stores the
eight bytes of `x` from address `a` up into `state.mem`, as `storeMem` does.

The two memory-call clauses write memory in two forms. `Bigint.execute` calls `write_ram`.
`Keccak.sailExecute` updates `state.mem` directly (`Keccak.sailMemoryStep`). This lemma says the
first form is the second. They differ for a reason. The Xkeccak clause first checks that every
port byte is present in Sail memory, as the tracer's `check_port_word` does. That check needs the
byte map itself. The Xbigint clause reads through `read_ram`, so it reuses the load refinement
lemmas. Neither form runs the PMP, PMA or MMIO checks of an ordinary store. -/
theorem write_ram_eq_storeMem (s : SailState) (a : Word) (x : Word) :
    write_ram .Write_plain (.Physaddr a) 8 x default_meta s =
      .ok true { s with mem := storeMem s a.toNat x 8 } := rfl

/-- Sail writes an integer as `storeInteger` describes. -/
private theorem writeInteger_eq (s : SailState) (base : Word) (n : ℕ) :
    writeInteger base n s = .ok () (storeInteger s base n) := by
  simp only [writeInteger, bind, EStateM.bind, write_ram_eq_storeMem, pure, EStateM.pure]
  rfl

/-- The port registers agree with the machine registers on every base register. -/
private theorem portRegisters_eq (σ : State K) (c : Call) :
    ∀ p ∈ c.ports,
      portRegisters (σ.read 10) (σ.read 11) (σ.read 12) p.base = σ.read p.base := by
  cases c <;> simp [Ext.Bigint.Call.ports, portRegisters]

/-- On a Sail state that represents the machine state `σ`, the execute clause computes what the
machine step computes. If every port lies in the window, the clause reads the window words of
`σ`. With a result it writes the result words and retires. Without one it reports an illegal
instruction and changes nothing.
Premise: the ports lie in the window, so every byte the clause reads is a window byte. -/
theorem execute_eq {prog : Program} {image : ℕ → Option (BitVec 8)} {w : Window K}
    {σ : State K} {u : SailState} {c : Call} (rep : Rv64i.Represents prog image w σ u)
    (inWindow : PortsInWindow w σ.read c.ports) :
    execute c u = match c.result σ.read (ramView w σ.ram) with
      | some n => .ok (.Retire_Success ()) (storeInteger u (σ.read c.outputBase) n)
      | none => .ok (.Illegal_Instruction ()) u := by
  have addressable :
      ∀ p ∈ c.ports, p.Addressable (portRegisters (σ.read 10) (σ.read 11) (σ.read 12)) :=
    fun p hp => by
      rw [Port.Addressable, portRegisters_eq σ c p hp]
      exact inWindow.addressable p hp
  have output := portRegisters_eq σ c
  simp only [execute, bind, EStateM.bind, rep.read, eq_true addressable, ↓reduceIte]
  cases c with
  | mulmod m =>
    have x10 : PortInWindow w (σ.read 10) 4 :=
      inWindow ⟨10, 0, 4, .read⟩ (by simp [Ext.Bigint.Call.ports])
    have x11 : PortInWindow w (σ.read 11) 4 :=
      inWindow ⟨11, 0, 4, .read⟩ (by simp [Ext.Bigint.Call.ports])
    have x12 : portRegisters (σ.read 10) (σ.read 11) (σ.read 12) 12 = σ.read 12 :=
      output ⟨12, 0, 4, .write⟩ (by simp [Ext.Bigint.Call.ports])
    simp only [EStateM.bind, readInteger_eq rep x10, readInteger_eq rep x11, pure,
      EStateM.pure, Ext.Bigint.Call.outputBase, x12, writeInteger_eq, Ext.Bigint.Call.result,
      Ext.Bigint.operand]
  | invmod m =>
    have x10 : PortInWindow w (σ.read 10) 4 :=
      inWindow ⟨10, 0, 4, .read⟩ (by simp [Ext.Bigint.Call.ports])
    have x11 : portRegisters (σ.read 10) (σ.read 11) (σ.read 12) 11 = σ.read 11 :=
      output ⟨11, 0, 4, .write⟩ (by simp [Ext.Bigint.Call.ports])
    simp only [EStateM.bind, readInteger_eq rep x10, pure, EStateM.pure,
      Ext.Bigint.Call.outputBase, x11, Ext.Bigint.Call.result,
      Ext.Bigint.operand]
    generalize Ext.Bigint.invmod m.value
      (Ext.Bigint.toNat (Ext.readWords (ramView w σ.ram) (σ.read 10) 4)) = result
    cases result <;> rfl

/-! ### The state after the writes -/

/-- After `storeInteger`, Sail's memory agrees with the machine memory after the result is
written. The run of the result words lies in the window. -/
private theorem represents_storeInteger {w : Window K} {σ : State K} {u : SailState}
    (rep : Rv64i.Represents (fun _ => none) (fun _ => none) w σ u) {base : Word}
    (inWindow : PortInWindow w base 4) (n : ℕ) :
    Rv64i.Represents (fun _ => none) (fun _ => none) w
      { σ with
        ram := ramWords w (Ext.writeWords (ramView w σ.ram) base (Ext.Bigint.ofNat n)) }
      (storeInteger u base n) := by
  have baseAligned := inWindow.1
  obtain ⟨j, hbase, hj⟩ := portInWindow_index inWindow
  have := w.fits
  have := w.aligned
  have written (k : Fin K) (i : ℕ) (hi : i < 4)
      (h : w.lowestAddress.toNat + 8 * k.val = base.toNat + 8 * i) :
      Ext.writeWords (ramView w σ.ram) base (Ext.Bigint.ofNat n)
        (wordAddress w.lowestAddress k.val) = (Ext.Bigint.ofNat n)[i] := by
    have same : wordAddress w.lowestAddress k.val = wordAddress base i := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_windowWord w k.isLt, toNat_wordAddress_of_lt (by omega), h]
    rw [same, Ext.writeWords_wordAddress _ _ _ (by omega) hi]
  have kept (k : Fin K)
      (h : ¬ (base.toNat ≤ w.lowestAddress.toNat + 8 * k.val ∧
        w.lowestAddress.toNat + 8 * k.val < base.toNat + 32)) :
      Ext.writeWords (ramView w σ.ram) base (Ext.Bigint.ofNat n)
        (wordAddress w.lowestAddress k.val) = σ.ram k := by
    rw [Ext.writeWords_of_ne, ramView_windowWord w σ.ram k]
    intro i hi same
    have := congrArg BitVec.toNat same
    rw [toNat_windowWord w k.isLt, toNat_wordAddress_of_lt (by omega)] at this
    omega
  have byte (x : Word) (m b : ℕ) (h : m = b) :
      some (x.extractLsb' (8 * m) 8) = some ((x >>> (8 * b)).setWidth 8) := by
    rw [h, BitVec.setWidth_ushiftRight_eq_extractLsb]
  have ram (k : Fin K) (b : ℕ) (hb : b < 8) :
      (storeInteger u base n).mem.get? (w.lowestAddress.toNat + 8 * k.val + b) =
        some ((Ext.writeWords (ramView w σ.ram) base (Ext.Bigint.ofNat n)
          (wordAddress w.lowestAddress k.val) >>> (8 * b)).setWidth 8) := by
    have address (i : ℕ) (hi : i < 4) : (wordAddress base i).toNat = base.toNat + 8 * i :=
      toNat_wordAddress_of_lt (by omega)
    simp only [storeInteger, Rv64i.storeMem_get, address 0 (by omega), address 1 (by omega),
      address 2 (by omega), address 3 (by omega)]
    split_ifs
    · rw [written k 3 (by omega) (by omega)]
      exact byte _ _ _ (by omega)
    · rw [written k 2 (by omega) (by omega)]
      exact byte _ _ _ (by omega)
    · rw [written k 1 (by omega) (by omega)]
      exact byte _ _ _ (by omega)
    · rw [written k 0 (by omega) (by omega)]
      exact byte _ _ _ (by omega)
    · rw [kept k (by omega)]
      exact rep.ram k b hb
  refine { pc := rep.pc, regs := fun r hr => ?_, ram := ram, code := rep.code,
           intact := fun _ _ h => by simp at h, inv := WholeRun.stepInvariant_withMem rep.inv _,
           misa := rep.misa, htif := rep.htif, pma := rep.pma, window := rep.window,
           mprv := ⟨rep.mprv.value⟩ }
  exact Rv64i.read_transfer _ _ u _ (fun _ _ => rfl) (rep.regs r hr)

/-! ### Retirement -/

/-- One Sail step of an Xbigint instruction. If a Sail state agrees with the machine state `σ` and
the machine steps from `σ` to `τ`, then the hart retires the instruction through the clause, and
its next state agrees with `τ`.
The word `bits` only enters Sail's finish, which ignores it. Sail is deterministic, so this next
state is the only one (`InstructionSet.retiresBy_some_unique`). -/
theorem retires_of_exec {w : Window K} {σ τ : State K} {s : SailState} {c : Call}
    (bits : BitVec 32) (agrees : StateAgrees w σ s) (executes : exec w c σ = some τ) :
    ∃ t, InstructionSet.RetiresBy bits s t (some (execute c)) ∧ StateAgrees w τ t := by
  have rep : Rv64i.Represents (fun _ => none) (fun _ => none) w σ s :=
    represents_iff_stateAgrees.mpr ⟨agrees, by simp, by simp [Rv64i.CodeIntact]⟩
  obtain ⟨inc, hinc⟩ := WholeRun.exists_should_inc s agrees.inv
  have prelude := rep.prelude inc
  unfold exec at executes
  split at executes
  case isFalse => cases executes
  rename_i inWindow
  obtain ⟨mem, step, rfl⟩ := Option.map_eq_some_iff.mp executes
  obtain ⟨-, n, result, rfl⟩ := Ext.Bigint.step_eq_some_iff.mp step
  have run := execute_eq prelude inWindow
  rw [result] at run
  dsimp only at run
  have stored := represents_storeInteger prelude (outputPort_inWindow inWindow) n
  obtain ⟨t, finish, final⟩ := Rv64i.Represents.finish stored bits (BitVec.addInt σ.pc 4)
    Std.ExtDHashMap.get?_insert_self
  exact ⟨t, ⟨agrees.inv.active, _, _, InstructionSet.prepare_run agrees hinc, run, finish⟩,
    (represents_iff_stateAgrees.mp final).1⟩

/-- On a Sail state that agrees with `σ`, the access condition is the window condition on the
registers of `σ`. -/
private theorem accessesInWindow_iff {w : Window K} {σ : State K} {s : SailState} {c : Call}
    (agrees : StateAgrees w σ s) :
    Ext.AccessesInWindow w s c.ports ↔ PortsInWindow w σ.read c.ports := by
  have rep : Rv64i.Represents (fun _ => none) (fun _ => none) w σ s :=
    represents_iff_stateAgrees.mpr ⟨agrees, by simp, by simp [Rv64i.CodeIntact]⟩
  exact Ext.accessesInWindow_iff fun p _ => rep.read p.base

/-- If the machine step succeeds, the ports lie in the window of Sail's base registers. -/
theorem accesses_of_exec {w : Window K} {σ τ : State K} {s : SailState} {c : Call}
    (agrees : StateAgrees w σ s) (executes : exec w c σ = some τ) :
    Ext.AccessesInWindow w s c.ports := by
  unfold exec at executes
  split at executes
  case isFalse => cases executes
  rename_i inWindow
  exact (accessesInWindow_iff agrees).mpr inWindow

/-- If the ports lie in the window and the hart retires the instruction through the clause, then
the machine step succeeds. The clause retires only when the result exists, as the step does.
Premise `access`: the base registers in Sail put every port in the window. -/
theorem exec_isSome_of_retires {w : Window K} {σ : State K} {s s' : SailState} {c : Call}
    {bits : BitVec 32} (agrees : StateAgrees w σ s) (access : Ext.AccessesInWindow w s c.ports)
    (retired : InstructionSet.RetiresBy bits s s' (some (execute c))) :
    (exec w c σ).isSome := by
  have rep : Rv64i.Represents (fun _ => none) (fun _ => none) w σ s :=
    represents_iff_stateAgrees.mpr ⟨agrees, by simp, by simp [Rv64i.CodeIntact]⟩
  have inWindow := (accessesInWindow_iff agrees).mp access
  obtain ⟨inc, hinc⟩ := WholeRun.exists_should_inc s agrees.inv
  obtain ⟨-, prepared, done, prepare, run, -⟩ := retired
  obtain rfl :=
    (EStateM.Result.ok.inj ((InstructionSet.prepare_run agrees hinc).symm.trans prepare)).2
  rw [execute_eq (rep.prelude inc) inWindow] at run
  simp only [exec, eq_true inWindow, ↓reduceIte, Option.isSome_map, Ext.Bigint.step,
    eq_true inWindow.addressable]
  cases result : c.result σ.read (ramView w σ.ram) with
  | none => simp [result] at run
  | some n => rfl

end Bigint

/-- The Xbigint instruction set satisfies the laws of an instruction set. Decoding is unique,
lowering accepts exactly the instructions of a configuration with Xbigint and sets no `Exit`.
One machine step of an instruction is one retiring step of its execute clause, with agreeing
states. These laws compare the machine with the clause `Bigint.execute`, which Sail lacks.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
theorem bigintSet_lawful : bigintSet.Lawful where
  unique {bits i j} first second := by
    change Ext.Bigint.decode bits = some i at first
    change Ext.Bigint.decode bits = some j at second
    exact Option.some.inj (first.symm.trans second)
  lower_isSome cfg lowestAddress pc c := by
    change (Bigint.lower cfg lowestAddress pc c).isSome ↔ cfg.xbigint = true
    cases h : cfg.xbigint <;> simp [Bigint.lower, h]
  lower_exit {cfg lowestAddress pc c row} lowered := by
    change Bigint.lower cfg lowestAddress pc c = some row at lowered
    unfold Bigint.lower at lowered
    split at lowered
    · cases lowered
      rfl
    · cases lowered
  sound {_ _ w σ s s' bits c} agrees _ _ _ _ _ access retired := by
    obtain ⟨τ, executes⟩ :=
      Option.isSome_iff_exists.mp (Bigint.exec_isSome_of_retires agrees access retired)
    obtain ⟨t, run, next⟩ := Bigint.retires_of_exec bits agrees executes
    obtain rfl := InstructionSet.retiresBy_some_unique run retired
    exact ⟨τ, executes, next⟩
  complete {_ _ w σ τ s bits c} agrees _ _ _ _ _ executes _ _ := by
    obtain ⟨t, run, _⟩ := Bigint.retires_of_exec bits agrees executes
    exact ⟨Bigint.accesses_of_exec agrees executes, t, run⟩

end BinaryJoltQed.Full
