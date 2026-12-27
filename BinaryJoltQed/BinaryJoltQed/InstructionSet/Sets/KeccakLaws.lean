import BinaryJoltQed.InstructionSet.Sets.Keccak
import BinaryJoltQed.InstructionSet.Laws
import BinaryJoltQed.InstructionSet.Clause
import BinaryJoltQed.Ext.Keccak.Proofs.Step
import BinaryJoltQed.Refinement.Preservation
import BinaryJoltQed.Refinement.Simulation

/-!
# The laws of the Xkeccak instruction set

`keccakSet_lawful` proves the five laws of `InstructionSet.Lawful` for `keccakSet`.

* A word encodes at most one Xkeccak instruction, because the decoder is a function.
* Lowering accepts exactly the instructions of a configuration with Xkeccak and never sets `Exit`.
* The machine step succeeds exactly when every port lies in the window. Then Sail's prelude, the
  clause `Keccak.sailExecute` and Sail's finish retire the instruction, and the next states agree
  (`Keccak.retires_of_exec`).

The laws compare the machine with the execute clause of `InstructionSet/Sets/Keccak.lean`. Sail
has no model of Xkeccak, so they say nothing about hardware beyond that clause.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Ext (PortsInWindow ramView ramWords portRegisters toNat_wordAddress_of_lt
  toNat_windowWord ramView_windowWord)

noncomputable section

namespace BinaryJoltQed.Full

namespace Keccak

variable {K : ℕ}

open private WholeRun.PlatformMemory.assemble_load_bytes from BinaryJoltQed.Hart.Misaligned
open private read_transfer from BinaryJoltQed.Refinement.Preservation

/-! ## Registers -/

/-- No port has `x0` as its base register. -/
private theorem base_ne_zero (c : Ext.Keccak.Call) : ∀ p ∈ c.ports, p.base ≠ 0 := by
  cases c <;> simp [Ext.Keccak.Call.ports]

/-- The registers that the clause reads give the same base address as `regs` for every port. -/
private theorem portRegisters_base (c : Ext.Keccak.Call) (regs : Reg → Word) :
    ∀ p ∈ c.ports, regs p.base = portRegisters (regs 10) (regs 11) (regs 12) p.base := by
  cases c <;> simp [Ext.Keccak.Call.ports, portRegisters]

/-- The step reads the registers only at the bases of the ports. -/
private theorem step_congr {c : Ext.Keccak.Call} {regs regs' : Reg → Word} (mem : Ext.Mem)
    (h : ∀ p ∈ c.ports, regs p.base = regs' p.base) :
    Ext.Keccak.step c regs mem = Ext.Keccak.step c regs' mem := by
  cases c <;> simp only [Ext.Keccak.Call.ports, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h <;>
    simp only [Ext.Keccak.step, Ext.Keccak.Call.ports, Ext.Keccak.Call.input,
      Ext.Keccak.Call.writeOutput, Ext.Port.Addressable, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, h]

/-! ## Memory -/

/-- The bytes of a word at an address give that word in Sail memory. -/
private theorem sailWord_of_bytes {mem : SailMemory} {address v : Word}
    (bytes : ∀ b < 8, mem.get? (address.toNat + b) = some ((v >>> (8 * b)).setWidth 8)) :
    sailWord mem address = v := by
  have each : (fun i : Fin 8 => (mem.get? (address.toNat + i.val)).getD 0) =
      fun i : Fin 8 => (v >>> (8 * i.val)).setWidth 8 := by
    funext i
    rw [bytes i.val i.isLt]
    rfl
  unfold sailWord
  rw [each, WholeRun.PlatformMemory.assemble_load_bytes]
  exact BitVec.setWidth_eq v

/-- Sail memory agrees with the RAM words `ram` byte by byte. -/
private def BytesAgree (w : Window K) (ram : Fin K → Word) (mem : SailMemory) : Prop :=
  ∀ k : Fin K, ∀ b < 8, mem.get? (w.lowestAddress.toNat + 8 * k.val + b) =
    some (((ram k) >>> (8 * b)).setWidth 8)

/-- Where Sail memory agrees with RAM, an aligned word inside RAM reads the same from both. -/
private theorem sailWord_eq_ramView {w : Window K} {ram : Fin K → Word} {mem : SailMemory}
    (agrees : BytesAgree w ram mem) {address : Word} (aligned : address.toNat % 8 = 0)
    (low : w.lowestAddress.toNat ≤ address.toNat)
    (high : address.toNat + 8 ≤ w.lowestAddress.toNat + 8 * K) :
    sailWord mem address = ramView w ram address := by
  have := w.aligned
  unfold ramView
  rw [dite_eq_left ⟨low, by omega⟩]
  apply sailWord_of_bytes
  intro b hb
  have word := agrees ⟨(address.toNat - w.lowestAddress.toNat) / 8, by omega⟩ b hb
  dsimp only at word
  rwa [show w.lowestAddress.toNat + 8 * ((address.toNat - w.lowestAddress.toNat) / 8) + b =
    address.toNat + b by omega] at word

/-- Every port word inside the window reads the same from Sail memory and from RAM. -/
private theorem port_words_agree {w : Window K} {ram : Fin K → Word} {mem : SailMemory}
    {c : Ext.Keccak.Call} {regs : Reg → Word} (agrees : BytesAgree w ram mem)
    (inside : PortsInWindow w regs c.ports) {p : Ext.Port} (hp : p ∈ c.ports) {i : ℕ}
    (hi : i < p.words) :
    sailWord mem (Ext.wordAddress (regs p.base) i) =
      ramView w ram (Ext.wordAddress (regs p.base) i) := by
  obtain ⟨aligned, low, high⟩ := inside p hp
  have := w.fits
  have address := toNat_wordAddress_of_lt (base := regs p.base) (i := i) (by omega)
  exact sailWord_eq_ramView agrees (by omega) (by omega) (by omega)

/-- Sail memory holds every byte of a port inside the window. -/
private theorem portBytesPresent {w : Window K} {ram : Fin K → Word} {mem : SailMemory}
    {c : Ext.Keccak.Call} {regs : Reg → Word} (agrees : BytesAgree w ram mem)
    (inside : PortsInWindow w regs c.ports) : PortBytesPresent c regs mem := by
  intro p hp j hj
  obtain ⟨aligned, low, high⟩ := inside p hp
  have := w.aligned
  have byte := agrees ⟨((regs p.base).toNat - w.lowestAddress.toNat) / 8 + j / 8, by omega⟩
    (j % 8) (by omega)
  dsimp only at byte
  rw [show (regs p.base).toNat + j = w.lowestAddress.toNat +
    8 * (((regs p.base).toNat - w.lowestAddress.toNat) / 8 + j / 8) + j % 8 by omega, byte]
  rfl

/-- The byte addresses that an instruction writes are the bytes of its written ports. -/
private theorem mem_writtenAddresses {c : Ext.Keccak.Call} {regs : Reg → Word} {n : ℕ} :
    n ∈ writtenAddresses c regs ↔
      ∃ p ∈ c.ports, p.direction.writes ∧ ∃ j < 8 * p.words, n = (regs p.base).toNat + j := by
  simp only [writtenAddresses, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨p, ⟨hp, hw⟩, j, hj, rfl⟩
    exact ⟨p, hp, hw, j, hj, rfl⟩
  · rintro ⟨p, hp, hw, j, hj, rfl⟩
    exact ⟨p, ⟨hp, hw⟩, j, hj, rfl⟩

/-- A byte written by `writeBytes` reads back. Other bytes keep their values. -/
private theorem writeBytes_get? (mem : SailMemory) (addresses : List ℕ) (byte : ℕ → BitVec 8)
    (n : ℕ) : (writeBytes mem addresses byte).get? n =
      if n ∈ addresses then some (byte n) else mem.get? n := by
  induction addresses generalizing mem with
  | nil => simp [writeBytes]
  | cons a rest ih =>
    simp only [writeBytes, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hn : n ∈ rest
    · simp [hn]
    · by_cases ha : n = a
      · subst ha
        simp
      · simp [hn, ha, Ne.symm ha, Std.ExtHashMap.getElem?_insert]

/-- The two steps agree on every word that they write. Both permute the same input, because the
port words they read agree. -/
private theorem outputs_agree {w : Window K} {ram : Fin K → Word} {mem : SailMemory}
    {c : Ext.Keccak.Call} {regs : Reg → Word} {out out' : Ext.Mem} (agrees : BytesAgree w ram mem)
    (inside : PortsInWindow w regs c.ports)
    (sail : Ext.Keccak.step c regs (sailWord mem) = some out')
    (machine : Ext.Keccak.step c regs (ramView w ram) = some out) {p : Ext.Port}
    (hp : p ∈ c.ports) (hw : p.direction.writes) {i : ℕ} (hi : i < p.words) :
    out' (Ext.wordAddress (regs p.base) i) = out (Ext.wordAddress (regs p.base) i) := by
  have input : c.input regs (sailWord mem) = c.input regs (ramView w ram) :=
    Ext.Keccak.input_congr fun q hq _ _ ⟨j, hj, e⟩ => e ▸ port_words_agree agrees inside hq hj
  have first := Ext.Keccak.step_output sail hp hw hi
  rw [input, ← Ext.Keccak.step_output machine hp hw hi] at first
  exact Option.some.inj first

/-- One byte of Sail memory after the clause, at RAM word `k`. -/
private theorem byte_after {w : Window K} {ram : Fin K → Word} {mem : SailMemory}
    {c : Ext.Keccak.Call} {regs : Reg → Word} {out out' : Ext.Mem} (agrees : BytesAgree w ram mem)
    (inside : PortsInWindow w regs c.ports)
    (sail : Ext.Keccak.step c regs (sailWord mem) = some out')
    (machine : Ext.Keccak.step c regs (ramView w ram) = some out) (k : Fin K) {b : ℕ}
    (hb : b < 8) :
    (writeBytes mem (writtenAddresses c regs) (outputByte out')).get?
        (w.lowestAddress.toNat + 8 * k.val + b) =
      some (((out (Ext.wordAddress w.lowestAddress k.val)) >>> (8 * b)).setWidth 8) := by
  have := w.aligned
  have := w.fits
  have word := toNat_windowWord w k.isLt
  rw [writeBytes_get?]
  split_ifs with written
  · obtain ⟨p, hp, hw, j, hj, e⟩ := mem_writtenAddresses.mp written
    obtain ⟨aligned, low, high⟩ := inside p hp
    have address := toNat_wordAddress_of_lt (base := regs p.base) (i := j / 8) (by omega)
    have same : BitVec.ofNat 64 ((w.lowestAddress.toNat + 8 * k.val + b) / 8 * 8) =
        Ext.wordAddress (regs p.base) (j / 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    unfold outputByte
    rw [same, outputs_agree agrees inside sail machine hp hw (by omega), ← same,
      show (w.lowestAddress.toNat + 8 * k.val + b) % 8 = b by omega,
      show (w.lowestAddress.toNat + 8 * k.val + b) / 8 * 8 = w.lowestAddress.toNat + 8 * k.val
        by omega]
    have := k.isLt
    exact congrArg (fun a => some (((out a) >>> (8 * b)).setWidth 8))
      (BitVec.eq_of_toNat_eq (by rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
  · rw [agrees k b hb, Ext.Keccak.step_frame machine, ramView_windowWord]
    rintro p hp hw ⟨i, hi, e⟩
    obtain ⟨aligned, low, high⟩ := inside p hp
    have address := toNat_wordAddress_of_lt (base := regs p.base) (i := i) (by omega)
    have := congrArg BitVec.toNat e
    exact written (mem_writtenAddresses.mpr ⟨p, hp, hw, 8 * i + b, by omega, by omega⟩)

/-- If every port lies in the window, the clause's memory update succeeds. Its result agrees with
the machine's RAM after the step. -/
private theorem sailMemoryStep_agrees {w : Window K} {ram : Fin K → Word} {mem : SailMemory}
    {c : Ext.Keccak.Call} {regs : Reg → Word} {out : Ext.Mem} (agrees : BytesAgree w ram mem)
    (inside : PortsInWindow w regs c.ports)
    (machine : Ext.Keccak.step c regs (ramView w ram) = some out) :
    ∃ mem', sailMemoryStep c regs mem = some mem' ∧
      BytesAgree w (ramWords w out) mem' := by
  obtain ⟨out', sail⟩ := Option.isSome_iff_exists.mp
    (Ext.Keccak.step_isSome_iff.mpr (Ext.Keccak.step_isSome_iff.mp (by rw [machine]; rfl)))
  refine ⟨_, ?_, fun k b hb => byte_after agrees inside sail machine k hb⟩
  rw [sailMemoryStep, ite_eq_left (portBytesPresent agrees inside), sail]
  rfl

/-! ## The Sail step -/

/-- The clause retires when its memory update succeeds. It changes only memory. -/
private theorem sailExecute_run {c : Ext.Keccak.Call} {p : SailState} {x10 x11 x12 : Word}
    {mem : SailMemory} (h10 : rX_bits (.Regidx 10) p = .ok x10 p)
    (h11 : rX_bits (.Regidx 11) p = .ok x11 p) (h12 : rX_bits (.Regidx 12) p = .ok x12 p)
    (hm : sailMemoryStep c (portRegisters x10 x11 x12) p.mem = some mem) :
    sailExecute c p = .ok (.Retire_Success ()) { p with mem := mem } := by
  simp only [sailExecute, bind, EStateM.bind, h10, h11, h12, EStateM.get, hm, EStateM.set, pure,
    EStateM.pure]

/-- A new memory that agrees with new RAM words keeps the representation. Registers do not
change. -/
private theorem represents_withMem {w : Window K} {σ : State K} {p : SailState}
    {mem : SailMemory} {ram : Fin K → Word}
    (h : Represents (fun _ => none) (fun _ => none) w σ p) (agrees : BytesAgree w ram mem) :
    Represents (fun _ => none) (fun _ => none) w { σ with ram := ram } { p with mem := mem } where
  pc := h.pc
  regs r hr := read_transfer _ _ p _ (fun _ _ => rfl) (h.regs r hr)
  ram := agrees
  code := by simp
  intact := by simp [Rv64i.CodeIntact]
  inv := WholeRun.stepInvariant_withMem h.inv mem
  misa := h.misa
  htif := h.htif
  pma := h.pma
  window := h.window
  mprv := ⟨h.mprv.value⟩

/-- The machine step of an Xkeccak instruction succeeds exactly when every port lies in the window.
The window keeps every port below `2^64` with an aligned base, so `Ext.Keccak.step` succeeds. -/
theorem exec_isSome_iff (w : Window K) (c : Ext.Keccak.Call) (σ : State K) :
    (exec w c σ).isSome ↔ PortsInWindow w σ.read c.ports := by
  unfold exec
  split_ifs with inside
  · rw [Option.isSome_map]
    exact iff_of_true (Ext.Keccak.step_isSome_iff.mpr inside.addressable) inside
  · simp [inside]

/-- On a Sail state that agrees with the machine state `σ`, the access condition is the window
condition on the registers of `σ`.
The registers of the ports are `x10`, `x11` and `x12`, never `x0`, so `StateAgrees` reads them. -/
theorem accessesInWindow_iff {w : Window K} {σ : State K} {s : SailState} {c : Ext.Keccak.Call}
    (agrees : StateAgrees w σ s) :
    Ext.AccessesInWindow w s c.ports ↔ PortsInWindow w σ.read c.ports :=
  Ext.accessesInWindow_iff fun p hp => agrees.regs _ (base_ne_zero c p hp)

/-- One Sail step of an Xkeccak instruction. If a Sail state agrees with the machine state `σ`
and the machine steps from `σ` to `τ`, then Sail retires the instruction through the clause
`sailExecute`, and its next state agrees with `τ`.

Any instruction word `bits` will do: Sail's finish only records it. The PC need not be aligned. -/
theorem retires_of_exec {w : Window K} {σ τ : State K} {s : SailState} {c : Ext.Keccak.Call}
    (bits : BitVec 32) (agrees : StateAgrees w σ s) (executes : exec w c σ = some τ) :
    ∃ t, InstructionSet.RetiresBy bits s t (some (sailExecute c)) ∧ StateAgrees w τ t := by
  unfold exec at executes
  split_ifs at executes with inside
  obtain ⟨out, machine, rfl⟩ := Option.map_eq_some_iff.mp executes
  have same := portRegisters_base c σ.read
  rw [step_congr _ same] at machine
  obtain ⟨inc, hinc⟩ := WholeRun.exists_should_inc s agrees.inv
  have rep : Represents (fun _ => none) (fun _ => none) w σ (Step.preludeState s inc σ.pc 4) :=
    (represents_iff_stateAgrees.mpr ⟨agrees, by simp, by simp [Rv64i.CodeIntact]⟩).prelude inc
  obtain ⟨mem, update, ram⟩ := sailMemoryStep_agrees rep.ram (PortsInWindow.congr same inside)
    machine
  obtain ⟨t, finish, final⟩ := Rv64i.Represents.finish (represents_withMem rep ram) bits
    (BitVec.addInt σ.pc 4) Std.ExtDHashMap.get?_insert_self
  refine ⟨t, ⟨agrees.inv.active, _, _, InstructionSet.prepare_run agrees hinc,
    sailExecute_run (rep.read 10) (rep.read 11) (rep.read 12) update, finish⟩, ?_⟩
  rw [show BitVec.addInt σ.pc 4 = σ.pc + 4 from rfl] at final
  exact (represents_iff_stateAgrees.mp final).1

end Keccak

/-- The Xkeccak instruction set satisfies the laws of an instruction set. Decoding is unique,
lowering accepts exactly the enabled instructions and sets no `Exit`, and one machine step is one
retiring Sail step through the clause `Keccak.sailExecute`, with agreeing states.
`crates/binary-jolt-arith/src/bytecode/ports.rs::MemoryCall::lower_port_call` -/
theorem keccakSet_lawful : keccakSet.Lawful where
  unique first second := Option.some.inj (first.symm.trans second)
  lower_isSome cfg _ pc c := by
    change (Keccak.lower cfg pc c).isSome ↔ cfg.xkeccak = true
    cases h : cfg.xkeccak <;> simp [Keccak.lower, h]
  lower_exit {cfg _ pc c row} lowered := by
    change Keccak.lower cfg pc c = some row at lowered
    unfold Keccak.lower at lowered
    split at lowered
    · obtain rfl := Option.some.inj lowered
      rfl
    · cases lowered
  sound {_ _ w σ s s' bits c} agrees _ _ _ _ _ access retired := by
    have inside := (Keccak.accessesInWindow_iff agrees).mp access
    obtain ⟨τ, executes⟩ := Option.isSome_iff_exists.mp ((Keccak.exec_isSome_iff w c σ).mpr inside)
    obtain ⟨t, run, next⟩ := Keccak.retires_of_exec bits agrees executes
    obtain rfl := InstructionSet.retiresBy_some_unique retired run
    exact ⟨τ, executes, next⟩
  complete {_ _ w σ τ s bits c} agrees _ _ _ _ _ executes _ _ := by
    have machine : Keccak.exec w c σ = some τ := executes
    have inside := (Keccak.exec_isSome_iff w c σ).mp (by rw [machine]; rfl)
    obtain ⟨t, run, _⟩ := Keccak.retires_of_exec bits agrees executes
    exact ⟨(Keccak.accessesInWindow_iff agrees).mpr inside, t, run⟩

end BinaryJoltQed.Full
