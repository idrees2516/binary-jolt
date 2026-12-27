import BinaryJoltQed.Ext.Memory
import BinaryJoltQed.Hart.State
import BinaryJoltQed.Bytecode.Eval

/-!
# Memory calls and the RAM window

A *memory call* is an Xkeccak or Xbigint instruction. It reads and writes RAM only through its
*ports* (`Ext.Port`). A port is a run of consecutive 64-bit words. A register holds the byte address
of its first word. Xkeccak and Xbigint use `x10`, `x11` and `x12` as base registers.

The *RAM window* (`Rv64i.Window`) is the machine's RAM: `K` words from the lowest RAM address up.
It starts at a multiple of 8 and ends at or below `2^64`. A memory call may only touch words
inside the window. Rust's tracer refuses any other call.

A memory call reads and writes RAM directly. It does not run the PMP, PMA and MMIO checks of an
ordinary load or store. The window predicate of this file asks two things: each port base is a
multiple of 8, and each port lies inside the window.

Rust's tracer checks more, and this file does not model it. There are three separate checks.
* Port observability: each port word must be observable for a read. A read may observe the stack
  canary, and below RAM the input and advice regions.
* Output ports: each word of an output port must also be observable for a write. A word that
  is not protected must lie outside the stack canary, and below RAM outside the input and advice
  regions. A protected word passes this check.
* Protected words: each word that a call writes is checked once more. The tracer rejects a write
  that changes the value of a canary word or a protected word. A write of the same value passes.

So a call may read the canary, and it may write a protected word without changing it.
`crates/binary-jolt-tracer/src/source_trace/memory_call.rs::InstructionTable::check_port`,
`crates/binary-jolt-tracer/src/source_trace/ram.rs::SourceMemory::is_observable`,
`crates/binary-jolt-tracer/src/source_trace/memory.rs::SourceProgram::check_store_word`

This file holds what the two memory-call instruction sets share.

## Main definitions

* `ramView`: the RAM words of the machine as a memory indexed by byte address.
* `ramWords`: the RAM words of a memory indexed by byte address, the inverse direction.
* `PortInWindow`, `PortsInWindow`: a port, and every port of a list, lie in the window.
* `AccessesInWindow`: the same condition, with each base read from a Sail state.
* `portRegisters`: the register file seen by a memory call, built from `x10`, `x11` and `x12`.
* `adviceRow`: the `ADVICE` bytecode row of a memory call.

## Main statements

* `toNat_windowWord`: the address of RAM word `k` is the lowest address plus `8 * k`.
* `ramView_windowWord`: the view reads RAM word `k` at its address.
* `PortInWindow.exists_index`, `PortInWindow.of_index`: a port in the window starts at a RAM word.
* `PortsInWindow.addressable`: a port in the window is a run of aligned words below `2^64`.
* `accessesInWindow_iff`: on agreeing registers, the access condition is the window condition.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Ext

open Rv64i (Reg Word Window)
open Bytecode (BytecodeRow)

variable {K : ℕ}

/-! ## The window as memory -/

/-- **The RAM words as a memory indexed by byte address.** The word at address `a` is the RAM word
that contains byte `a`. Addresses outside the window read as zero.
A memory call reads only multiples of 8, so the rounding down never matters.
Read `ram k` as RAM word `k`, at byte address `lowestAddress + 8 * k`. -/
def ramView (w : Window K) (ram : Fin K → Word) : Mem := fun address =>
  if h : w.lowestAddress.toNat ≤ address.toNat ∧
      address.toNat < w.lowestAddress.toNat + 8 * K then
    ram ⟨(address.toNat - w.lowestAddress.toNat) / 8, by omega⟩
  else 0

/-- **The RAM words of a memory indexed by byte address.** RAM word `k` is the memory word at
byte address `lowestAddress + 8 * k`. A memory call writes its result back to RAM this way. -/
def ramWords (w : Window K) (mem : Mem) : Fin K → Word := fun k =>
  mem (wordAddress w.lowestAddress k.val)

/-! ## Ports in the window -/

/-- **A port lies in the window.** The port has `words` words and starts at byte address `base`.
Its base is a multiple of 8, and all its bytes lie in the window.
In Lean the three conditions are on natural numbers, so no address wraps.
The base must be aligned because the tracer refuses a misaligned port word.
`crates/binary-jolt-tracer/src/source_trace/memory_call.rs::InstructionTable::check_port` -/
def PortInWindow (w : Window K) (base : Word) (words : ℕ) : Prop :=
  base.toNat % 8 = 0 ∧ w.lowestAddress.toNat ≤ base.toNat ∧
    base.toNat + 8 * words ≤ w.lowestAddress.toNat + 8 * K

instance (w : Window K) (base : Word) (words : ℕ) : Decidable (PortInWindow w base words) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **Every port of a list lies in the window.** The base address of each port is read from
`regs`. Read `ports` as the ports of one memory call, `c.ports`.
`crates/binary-jolt-tracer/src/source_trace/memory_call.rs::SourceProgram::execute_port_call_mode`,
`InstructionTable::execute_port_call_mode` -/
def PortsInWindow (w : Window K) (regs : Reg → Word) (ports : List Port) : Prop :=
  ∀ p ∈ ports, PortInWindow w (regs p.base) p.words

instance (w : Window K) (regs : Reg → Word) (ports : List Port) :
    Decidable (PortsInWindow w regs ports) :=
  inferInstanceAs (Decidable (∀ p ∈ ports, _))

/-- **The access condition of a memory call on a Sail state.** For each port, Sail reads its base
register without changing the state, and the port lies in the window.
In Lean this reads the base register with `rX_bits`, as `Machine.Run.AccessInWindow` does for a
load or store.
`crates/binary-jolt-tracer/src/source_trace/memory_call.rs::InstructionTable::check_port` -/
def AccessesInWindow (w : Window K) (s : SailState) (ports : List Port) : Prop :=
  ∀ p ∈ ports, ∃ v, rX_bits (.Regidx p.base) s = .ok v s ∧ PortInWindow w v p.words

/-- **The register file seen by a memory call.** It holds the three values read from `x10`, `x11`
and `x12`. Every other register reads as zero here, since no port uses it. -/
def portRegisters (x10 x11 x12 : Word) : Reg → Word := fun r =>
  if r = 10 then x10 else if r = 11 then x11 else if r = 12 then x12 else 0

/-! ## The bytecode row -/

/-- **The bytecode row of a memory call at `pc`.** It is an `ADVICE` row whose immediate `code` is
the advice code of the call. Its operands are `x10`, `x11` and `x12`, and it falls through to
`pc + 4`. Rust's row also stores the call itself, in a field that the Lean row lacks.
`crates/binary-jolt-arith/src/bytecode/ports.rs::MemoryCall::lower_port_call` -/
def adviceRow (pc code : Word) : BytecodeRow :=
  { exit := false, mode := none, tag := none, variant := some .ADVICE, pc := pc, imm := code,
    fallThroughPc := pc + 4, pcPlusImm := pc, rs1 := 10, rs2 := 11, rd := 12 }

/-! ## Addresses of RAM words -/

/-- Word `i` of a run lies `8 * i` bytes above the base when the run does not wrap. -/
theorem toNat_wordAddress_of_lt {base : Word} {i : ℕ} (h : base.toNat + 8 * i < 2 ^ 64) :
    (wordAddress base i).toNat = base.toNat + 8 * i := by
  rw [wordAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The address of RAM word `k` is the lowest address plus `8 * k`, without wrapping.** The
premise `k < K` keeps the word inside the window, which ends at or below `2^64`. -/
theorem toNat_windowWord (w : Window K) {k : ℕ} (hk : k < K) :
    (wordAddress w.lowestAddress k).toNat = w.lowestAddress.toNat + 8 * k := by
  have := w.fits
  exact toNat_wordAddress_of_lt (by omega)

/-- **The view reads RAM word `k` at any address of its first byte.** -/
theorem ramView_of_toNat (w : Window K) (ram : Fin K → Word) {address : Word} {k : Fin K}
    (h : address.toNat = w.lowestAddress.toNat + 8 * k.val) : ramView w ram address = ram k := by
  have := k.isLt
  unfold ramView
  rw [dite_eq_left ⟨by omega, by omega⟩]
  congr 1
  ext
  simp only [h]
  omega

/-- **The view reads RAM word `k` at its address.** -/
theorem ramView_windowWord (w : Window K) (ram : Fin K → Word) (k : Fin K) :
    ramView w ram (wordAddress w.lowestAddress k.val) = ram k :=
  ramView_of_toNat w ram (toNat_windowWord w k.isLt)

/-! ## Ports in the window -/

/-- **A port in the window starts at a RAM word.** It starts at word `k`, and its words are RAM
words `k` to `k + words - 1`. -/
theorem PortInWindow.exists_index {w : Window K} {base : Word} {words : ℕ}
    (h : PortInWindow w base words) :
    ∃ k, k + words ≤ K ∧ base = wordAddress w.lowestAddress k := by
  obtain ⟨aligned, low, high⟩ := h
  have := w.aligned
  have := base.isLt
  refine ⟨(base.toNat - w.lowestAddress.toNat) / 8, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_wordAddress_of_lt (by omega)]
  omega

/-- **A port that starts at a RAM word and ends inside RAM lies in the window.** The premise
`0 < words` excludes an empty port just past the last RAM word, whose address may wrap to zero. -/
theorem PortInWindow.of_index {w : Window K} {base : Word} {words k : ℕ}
    (hk : k + words ≤ K) (hpos : 0 < words) (hbase : base = wordAddress w.lowestAddress k) :
    PortInWindow w base words := by
  have := w.aligned
  have address := toNat_windowWord w (k := k) (by omega)
  rw [← hbase] at address
  refine ⟨by omega, by omega, by omega⟩

/-- **A port in the window is a run of aligned words below `2^64`.** -/
theorem PortInWindow.addressable {w : Window K} {regs : Reg → Word} {p : Port}
    (h : PortInWindow w (regs p.base) p.words) : p.Addressable regs :=
  ⟨h.1, le_trans h.2.2 w.fits⟩

/-- **Every port in the window is a run of aligned words below `2^64`.** -/
theorem PortsInWindow.addressable {w : Window K} {regs : Reg → Word} {ports : List Port}
    (h : PortsInWindow w regs ports) : ∀ p ∈ ports, p.Addressable regs := fun p hp =>
  (h p hp).addressable

/-- **The window condition reads the registers only at the bases of the ports.** -/
theorem PortsInWindow.congr {w : Window K} {regs regs' : Reg → Word} {ports : List Port}
    (same : ∀ p ∈ ports, regs p.base = regs' p.base) (h : PortsInWindow w regs ports) :
    PortsInWindow w regs' ports := fun p hp => by
  rw [← same p hp]
  exact h p hp

/-- **On agreeing registers, the access condition is the window condition.** The premise says
Sail reads `regs p.base` from the base register of each port, without changing the state. -/
theorem accessesInWindow_iff {w : Window K} {s : SailState} {regs : Reg → Word}
    {ports : List Port} (read : ∀ p ∈ ports, rX_bits (.Regidx p.base) s = .ok (regs p.base) s) :
    AccessesInWindow w s ports ↔ PortsInWindow w regs ports := by
  constructor
  · intro access p hp
    obtain ⟨v, hv, inside⟩ := access p hp
    obtain rfl := (EStateM.Result.ok.inj (hv.symm.trans (read p hp))).1
    exact inside
  · exact fun inside p hp => ⟨_, read p hp, inside p hp⟩

end BinaryJoltQed.Ext
