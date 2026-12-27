import BinaryJoltQed.Piop.Ports.Defs.Memory
import BinaryJoltQed.Ext.Window

/-!
# A Keccak port record of one permutation call

A Keccak port record commits one Xkeccak call. It holds the state after twelve rounds, the flavour
flags, the cycle, the first RAM word of each port and the increments of the written port. This
file states when a record matches one call `Ext.Keccak.step`. It also builds the record that an
honest prover commits for that call.

The step reads memory by byte address. The port identities read RAM by word index, counted from
the start of the RAM window. `Ram.ofMem` connects the two views. The condition that every port of
a call lies in RAM is `Ext.PortsInWindow`, shared with the instruction sets.

## Main definitions

* `keccakWrittenPort`: the port that a Keccak call writes.
* `keccakCheckpoint`, `checkpointLanes`: the state after twelve rounds, and its 25 lanes.
* `keccakIncrement`: the increments of the written port, old word XOR new word.
* `keccakFlags`: the flags of a call inside its partition.
* `ramWordIndex`, `Ram.ofMem`: byte addresses and memory by RAM word index.
* `KeccakPortRecord.ofStep`: the honest record of one call.
* `KeccakPortRecord.Matches`: the relation between a record and one call.
* `KeccakCallState`, `KeccakRecordsHold`, `honestKeccakRecords`: the records of one partition in a
  trace of `T` cycles, and the honest ones.
-/

namespace BinaryJoltQed.Piop.Ports

open BinaryJoltQed.Ext
open Rv64i (Reg Word Window)

variable {K : ℕ}

/-! ## The parts of an honest record -/

/-- **The port that a Keccak call writes.** `KECCAKF` and `KECCAKF_XOR` write the 25 state lanes
at `x10`. The two hash calls write the 4 digest lanes at `x12`. Every other port only reads.
`crates/binary-jolt-isa/src/ports.rs::PortCall::ports` -/
def keccakWrittenPort : Keccak.Call → Port
  | .keccakF | .keccakFXor => ⟨10, 0, 25, .readWrite⟩
  | .sha3_256_64 | .keccak256_64 => ⟨12, 0, 4, .write⟩

/-- **The checkpoint of a permutation input**: the state after rounds 0 to 11, in 32 words.
Words 0 to 24 are the lanes by slot. Words 25 to 31 are zero. Rust pads the input with zero words
there, and the rounds keep them.
`crates/binary-jolt-arith/src/records.rs::KeccakRecord::from_ports_with_output` -/
def keccakCheckpoint (input : Keccak.State) : Vector Word 32 :=
  let lanes := Keccak.State.ofLanes (Keccak.firstHalf input.toLanes)
  .ofFn fun word => lanes.toArray.getD word.val 0

/-- **The lanes of a stored checkpoint**: its words 0 to 24. The last twelve rounds start from
these lanes.
`crates/binary-jolt-arith/src/records.rs::KeccakRecord::complete` -/
def checkpointLanes (s12 : Vector Word 32) : Keccak.State :=
  .ofFn fun slot => s12[slot.val]'(Nat.lt_trans slot.isLt (by decide))

/-- **The increments of a call**, lane by lane. Lane `ℓ` of the written port gets its old word
XOR its new word. The new word is lane `ℓ` of the permuted input. Lanes past the written port
get zero. `regs` and `mem` are the registers and memory before the call.
`crates/binary-jolt-arith/src/records.rs::KeccakRecord::from_ports_with_output` -/
def keccakIncrement (call : Keccak.Call) (regs : Reg → Word) (mem : Mem) : Vector Word 25 :=
  let port := keccakWrittenPort call
  let output := Keccak.permute (call.input regs mem)
  .ofFn fun lane =>
    if lane.val < port.words then mem (wordAddress (regs port.base) lane.val) ^^^ output[lane]
    else 0

/-- **The flags of a call inside its partition.** Exactly the flag of the call's flavour is set.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs::KeccakPortRecord::place` -/
def keccakFlags (call : Keccak.Call) : Vector Bool 2 :=
  .ofFn fun flag => decide (flag = keccakFlag call)

/-! ## Byte addresses and RAM words -/

/-- **The RAM word index of a byte address**: its distance from the start of RAM, in words. Rust
refuses an address below the window or off a word boundary before it divides. Here
`Ext.PortsInWindow` excludes both cases.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs::KeccakPortRecord::place` -/
def ramWordIndex (window : Window K) (address : Word) : ℕ :=
  (address - window.lowestAddress).toNat / 8

/-- **Memory read by RAM word index.** Word `k` is the memory word at byte address
`lowestAddress + 8k`. This adapter is Lean only. It connects the byte-addressed memory of
`Ext.Keccak.step` to the word-indexed RAM of the port identities. -/
def Ram.ofMem (window : Window K) (mem : Mem) : Ram :=
  fun k => mem (wordAddress window.lowestAddress k)

/-! ## The honest record and the relation -/

/-- **The honest record of one call** `call` at cycle `cycle`. `regs` and `mem` are the registers
and memory before the call. The checkpoint is the input after twelve rounds. The flags select
the call's flavour. Each used port gets the RAM word index of its first address, and an unused
port gets zero. The increments are those of the written port.
`crates/binary-jolt-arith/src/records.rs::KeccakRecord::from_ports_with_output`,
`KeccakRecord::from_ports_with_output`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs::KeccakPortRecord::place` -/
def KeccakPortRecord.ofStep (window : Window K) (call : Keccak.Call) (cycle : ℕ)
    (regs : Reg → Word) (mem : Mem) : KeccakPortRecord where
  s12 := keccakCheckpoint (call.input regs mem)
  flags := keccakFlags call
  cycle := cycle
  bases := .ofFn fun port =>
    if h : port.val < call.ports.length then
      ramWordIndex window (regs call.ports[port.val].base)
    else 0
  increment := keccakIncrement call regs mem

/-- **A record matches one Keccak call.** The call is `call` at cycle `cycle`, with registers
`regs` and memory `mem` before it. RAM is the window `window` of `K` words. Each field is one
equation of the record. Together they say the record is what an honest prover commits for this
call. `KeccakPortRecord.ofStep` builds such a record. The relation is local to the call and does
not bound the cycle. `KeccakRecordsHold` adds the trace bound, the partition and the RAM size.
`crates/binary-jolt-arith/src/records.rs::KeccakRecord::from_cycle`, `KeccakRecord::from_cycle`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs::KeccakPortRecord::place` -/
structure KeccakPortRecord.Matches (window : Window K) (call : Keccak.Call) (cycle : ℕ)
    (regs : Reg → Word) (mem : Mem) (record : KeccakPortRecord) : Prop where
  /-- The flags select the call's flavour inside the call's partition. -/
  flavour : record.flavour? (keccakSponge call) = some call
  /-- The cycle pointer names the call's cycle. -/
  cycle_eq : record.cycle = cycle
  /-- Port `port` starts at RAM word `bases[port]`. -/
  bases : ∀ (port : Fin 3) (h : port.val < call.ports.length),
    regs call.ports[port.val].base = wordAddress window.lowestAddress record.bases[port]
  /-- Every word of port `port` is a RAM word. -/
  inRam : ∀ (port : Fin 3) (h : port.val < call.ports.length),
    record.bases[port] + call.ports[port.val].words ≤ K
  /-- A port that the call does not use has base zero. -/
  unused : ∀ port : Fin 3, call.ports.length ≤ port.val → record.bases[port] = 0
  /-- The checkpoint is the permutation input after twelve rounds. -/
  checkpoint : record.s12 = keccakCheckpoint (call.input regs mem)
  /-- The increments are old word XOR new word on the written port, and zero elsewhere. -/
  increment : record.increment = keccakIncrement call regs mem

/-! ## The records of a partition in a trace -/

/-- **One Keccak call of a trace**: the call, with the registers and memory before it. A trace
gives one of these at each cycle that runs an Xkeccak instruction.
`crates/binary-jolt-isa/src/ports.rs::PortCycle` -/
structure KeccakCallState where
  /-- The Xkeccak instruction of the cycle. -/
  call : Keccak.Call
  /-- The registers before the cycle. -/
  regs : Reg → Word
  /-- The memory before the cycle, by byte address. -/
  mem : Mem

/-- **The placement relation of one partition's records.** Every record names a cycle of the
trace. That cycle runs a call of the partition, and the record matches the call.

How to read it: `callAt j` is the Keccak call at cycle `j` of a trace of `T` cycles, or `none`.
`sponge` names the partition. RAM has `2 ^ ramBits` words, the size that the RAM layout fixes.

Why each part is there. The bound `r.cycle < T` is the cycle pointer check: the pointer of a
record names a row of the trace. The partition condition is the flag order of the partition's
table. A RAM of `2 ^ ramBits` words is the layout check: the base pointers have the RAM
layout's address bits. The relation does not say that each Keccak cycle has a record, nor that
the records are in cycle order. The advice coverage equation counts the records.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs::KeccakPortRecord::place`,
`KeccakPortRecord::place`, `keccak_port/record.rs::KeccakPortShape::check_layout`,
`KeccakPortShape::check_layout`,
`crates/binary-jolt-arith/src/family/pointer.rs::Pointer::check` -/
def KeccakRecordsHold {T : ℕ} (ramBits : ℕ) (window : Window (2 ^ ramBits)) (sponge : Bool)
    (callAt : Fin T → Option KeccakCallState) (records : List KeccakPortRecord) : Prop :=
  ∀ r ∈ records, ∃ inTrace : r.cycle < T, ∃ st : KeccakCallState,
    callAt ⟨r.cycle, inTrace⟩ = some st ∧ keccakSponge st.call = sponge ∧
      r.Matches window st.call r.cycle st.regs st.mem

/-- **The honest records of one partition**, in cycle order. Each cycle of the trace that runs a
call of partition `sponge` gives the honest record of that call. The trace has `T` cycles and
RAM has `2 ^ ramBits` words, as in `KeccakRecordsHold`. Rust pads the table with inactive
records, which carry no ports, so this list leaves them out.
`keccak_port/record.rs::KeccakPortShape::records` -/
def honestKeccakRecords {T : ℕ} (ramBits : ℕ) (window : Window (2 ^ ramBits)) (sponge : Bool)
    (callAt : Fin T → Option KeccakCallState) : List KeccakPortRecord :=
  (List.finRange T).filterMap fun j => (callAt j).bind fun st =>
    if keccakSponge st.call = sponge then
      some (KeccakPortRecord.ofStep window st.call j st.regs st.mem)
    else none

end BinaryJoltQed.Piop.Ports
