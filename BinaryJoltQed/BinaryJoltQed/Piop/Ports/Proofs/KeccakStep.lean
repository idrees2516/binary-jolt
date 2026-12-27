import BinaryJoltQed.Piop.Ports.Defs.KeccakStep
import BinaryJoltQed.Piop.Ports.Proofs.Records
import BinaryJoltQed.Ext.Keccak.Proofs.Step
import BinaryJoltQed.Ext.Keccak.Proofs.Permutation

/-!
# A matching Keccak record fixes the RAM write of its call

The honest record of a call matches the call. A record that matches a call fixes what the call
writes to RAM. Each RAM word changes by the record's addressed increment, as the port identities
add it. The new words of the written port are also the last twelve rounds applied to the
checkpoint.

## Main results

* `wordAddress_wordAddress`, `wordAddress_inj`, `ramWordIndex_wordAddress`:
  byte addresses of RAM words inside the window.
* `keccakPort_words_pos`: every port of a Keccak call has a word.
* `keccakCheckpoint_zero`: the inactive record holds the checkpoint of the zero input.
* `KeccakPortRecord.flavour?_eq_some_iff`: the flags select a call exactly when they are its flags.
* `keccak_step_isSome_of_portsInWindow`: a call whose ports lie in RAM has a step.
* `KeccakPortRecord.ofStep_matches`: the honest record matches its call.
* `KeccakPortRecord.Matches.portsInWindow`, `KeccakPortRecord.Matches.inRam_record`: a matching
  record places every port in RAM.
* `KeccakPortRecord.Matches.ram_portWord`: a port word of the call is a RAM word at the record's base.
* `KeccakPortRecord.Matches.writtenLane`, `KeccakPortRecord.Matches.writtenLane_complete`: the new
  words of the written port.
* `KeccakPortRecord.Matches.ram_step`: the RAM after the call is the RAM before it with the
  record's addressed increments added.
* `KeccakPortRecord.Matches.unique`: one call has only one matching record.
* `honestKeccakRecords_hold`: the honest records of a partition satisfy its placement relation.
-/

namespace BinaryJoltQed.Piop.Ports

open BinaryJoltQed.Ext
open Rv64i (Reg Word Window)

variable {K : ℕ}

/-! ## Word addresses inside the RAM window -/

/-- **Word `j` after word `i` of a run is word `i + j` of the run.** Addresses add modulo `2^64`,
so no bound is needed. This fact is Lean only. -/
theorem wordAddress_wordAddress (base : Word) (i j : ℕ) :
    wordAddress (wordAddress base i) j = wordAddress base (i + j) := by
  simp only [wordAddress, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

/-- **Two RAM words with the same address are the same word.** The premises keep both words
inside the window, where addresses do not wrap. This fact is Lean only. -/
theorem wordAddress_inj (window : Window K) {i j : ℕ} (hi : i < K) (hj : j < K)
    (h : wordAddress window.lowestAddress i = wordAddress window.lowestAddress j) : i = j := by
  have := congrArg BitVec.toNat h
  rw [toNat_windowWord window hi, toNat_windowWord window hj] at this
  omega

/-- **The RAM word index of the address of RAM word `k` is `k`.** The premise `k < K` keeps the
word inside the window. So the honest record's bases name the ports' first RAM words.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs::KeccakPortRecord::place` -/
theorem ramWordIndex_wordAddress (window : Window K) {k : ℕ} (hk : k < K) :
    ramWordIndex window (wordAddress window.lowestAddress k) = k := by
  have fits := window.fits
  rw [ramWordIndex, wordAddress, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## The ports of a Keccak call -/

/-- A Keccak call has at most three ports. -/
private theorem ports_length_le (call : Keccak.Call) : call.ports.length ≤ 3 := by
  cases call <;> decide

/-- **Every port of a Keccak call has at least one word.** So a port that fits in RAM starts at a
RAM word. This fact is Lean only. -/
theorem keccakPort_words_pos {call : Keccak.Call} {port : Port} (h : port ∈ call.ports) :
    0 < port.words := by
  cases call <;> simp only [Keccak.Call.ports, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl <;> decide

/-- The position of the written port in the port list of a call. -/
private def writtenIndex : Keccak.Call → Fin 3
  | .keccakF | .keccakFXor => 0
  | .sha3_256_64 | .keccak256_64 => 2

/-- The written port sits at its position in the port list. -/
private theorem ports_writtenIndex (call : Keccak.Call) :
    ∃ h : (writtenIndex call).val < call.ports.length,
      call.ports[(writtenIndex call).val] = keccakWrittenPort call := by
  cases call <;> exact ⟨by decide, rfl⟩

/-- The written port is a port of the call. -/
private theorem writtenPort_mem (call : Keccak.Call) : keccakWrittenPort call ∈ call.ports := by
  obtain ⟨h, he⟩ := ports_writtenIndex call
  exact he ▸ List.getElem_mem h

/-- The written port is the only port of a call that writes. -/
private theorem eq_writtenPort {call : Keccak.Call} {port : Port} (h : port ∈ call.ports)
    (hw : port.direction.writes = true) : port = keccakWrittenPort call := by
  cases call <;> simp only [Keccak.Call.ports, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl <;> first | rfl | cases hw

/-- The written port has at most 25 words, starts at slot zero and writes. -/
private theorem writtenPort_facts (call : Keccak.Call) :
    (keccakWrittenPort call).words ≤ 25 ∧ (keccakWrittenPort call).firstSlot = 0 ∧
      (keccakWrittenPort call).direction.writes = true := by
  cases call <;> decide

/-- Reading a vector's array inside its bounds gives the vector's entry. -/
private theorem getD_toArray {α : Type} {n : ℕ} (v : Vector α n) {i : ℕ} (hi : i < n) (d : α) :
    v.toArray.getD i d = v[i] := by
  simp [hi]

/-- The flags of a call, written out. -/
private theorem keccakFlags_eq (call : Keccak.Call) :
    keccakFlags call = #v[decide ((0 : Fin 2) = keccakFlag call),
      decide ((1 : Fin 2) = keccakFlag call)] := by
  ext i hi
  interval_cases i <;> simp [keccakFlags]

/-- The lanes of a computed checkpoint are the state after the first twelve rounds. -/
private theorem checkpointLanes_keccakCheckpoint (input : Keccak.State) :
    checkpointLanes (keccakCheckpoint input) =
      Keccak.State.ofLanes (Keccak.firstHalf input.toLanes) := by
  ext i hi
  simp [checkpointLanes, keccakCheckpoint]

/-- The addressed increment of an active Keccak record comes from its written port alone. -/
private theorem writeAt_keccak {record : KeccakPortRecord} {call : Keccak.Call}
    (h : record.flavour? (keccakSponge call) = some call) (k : ℕ) :
    (PortRecord.keccak (keccakSponge call) record).writeAt k =
      if record.bases[writtenIndex call] ≤ k ∧
          k < record.bases[writtenIndex call] + (keccakWrittenPort call).words then
        record.increment.toArray.getD (k - record.bases[writtenIndex call]) 0
      else 0 := by
  simp only [PortRecord.writeAt, PortRecord.accesses, h]
  cases call <;>
    simp [callAccesses, Keccak.Call.ports, List.zipIdx, PortAccess.writeAt, laneIncrement,
      Direction.writes, keccakWrittenPort, writtenIndex] <;>
    split_ifs <;> first | rfl | omega

/-- After a step, a lane of the written port holds the matching lane of the permuted input. -/
private theorem writtenLane_output {call : Keccak.Call} {regs : Reg → Word} {mem mem' : Mem}
    (hstep : Keccak.step call regs mem = some mem') {lane : ℕ}
    (hlane : lane < (keccakWrittenPort call).words) :
    mem' (wordAddress (regs (keccakWrittenPort call).base) lane) =
      (Keccak.permute (call.input regs mem))[lane]'
        (Nat.lt_of_lt_of_le hlane (writtenPort_facts call).1) := by
  have hl : lane < 25 := Nat.lt_of_lt_of_le hlane (writtenPort_facts call).1
  have hout := Keccak.step_output hstep (writtenPort_mem call) (writtenPort_facts call).2.2 hlane
  rw [(writtenPort_facts call).2.1, Nat.zero_add] at hout
  simpa [hl] using hout

/-- A used port of a matching record starts inside RAM. -/
private theorem KeccakPortRecord.Matches.base_lt {window : Window K} {call : Keccak.Call}
    {cycle : ℕ} {regs : Reg → Word} {mem : Mem} {record : KeccakPortRecord}
    (h : record.Matches window call cycle regs mem) (port : Fin 3)
    (hport : port.val < call.ports.length) : record.bases[port] < K := by
  have hfit := h.inRam port hport
  have hpos := keccakPort_words_pos (List.getElem_mem hport)
  omega

/-! ## The honest record and the relation -/

/-- **The inactive record holds the checkpoint of the zero input.** Rust pads a Keccak table with
this record.
`crates/binary-jolt-arith/src/records.rs::KeccakRecord::DEAD` -/
theorem keccakCheckpoint_zero : keccakCheckpoint (Vector.replicate 25 0) = deadCheckpoint := by
  have h : Keccak.State.toLanes (Vector.replicate 25 0) = Array.replicate 25 0 := by
    unfold Keccak.State.toLanes
    rw [Vector.toArray_replicate, Array.map_replicate]
    rfl
  unfold keccakCheckpoint deadCheckpoint
  rw [h]

/-- **The flags select a call exactly when they are the call's flags.** Read it as: the record
belongs to the call's partition with the call's flavour if and only if `flags = keccakFlags call`.
`crates/binary-jolt-arith/src/records.rs::KeccakRecord::flavour` -/
theorem KeccakPortRecord.flavour?_eq_some_iff {record : KeccakPortRecord} {call : Keccak.Call} :
    record.flavour? (keccakSponge call) = some call ↔ record.flags = keccakFlags call := by
  obtain ⟨s12, flags, cycle, bases, increment⟩ := record
  have hf : flags = #v[flags[0], flags[1]] := by
    ext i hi
    interval_cases i <;> rfl
  simp only [KeccakPortRecord.flavour?, keccakFlags_eq]
  rw [hf]
  generalize flags[0] = a
  generalize flags[1] = b
  cases a <;> cases b <;> cases call <;> simp +decide [keccakFlavour, keccakSponge]

/-- **A call whose ports lie in RAM has a step.** The window starts on a word boundary and ends
at or below `2^64`, so every port is addressable.
`crates/binary-jolt-tracer/src/source_trace/memory_call.rs::InstructionTable::check_port` -/
theorem keccak_step_isSome_of_portsInWindow {window : Window K} {call : Keccak.Call}
    {regs : Reg → Word} (h : PortsInWindow window regs call.ports) (mem : Mem) :
    (Keccak.step call regs mem).isSome :=
  Keccak.step_isSome_iff.mpr h.addressable

/-- **The honest record matches its call.** The premise says every port of the call lies in RAM.
The tracer checks this before it records the call, and the prover checks it again when it places
the record.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs::KeccakPortRecord::place` -/
theorem KeccakPortRecord.ofStep_matches {window : Window K} {call : Keccak.Call} (cycle : ℕ)
    {regs : Reg → Word} (mem : Mem) (h : PortsInWindow window regs call.ports) :
    (KeccakPortRecord.ofStep window call cycle regs mem).Matches window call cycle regs mem := by
  have base (port : Fin 3) (hport : port.val < call.ports.length) :
      ∃ k, k + call.ports[port.val].words ≤ K ∧
        (KeccakPortRecord.ofStep window call cycle regs mem).bases[port] = k ∧
        regs call.ports[port.val].base = wordAddress window.lowestAddress k := by
    obtain ⟨k, hk, hbase⟩ := (h _ (List.getElem_mem hport)).exists_index
    have hpos := keccakPort_words_pos (List.getElem_mem hport)
    refine ⟨k, hk, ?_, hbase⟩
    simp only [KeccakPortRecord.ofStep, Fin.getElem_fin, Vector.getElem_ofFn, hport,
      ↓reduceDIte]
    rw [hbase]
    exact ramWordIndex_wordAddress window (by omega)
  refine ⟨flavour?_eq_some_iff.mpr rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · intro port hport
    obtain ⟨k, -, hk, hb⟩ := base port hport
    rw [hk, hb]
  · intro port hport
    obtain ⟨k, hle, hk, -⟩ := base port hport
    rw [hk]
    exact hle
  · intro port hport
    simp only [KeccakPortRecord.ofStep, Fin.getElem_fin, Vector.getElem_ofFn,
      Nat.not_lt.mpr hport, ↓reduceDIte]

namespace KeccakPortRecord.Matches

variable {window : Window K} {call : Keccak.Call} {cycle : ℕ} {regs : Reg → Word}
  {mem mem' : Mem} {record : KeccakPortRecord}

/-- **A matching record places every port of the call in RAM.** So the call has a step, by
`keccak_step_isSome_of_portsInWindow`.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs::KeccakPortRecord::place` -/
theorem portsInWindow (h : record.Matches window call cycle regs mem) :
    PortsInWindow window regs call.ports := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hi3 : i < 3 := Nat.lt_of_lt_of_le hi (ports_length_le call)
  exact PortInWindow.of_index (h.inRam ⟨i, hi3⟩ hi) (keccakPort_words_pos hp)
    (h.bases ⟨i, hi3⟩ hi)

/-- **A matching record passes the verifier's RAM bound.** Every port of the record ends at or
before the last of the `K` RAM words.
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::plan_bounds` -/
theorem inRam_record (h : record.Matches window call cycle regs mem) :
    (PortRecord.keccak (keccakSponge call) record).InRam K := by
  intro access hmem
  simp only [PortRecord.accesses, h.flavour, callAccesses, List.mem_map] at hmem
  obtain ⟨⟨port, index⟩, hz, rfl⟩ := hmem
  obtain ⟨hi, hp⟩ := List.mem_zipIdx' hz
  have hi3 : index < 3 := Nat.lt_of_lt_of_le hi (ports_length_le call)
  have hfit := h.inRam ⟨index, hi3⟩ hi
  unfold PortAccess.InRam
  right
  simp only [hp, getD_toArray _ hi3]
  exact hfit

/-- **A port word of the call is the RAM word at the record's base.** Lane `lane` of port `port`
is RAM word `bases[port] + lane`. The RAM views of the record therefore read the words the call
reads.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::register_port_gathers` -/
theorem ram_portWord (h : record.Matches window call cycle regs mem) (port : Fin 3)
    (hport : port.val < call.ports.length) (lane : ℕ) :
    Ram.ofMem window mem (record.bases[port] + lane) =
      mem (wordAddress (regs call.ports[port.val].base) lane) := by
  rw [h.bases port hport, wordAddress_wordAddress]
  rfl

/-- **The new words of the written port are old word XOR increment.** `mem` and `mem'` are memory
before and after the call. The premise `lane < words` keeps the lane inside the written port.
`crates/binary-jolt-arith/src/records.rs::KeccakRecord::from_ports_with_output` -/
theorem writtenLane (h : record.Matches window call cycle regs mem)
    (hstep : Keccak.step call regs mem = some mem') {lane : ℕ}
    (hlane : lane < (keccakWrittenPort call).words) :
    mem' (wordAddress (regs (keccakWrittenPort call).base) lane) =
      mem (wordAddress (regs (keccakWrittenPort call).base) lane) ^^^
        record.increment[lane]'(by cases call <;> simp_all [keccakWrittenPort] <;> omega) := by
  have hl : lane < 25 := Nat.lt_of_lt_of_le hlane (writtenPort_facts call).1
  rw [writtenLane_output hstep hlane]
  simp only [h.increment, keccakIncrement, Vector.getElem_ofFn, Fin.getElem_fin, hlane,
    ↓reduceIte]
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- **The new words of the written port complete the checkpoint.** Lane `lane` of the written
port after the call is lane `lane` of the last twelve rounds applied to the checkpoint. The GKR
reduction proves this relation between the checkpoint and the output lanes.
`crates/binary-jolt-arith/src/records.rs::KeccakRecord::complete` -/
theorem writtenLane_complete (h : record.Matches window call cycle regs mem)
    (hstep : Keccak.step call regs mem = some mem') {lane : ℕ}
    (hlane : lane < (keccakWrittenPort call).words) :
    mem' (wordAddress (regs (keccakWrittenPort call).base) lane) =
      (Keccak.State.ofLanes (Keccak.secondHalf (checkpointLanes record.s12).toLanes))[lane]'
        (by cases call <;> simp_all [keccakWrittenPort] <;> omega) := by
  rw [writtenLane_output hstep hlane]
  simp only [Keccak.permute_eq_halves, h.checkpoint, checkpointLanes_keccakCheckpoint]

/-- **A matching record fixes the RAM write of its call.** RAM word `k` after the call is RAM word
`k` before it, XOR the record's addressed increment at `k`. This is how the RAM history of the
port identities adds a port write. `mem` and `mem'` are memory before and after the call. The
premise `k < K` keeps `k` inside RAM.
`claims/val_evaluation.rs::RamValEvaluationSymbolic::with_port_writes` -/
theorem ram_step (h : record.Matches window call cycle regs mem)
    (hstep : Keccak.step call regs mem = some mem') {k : ℕ} (hk : k < K) :
    Ram.ofMem window mem' k =
      Ram.ofMem window mem k ^^^ (PortRecord.keccak (keccakSponge call) record).writeAt k := by
  obtain ⟨hidx, hport⟩ := ports_writtenIndex call
  obtain ⟨b, hb⟩ : ∃ b, record.bases[writtenIndex call] = b := ⟨_, rfl⟩
  have hbase : regs (keccakWrittenPort call).base = wordAddress window.lowestAddress b := by
    rw [← hb, ← hport]
    exact h.bases _ hidx
  have hfit : b + (keccakWrittenPort call).words ≤ K := by
    rw [← hb, ← hport]
    exact h.inRam _ hidx
  rw [writeAt_keccak h.flavour, hb]
  split_ifs with hin
  · have hlane : k - b < (keccakWrittenPort call).words := by omega
    have hl : k - b < 25 := Nat.lt_of_lt_of_le hlane (writtenPort_facts call).1
    have haddr : wordAddress window.lowestAddress k =
        wordAddress (regs (keccakWrittenPort call).base) (k - b) := by
      rw [hbase, wordAddress_wordAddress, Nat.add_sub_cancel' hin.1]
    simp only [Ram.ofMem, haddr]
    rw [h.writtenLane hstep hlane, getD_toArray _ hl]
  · have hzero : ∀ x : Word, x ^^^ 0 = x := fun _ => BitVec.xor_zero
    simp only [Ram.ofMem, hzero]
    refine Keccak.step_frame hstep fun p hp hw hcov => ?_
    obtain rfl := eq_writtenPort hp hw
    obtain ⟨i, hi, hai⟩ := hcov
    rw [hbase, wordAddress_wordAddress] at hai
    have := wordAddress_inj window hk (by omega) hai
    omega

/-- **One call has only one matching record.** Two records that match the same call are equal.
`crates/binary-jolt-arith/src/records.rs::KeccakRecord::from_cycle` -/
theorem unique {other : KeccakPortRecord} (h : record.Matches window call cycle regs mem)
    (h' : other.Matches window call cycle regs mem) : record = other := by
  obtain ⟨s12, flags, cyc, bases, inc⟩ := record
  obtain ⟨s12', flags', cyc', bases', inc'⟩ := other
  have hflags := flavour?_eq_some_iff.mp h.flavour
  have hflags' := flavour?_eq_some_iff.mp h'.flavour
  simp only [KeccakPortRecord.mk.injEq]
  refine ⟨h.checkpoint.trans h'.checkpoint.symm, hflags.trans hflags'.symm,
    h.cycle_eq.trans h'.cycle_eq.symm, ?_, h.increment.trans h'.increment.symm⟩
  ext i hi
  by_cases hport : i < call.ports.length
  · exact wordAddress_inj window (h.base_lt ⟨i, hi⟩ hport) (h'.base_lt ⟨i, hi⟩ hport)
      ((h.bases ⟨i, hi⟩ hport).symm.trans (h'.bases ⟨i, hi⟩ hport))
  · exact (h.unused ⟨i, hi⟩ (Nat.le_of_not_lt hport)).trans
      (h'.unused ⟨i, hi⟩ (Nat.le_of_not_lt hport)).symm

end KeccakPortRecord.Matches

/-- **The honest records of a partition satisfy its placement relation.** The premise says every
Keccak call of the trace has its ports in RAM. The tracer checks this before it records a call.
`keccak_port/record.rs::KeccakPortShape::records` -/
theorem honestKeccakRecords_hold {T : ℕ} (ramBits : ℕ) (window : Window (2 ^ ramBits))
    (sponge : Bool) (callAt : Fin T → Option KeccakCallState)
    (h : ∀ j st, callAt j = some st → PortsInWindow window st.regs st.call.ports) :
    KeccakRecordsHold ramBits window sponge callAt
      (honestKeccakRecords ramBits window sponge callAt) := by
  intro r hr
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hr
  cases hc : callAt j with
  | none =>
    rw [hc] at hj
    simp [Option.bind] at hj
  | some st =>
    rw [hc] at hj
    simp only [Option.bind] at hj
    split_ifs at hj with hs
    obtain rfl := Option.some.inj hj
    exact ⟨j.isLt, st, hc, hs, KeccakPortRecord.ofStep_matches _ _ (h j st hc)⟩

end BinaryJoltQed.Piop.Ports
