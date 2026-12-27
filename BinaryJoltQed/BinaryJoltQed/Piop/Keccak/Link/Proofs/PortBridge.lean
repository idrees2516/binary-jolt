import BinaryJoltQed.Piop.Keccak.Link.Proofs.Sources
import BinaryJoltQed.Piop.Ports.VirtualRead

/-!
# The Keccak RAM gathers and the port check

The port check reads each port family's committed records through `readSum` and `afterSum`.
This module states how the Keccak RAM gathers feed those sums. A Keccak record becomes a
committed record through `CommittedRecord.ofPort`: one access per port its flavour uses. The
Keccak RAM weights become lane weights by record, port, lane and bit: offset
`port * writerWords + lane` names the lane.

The word each access reads is the word the honest sources name, port by port and lane by lane.
`ofPort_keccak_readBefore` and `ofPort_keccak_readAfter` prove this. The statement that the
honest pairings of each endpoint equal the port sums is `GathersFeedPorts`. It is stated here.
`Piop/Keccak/Link/Proofs/GathersFeedPorts.lean` proves it as `gathersFeedPorts`.

A record with both flavour flags set has no flavour here, so it makes no access. Rust excludes
such a record. Each flag is one cell of the committed bit sheet, so it is a bit. The Keccak
record link's `GroupFlags` member is a zero-check of `eq · prefix · Fl_1 · Fl_0` over the record
cube with claimed sum zero. It forces `Fl_0 · Fl_1 = 0` on every record, up to its soundness
error. Without it, Rust's members would add both flavours' terms in characteristic 2.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:266-269`,
`KeccakPortShape::members`;
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortLinkDraw::input_terms`,
`:66`

## Main definitions

* `cornerCommitted`: the committed records of a corner's live records.
* `endpointLaneWeights`: an endpoint's weights on one corner, by record, port, lane and bit.
* `InactiveZero`: a live record without a flavour has zero increments.
* `GathersFeedPorts`: the honest pairings equal `readSum` and `afterSum`.

## Main statements

* `ofPort_keccak_accesses`, `ofPort_keccak_getElem`: the accesses of an active record.
* `ofPort_keccak_readBefore`, `ofPort_keccak_readAfter`: the words of the indexed port of the
  record's flavour agree with the sources, for lanes below that port's width.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape Partition)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)
open Router.Slots.Virtual (RamSide RamSources liveWeight)
open Rv64i (Word)
open Ports (PortAccess PortRecord KeccakPortRecord Ram callAccesses laneIncrement keccakFlavour)
open Ports.Epoch1 (CommittedRecord LaneWeights readSum afterSum)

variable {bundle : Interactive.OracleBundle}

/-- Every Keccak flavour has at most three ports. -/
theorem call_ports_length_le (call : Ext.Keccak.Call) : call.ports.length ≤ 3 := by
  cases call <;> decide

/-- A record with a flavour has one of the partition's two flavours. -/
theorem flavour?_eq_some {sponge : Bool} {record : KeccakPortRecord} {call : Ext.Keccak.Call}
    (h : record.flavour? sponge = some call) : ∃ f, call = keccakFlavour sponge f := by
  unfold KeccakPortRecord.flavour? at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩

/-- **A flavour's port writes exactly when it is the partition's written port.** -/
theorem flavour_writes_iff (p : Partition) (f : Fin 2) :
    ∀ i (h : i < (keccakFlavour (partitionSponge p) f).ports.length),
      ((keccakFlavour (partitionSponge p) f).ports[i].direction.writes = true ↔
        i = writerIndex p) := by
  cases p <;> revert f <;> decide

/-- `callAccesses` has one access per port. -/
theorem callAccesses_length {m n : ℕ} (ports : List Ext.Port) (bases : Vector ℕ m)
    (increment : Vector Word n) : (callAccesses ports bases increment).length = ports.length := by
  simp [callAccesses]

/-- **Access `i` of `callAccesses`**: port `i`'s base, words and direction, with the increment
masked by the direction and the width. -/
theorem callAccesses_getElem {m n : ℕ} (ports : List Ext.Port) (bases : Vector ℕ m)
    (increment : Vector Word n) (i : ℕ) (h : i < (callAccesses ports bases increment).length) :
    (callAccesses ports bases increment)[i] =
      { base := bases.toArray.getD i 0
        words := (ports[i]'(by simpa [callAccesses_length] using h)).words
        direction := (ports[i]'(by simpa [callAccesses_length] using h)).direction
        increment := laneIncrement (ports[i]'(by simpa [callAccesses_length] using h)).direction
          (ports[i]'(by simpa [callAccesses_length] using h)).words increment } := by
  simp [callAccesses]

/-- **The accesses of an active Keccak record**: `PortRecord.accesses` of its flavour's ports. -/
theorem ofPort_keccak_accesses (p : Partition) (record : KeccakPortRecord)
    (call : Ext.Keccak.Call) (hcall : record.flavour? (partitionSponge p) = some call) :
    (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses =
      callAccesses call.ports record.bases record.increment := by
  simp only [CommittedRecord.ofPort, PortRecord.accesses, hcall]

/-- An inactive Keccak record has no access. -/
theorem ofPort_keccak_accesses_of_none (p : Partition) (record : KeccakPortRecord)
    (hcall : record.flavour? (partitionSponge p) = none) :
    (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses = [] := by
  simp only [CommittedRecord.ofPort, PortRecord.accesses, hcall]

/-- An active record has one access per port of its flavour. -/
theorem ofPort_keccak_length (p : Partition) (record : KeccakPortRecord)
    (call : Ext.Keccak.Call) (hcall : record.flavour? (partitionSponge p) = some call) :
    (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses.length =
      call.ports.length := by
  rw [ofPort_keccak_accesses p record call hcall, callAccesses_length]

/-- **Access `i` of an active record** is `callAccesses` at port `i` of its flavour. -/
theorem ofPort_keccak_getElem (p : Partition) (record : KeccakPortRecord)
    (call : Ext.Keccak.Call) (hcall : record.flavour? (partitionSponge p) = some call) (i : ℕ)
    (h : i < (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses.length) :
    (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses[i] =
      (callAccesses call.ports record.bases record.increment)[i]'(by
        rwa [← ofPort_keccak_accesses p record call hcall]) :=
  List.getElem_of_eq (ofPort_keccak_accesses p record call hcall) h

/-- Access `i` of an active record has the words of port `i` of its flavour. -/
theorem ofPort_keccak_words (p : Partition) (record : KeccakPortRecord)
    (call : Ext.Keccak.Call) (hcall : record.flavour? (partitionSponge p) = some call) (i : ℕ)
    (h : i < (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses.length) :
    ((CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses[i]).words =
      (call.ports[i]'(by rwa [← ofPort_keccak_length p record call hcall])).words := by
  rw [ofPort_keccak_getElem p record call hcall i h, callAccesses_getElem]

/-- The committed records of corner `c`'s live records, in record order. -/
def cornerCommitted (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord)
    (c : Fin keccak.partitions.length) : List CommittedRecord :=
  List.ofFn fun r : Fin (tables c).live =>
    CommittedRecord.ofPort (.keccak (partitionSponge (cornerPartition keccak c)) (records c r))

/-- **An endpoint's weights on corner `c`, by record, port, lane and bit.** It adds every weight
of corner `c` at offset `port * writerWords + lane`, cut to the live records.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:185`, `register_port_gathers_with` -/
def endpointLaneWeights (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (e : Endpoint) : LaneWeights F128 := fun r port lane z =>
  ((e.weights.filter fun w => w.provider = c.val ∧
      w.offset = weightOffset (writerWords (cornerPartition keccak c)) port lane).map
    fun w => liveWeight w.table w.weight r z).sum

/-- **A live record without a flavour has zero increments.** Rust never puts such a record in
the live prefix: `place` rejects a record without a flavour. Only the padding is inactive, and the
dead padding record has zero increments. The honest increment table reads the increments of every
live record, so the bridge needs this.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs:51`, `KeccakPortRecord::place`,
`crates/binary-jolt-arith/src/records.rs:95`, `KeccakRecord::DEAD` -/
def InactiveZero (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord) : Prop :=
  ∀ c, ∀ n < (tables c).live,
    (records c n).flavour? (partitionSponge (cornerPartition keccak c)) = none →
      (records c n).increment = Vector.replicate 25 0

/-- **The Keccak RAM gathers feed the port check.** Take the honest sources of any records and
RAM history. Then each endpoint's pairings with the honest sources equal the port sums of the
corners' committed records under the endpoint's lane weights. A pre-state endpoint gives
`readSum`, a post-state endpoint gives `afterSum`.

Why each premise: `fits` keeps the live records inside the table, where a pairing reads them.
`inactive` is `InactiveZero`: the honest increment table reads every live record's increments,
and the port sums read none of an inactive record. The word-level agreement is
`ofPort_keccak_readBefore` and `ofPort_keccak_readAfter`.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:185`, `register_port_gathers_with` -/
def GathersFeedPorts (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord) (ramAt : ℕ → Ram)
    (data : bundle.Data) (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak)
    (r : RamOpenings keccak) : Prop :=
  (∀ c, (tables c).live ≤ 2 ^ (tables c).logRecords) →
  InactiveZero keccak tables records →
  ∀ e ∈ ramEndpoints keccak tables low outputs r,
    (e.weights.map (weightPairing (honestSources keccak records ramAt) data e.side)).sum =
      ∑ c, (if e.side = .pre then readSum else afterSum) ramAt
        (cornerCommitted keccak tables records c) (endpointLaneWeights keccak c e)

/-- The increment word of a record is its increment vector read with default zero. -/
theorem incrementWord_eq_getD (record : KeccakPortRecord) (lane : ℕ) :
    incrementWord record lane = record.increment.toArray.getD lane 0 := by
  unfold incrementWord
  split_ifs with h <;> simp [Array.getD, h]

/-- **An access reads the word the sources name.** Access `i` of an active record reads, before
the record's cycle, the word that the old source holds at port `i` and lane `lane`. -/
theorem ofPort_keccak_readBefore (p : Partition) (record : KeccakPortRecord)
    (ramAt : ℕ → Ram) (call : Ext.Keccak.Call)
    (hcall : record.flavour? (partitionSponge p) = some call) (i : ℕ)
    (h : i < (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses.length)
    (lane : ℕ) :
    ((CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses[i]).readBefore
        ramAt record.cycle lane =
      portWordAt p record (ramAt record.cycle) i lane := by
  have hi : i < call.ports.length := by rwa [← ofPort_keccak_length p record call hcall]
  have h3 : i < 3 := hi.trans_le (call_ports_length_le call)
  rw [ofPort_keccak_getElem p record call hcall i h, callAccesses_getElem]
  simp [PortAccess.readBefore, portWordAt, portWord, hcall, hi, h3, Array.getD]

/-- **An access's output word is the old word XOR its own increment.** For a lane below the
width of port `i`, access `i` of an active record sees the old word XOR the record's increment
on the written port, and the old word elsewhere. -/
theorem ofPort_keccak_readAfter (p : Partition) (record : KeccakPortRecord)
    (ramAt : ℕ → Ram) (call : Ext.Keccak.Call)
    (hcall : record.flavour? (partitionSponge p) = some call) (i : ℕ)
    (h : i < (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses.length)
    (lane : ℕ)
    (hlane : lane < (call.ports[i]'(by rwa [← ofPort_keccak_length p record call hcall])).words) :
    ((CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses[i]).readAfter
        ramAt record.cycle lane =
      portWordAt p record (ramAt record.cycle) i lane ^^^
        if i = writerIndex p then incrementWord record lane else 0 := by
  rw [PortAccess.readAfter, ofPort_keccak_readBefore p record ramAt call hcall i h lane]
  congr 1
  have hi : i < call.ports.length := by rwa [← ofPort_keccak_length p record call hcall]
  obtain ⟨f, rfl⟩ := flavour?_eq_some hcall
  have hw := flavour_writes_iff p f i hi
  rw [ofPort_keccak_getElem p record _ hcall i h, callAccesses_getElem]
  simp only [laneIncrement, hlane, and_true, incrementWord_eq_getD]
  by_cases hwi : i = writerIndex p
  · have hwr := hw.2 hwi
    subst hwi
    simp [hwr]
  · simp [hwi, mt hw.1 hwi]

end BinaryJoltQed.Piop.Keccak.Link
