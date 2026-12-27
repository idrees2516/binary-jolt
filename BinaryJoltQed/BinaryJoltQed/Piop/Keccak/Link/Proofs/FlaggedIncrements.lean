import BinaryJoltQed.Piop.Keccak.Link.Proofs.GathersFeedPorts

/-!
# The Keccak gathers feed the port sums without the inactive-zero premise

`gathersFeedPorts` assumes `InactiveZero`: a live record without a flavour has zero increments.
The masked port sums do not force this. Each write term of a port member is a flavour selector
times an increment word. A record with both flags clear adds nothing to these sums, whatever its
increment. A prover may commit such a record with any increment, and those sums still balance.
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs:183`,
`PortFamily::plan_write`;
`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs:447-454`, `Builder::selector`

Two readings of the increment differ on such a record. A commitment opening of the increment
column returns the raw committed word, with no flag factor.
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs:575`,
`PortFamily::word_reads`
A port member's Boolean summand instead multiplies the increment by a flavour flag. So the port
sums read the masked increment: the committed increment where a flavour is active, and zero
elsewhere. This module is about the port sums, so it uses the masked increment. It says nothing
about the raw openings.

Lean's `flavour?` gives no flavour to a record with both flags set. Rust's two flag selectors
would both read such a record. The masked identity alone does not rule this case out. The
`GroupFlags` port member does: it forces the product of the two flags to zero on every record,
up to that member's soundness error. Only with that result do the Lean records match the
verified flags.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:266-269`,
`KeccakPortShape::members` (`RecordRelation::GroupFlags`)

This module masks the increments of the inactive records. The masked records satisfy
`InactiveZero` and have the same committed port records. So the gathers paired with the masked
records' sources equal the port sums of the original records, for every record list.

## Main definitions

* `maskInactive`: a record with its increments cleared when no flavour is active.
* `maskedRecords`: every record of every corner, masked.

## Main statements

* `inactiveZero_maskedRecords`: the masked records satisfy `InactiveZero`.
* `cornerCommitted_maskedRecords`: masking leaves the committed port records unchanged.
* `gathersFeedPorts_masked`: the gathers with masked sources equal the port sums, with no
  premise on the increments.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape Partition)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)
open Ports (KeccakPortRecord PortRecord Ram)
open Ports.Epoch1 (CommittedRecord readSum afterSum)

variable {bundle : Interactive.OracleBundle}

/-- **A record with the increments the verifier reads.** If the record's flags select a flavour,
it is unchanged. Otherwise its increments are cleared. The port check reads the increment column
only through the product of a flavour flag and an increment word.
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs:191`, `PortFamily::plan_write`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs:447-454`, `Builder::selector` -/
def maskInactive (sponge : Bool) (record : KeccakPortRecord) : KeccakPortRecord :=
  match record.flavour? sponge with
  | some _ => record
  | none => { record with increment := Vector.replicate 25 0 }

/-- Masking keeps the flags, so it keeps the flavour. -/
theorem flavour?_maskInactive (sponge : Bool) (record : KeccakPortRecord) :
    (maskInactive sponge record).flavour? sponge = record.flavour? sponge := by
  unfold maskInactive
  split <;> rfl

/-- **Every record of every corner, masked** with its partition's sponge flag. -/
def maskedRecords (keccak : KeccakShape)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord) :
    Fin keccak.partitions.length → ℕ → KeccakPortRecord := fun c n =>
  maskInactive (partitionSponge (cornerPartition keccak c)) (records c n)

/-- **The masked records satisfy `InactiveZero`**: a masked record without a flavour has zero
increments, by construction. -/
theorem inactiveZero_maskedRecords (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord) :
    InactiveZero keccak tables (maskedRecords keccak records) := by
  intro c n _ hnone
  rw [maskedRecords, flavour?_maskInactive] at hnone
  simp only [maskedRecords, maskInactive, hnone]

/-- **Masking leaves a committed port record unchanged.** An active record is not changed. An
inactive record has no access, whatever its increments. -/
theorem ofPort_maskInactive (p : Partition) (record : KeccakPortRecord) :
    CommittedRecord.ofPort (.keccak (partitionSponge p) (maskInactive (partitionSponge p) record)) =
      CommittedRecord.ofPort (.keccak (partitionSponge p) record) := by
  unfold maskInactive
  split
  · rfl
  · rename_i h
    have h' : KeccakPortRecord.flavour? (partitionSponge p)
        { record with increment := Vector.replicate 25 0 } = none := h
    simp only [CommittedRecord.ofPort, PortRecord.accesses, PortRecord.id, PortRecord.cycle, h,
      h']

/-- **Masking leaves each corner's committed port records unchanged.** -/
theorem cornerCommitted_maskedRecords (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord)
    (c : Fin keccak.partitions.length) :
    cornerCommitted keccak tables (maskedRecords keccak records) c =
      cornerCommitted keccak tables records c := by
  simp only [cornerCommitted, maskedRecords, ofPort_maskInactive]

/-- **The Keccak RAM gathers feed the port check, with masked sources.** Take any records and
RAM history. Pair each endpoint's weights with the honest sources of the masked records. The
result equals the port sums of the original records' committed port records. A pre-state
endpoint gives `readSum`, a post-state endpoint gives `afterSum`.

Unlike `gathersFeedPorts`, nothing is assumed about the increments of inactive records. The
masked sources are the ones the verifier checks, as it reads increments only under a flag.
The premise `fits` keeps the live records inside the table, where a pairing reads them.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:185`, `register_port_gathers_with`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs:191`, `PortFamily::plan_write` -/
theorem gathersFeedPorts_masked (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord) (ramAt : ℕ → Ram)
    (data : bundle.Data) (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak)
    (r : RamOpenings keccak) (fits : ∀ c, (tables c).live ≤ 2 ^ (tables c).logRecords) :
    ∀ e ∈ ramEndpoints keccak tables low outputs r,
      (e.weights.map (weightPairing (honestSources keccak (maskedRecords keccak records) ramAt)
          data e.side)).sum =
        ∑ c, (if e.side = .pre then readSum else afterSum) ramAt
          (cornerCommitted keccak tables records c) (endpointLaneWeights keccak c e) := by
  intro e he
  have h := gathersFeedPorts keccak tables (maskedRecords keccak records) ramAt data low
    outputs r fits (inactiveZero_maskedRecords keccak tables records) e he
  simpa only [cornerCommitted_maskedRecords] using h

end BinaryJoltQed.Piop.Keccak.Link
