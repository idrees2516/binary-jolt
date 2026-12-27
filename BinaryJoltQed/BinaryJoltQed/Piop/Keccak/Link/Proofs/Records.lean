import BinaryJoltQed.Piop.Keccak.Link.Records

/-!
# The early Keccak record phase agrees with the ledger

The ledger's record row for a Keccak shape lists, per occupied partition, one draw at the
`KeccakRecords` site and one absorbed address. This file shows that row is the record phase of
each partition, in partition order. The draw takes three plus the mirror count values, which is
what Rust's parser reads.

## Main statements

* `recordPhaseGroups_eq`: the groups are the ledger's three linear groups.
* `coordinates_recordPhaseGroups`: the phase draws `recordDrawCount` values.
* `recordPhaseEvents_eq`: the phase is one draw and one absorb.
* `recordEvents_eq`: the ledger's record row is the record phase of every partition.
-/

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger (ChallengeGroup GroupKind group)
open Ledger.Full (Partition Event KeccakShape)

/-- **The record phase's groups are the ledger's**: a linear group of two in relation 0, one of
one in relation 1, and one of the mirror count in relation 2. -/
theorem recordPhaseGroups_eq (mirrors : ℕ) :
    recordPhaseGroups mirrors =
      group (.linear 2) 0 ++ group (.linear 1) 1 ++ group (.linear mirrors) 2 := by
  simp [recordPhaseGroups, recordGroupLengths, linearBlock]

/-- **The ledger counts the record phase's values as Rust draws them.** The coordinates of the
groups are the sum of the group lengths, including an empty mirror group. -/
theorem coordinates_recordPhaseGroups (mirrors : ℕ) :
    Ledger.Epoch1.coordinates (recordPhaseGroups mirrors) = recordDrawCount mirrors := by
  rw [recordPhaseGroups_eq, recordDrawCount_eq]
  by_cases h : mirrors = 0
  · subst h
    simp [Ledger.Epoch1.coordinates, group, GroupKind.len]
  · simp [Ledger.Epoch1.coordinates, group, GroupKind.len, h]
    omega

/-- **The record phase is one draw and one absorb.** The draw is never left out, since it takes
at least three values. -/
theorem recordPhaseEvents_eq (partition : Partition) (mirrors : ℕ) :
    recordPhaseEvents partition mirrors =
      [.squeeze ⟨.keccakRecords partition, .phase 1, recordPhaseGroups mirrors⟩,
        .absorb (.keccakAddress partition)] := by
  have h : Ledger.Epoch1.coordinates (recordPhaseGroups mirrors) ≠ 0 := by
    rw [coordinates_recordPhaseGroups, recordDrawCount_eq]
    omega
  simp [recordPhaseEvents, Ledger.Full.draw, h]

/-- **The ledger's record row is the record phase of every occupied partition**, in partition
order, with the partition's mirror count. -/
theorem recordEvents_eq (keccak : KeccakShape) :
    keccak.recordEvents =
      keccak.partitions.flatMap fun entry => recordPhaseEvents entry.1 entry.2.recordMirrors := by
  simp only [KeccakShape.recordEvents, recordPhaseEvents, recordPhaseGroups_eq]

end BinaryJoltQed.Piop.Keccak.Link
