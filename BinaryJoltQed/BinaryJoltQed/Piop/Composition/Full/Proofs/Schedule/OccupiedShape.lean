import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Derived

/-!
# The Keccak shape of an admitted header has a partition

The Keccak link assumes that its shape lists at least one partition (`keccak.partitions ≠ []`).
This module derives that premise from the header. The ledger shape carries a Keccak shape only
when some record entry belongs to the Keccak family. Each Keccak record entry is one partition,
short or sponge, and the shape lists the partition of every entry present.

Rust makes the same demand in a verifier check: the routing fails on two absent partitions.

## Main statements

* `keccak_type_of_family`: a record type of the Keccak family is a Keccak partition.
* `ledgerShape_partitions_ne_nil`: the Keccak shape of a ledger shape lists a partition.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Composition.Full.Schedule (familyOccupied)
open Piop.Ledger.Full (KeccakShape KeccakPartition)

/-- **A record entry of the Keccak family is a Keccak partition.** Its type is the short or the
sponge partition. -/
theorem keccak_type_of_family (entry : _root_.BinaryJoltQed.Full.Epoch1.RecordEntry)
    (family : entry.type.family = .keccak) : ∃ sponge, entry.type = .keccak sponge := by
  revert family
  cases entry.type <;> intro family <;> first | exact ⟨_, rfl⟩ | cases family

/-- **The Keccak shape of a ledger shape lists at least one partition.** The ledger shape carries
a Keccak shape only when a record entry belongs to the Keccak family. That entry's partition is
present in the shape.

Read `(s.ledgerShape inputs).keccak = some keccak` as: the header occupies Keccak, and `keccak`
is its Keccak shape. Rust rejects the routing on two absent partitions.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::new`;
`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::from_local_logs` -/
theorem ledgerShape_partitions_ne_nil {s : Shape} {inputs : LedgerInputs} {keccak : KeccakShape}
    (h : (s.ledgerShape inputs).keccak = some keccak) : keccak.partitions ≠ [] := by
  dsimp only [Shape.ledgerShape] at h
  by_cases occupied : familyOccupied s .keccak = true
  · rw [ite_eq_left occupied] at h
    cases h
    obtain ⟨entry, mem, family⟩ := List.any_eq_true.1 occupied
    have present : ∀ sponge (p : KeccakPartition), entry.type = .keccak sponge →
        s.keccakPartition sponge p = some p := fun sponge p hs => by
      unfold Shape.keccakPartition Shape.keccakListed
      exact ite_eq_left (List.any_eq_true.2 ⟨entry, mem, decide_eq_true hs⟩)
    obtain ⟨sponge, htype⟩ := keccak_type_of_family entry (of_decide_eq_true family)
    cases sponge
    · rw [present false _ htype]
      simp [KeccakShape.partitions]
    · rw [present true _ htype]
      simp [KeccakShape.partitions]
  · rw [ite_eq_right occupied] at h
    cases h

end BinaryJoltQed.Spec.Full.Epoch1
