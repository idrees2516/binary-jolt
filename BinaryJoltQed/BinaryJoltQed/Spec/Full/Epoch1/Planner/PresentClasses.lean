import BinaryJoltQed.Spec.Full.Epoch1.Planner.RequestCosts

/-!
# The planner's present classes agree with the epoch-5 placement's count

The epoch-1 model has one list of present classes, the planner's `requestClasses`. The epoch-5
placement counts the present classes over the integer entries, in `Full.presentClasses`, and the
index reads that count for the joint draw's guards. This module proves that the count is the
length of the list.

## Main results

* `requestClasses_eq`: the present classes are the present M classes, then the present Xbigint
  flavours.
* `presentClasses_integerEntries`: the count over the integer entries is the list's length.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-- **The 23 classes are the 13 M classes, then the 10 Xbigint flavours.** -/
theorem finRange_classes :
    List.finRange 23 =
      (List.finRange 13).map (Fin.castAdd 10) ++ (List.finRange 10).map (Fin.natAdd 13) := by
  decide

/-- **The record type of an M class.** -/
theorem classRecordType_castAdd (opcode : Fin 13) :
    classRecordType (Fin.castAdd 10 opcode) = .m opcode := by
  simp [classRecordType, opcode.isLt]

/-- **The record type of an Xbigint class.** -/
theorem classRecordType_natAdd (flavour : Fin 10) :
    classRecordType (Fin.natAdd 13 flavour) = .bigint flavour := by
  unfold classRecordType
  split
  · rename_i h; simp at h
  · congr 1
    ext
    simp

/-- **The present classes, split by family.** They are the M classes of positive capacity in
`MOpcode` order, then the Xbigint flavours of positive capacity in flavour order. -/
theorem requestClasses_eq (entries : Full.Epoch1.RecordEntries) :
    requestClasses entries =
      ((List.finRange 13).filter fun opcode => 0 < entries.capacityOf (.m opcode)).map
          (Fin.castAdd 10) ++
        ((List.finRange 10).filter fun flavour => 0 < entries.capacityOf (.bigint flavour)).map
          (Fin.natAdd 13) := by
  unfold requestClasses
  rw [finRange_classes, List.filter_append, List.filter_map, List.filter_map]
  congr 2

/-- **A capacity over the integer entries skips a head of another type.** -/
theorem full_capacityOf_cons_of_ne {entry : _root_.BinaryJoltQed.Full.RecordEntry}
    {rest : _root_.BinaryJoltQed.Full.RecordEntries} {type : _root_.BinaryJoltQed.Full.RecordType}
    (h : entry.type ≠ type) :
    _root_.BinaryJoltQed.Full.RecordEntries.capacityOf (entry :: rest) type =
      _root_.BinaryJoltQed.Full.RecordEntries.capacityOf rest type := by
  simp [_root_.BinaryJoltQed.Full.RecordEntries.capacityOf,
    _root_.BinaryJoltQed.Full.RecordEntries.get, h]

/-- **An epoch-1 capacity skips a head of another type.** -/
theorem capacityOf_cons_of_ne {entry : Full.Epoch1.RecordEntry} {rest : Full.Epoch1.RecordEntries}
    {type : Full.Epoch1.RecordType} (h : entry.type ≠ type) :
    Full.Epoch1.RecordEntries.capacityOf (entry :: rest) type =
      Full.Epoch1.RecordEntries.capacityOf rest type := by
  simp [Full.Epoch1.RecordEntries.capacityOf, Full.Epoch1.RecordEntries.get, h]

/-- **The integer entries keep the capacity of every M class and every Xbigint class.**
Read `integerEntries_capacityOf entries type full h`. `full` is the epoch-5 integer type that
matches the epoch-1 type `type`, as `h` states. -/
theorem integerEntries_capacityOf (entries : Full.Epoch1.RecordEntries)
    (type : Full.Epoch1.RecordType) (full : _root_.BinaryJoltQed.Full.RecordType)
    (h : (∃ o, type = .m o ∧ full = .m o) ∨ (∃ f, type = .bigint f ∧ full = .bigint f)) :
    entries.integerEntries.capacityOf full = entries.capacityOf type := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨head, capacity, count⟩ := entry
    by_cases hhead : head = type
    · subst hhead
      rcases h with ⟨o, rfl, rfl⟩ | ⟨f, rfl, rfl⟩ <;>
        simp [Full.Epoch1.RecordEntries.integerEntries, Full.Epoch1.RecordEntries.capacityOf,
          Full.Epoch1.RecordEntries.get, _root_.BinaryJoltQed.Full.RecordEntries.capacityOf,
          _root_.BinaryJoltQed.Full.RecordEntries.get]
    · rw [capacityOf_cons_of_ne hhead, ← ih]
      cases head with
      | m o =>
        exact full_capacityOf_cons_of_ne (rest := Full.Epoch1.RecordEntries.integerEntries rest)
          (entry := ⟨.m o, capacity, count⟩)
          (by rcases h with ⟨o', rfl, rfl⟩ | ⟨f, rfl, rfl⟩ <;> simp_all)
      | bigint f =>
        exact full_capacityOf_cons_of_ne (rest := Full.Epoch1.RecordEntries.integerEntries rest)
          (entry := ⟨.bigint f, capacity, count⟩)
          (by rcases h with ⟨o, rfl, rfl⟩ | ⟨f', rfl, rfl⟩ <;> simp_all)
      | _ => rfl

/-- **The epoch-5 count over the integer entries is the number of present classes.** The
integer entries keep every M and Xbigint capacity. -/
theorem presentClasses_integerEntries (entries : Full.Epoch1.RecordEntries) :
    _root_.BinaryJoltQed.Full.presentClasses entries.integerEntries =
      (requestClasses entries).length := by
  rw [requestClasses_eq, List.length_append, List.length_map, List.length_map]
  simp only [_root_.BinaryJoltQed.Full.presentClasses,
    integerEntries_capacityOf entries (.m _) (.m _) (Or.inl ⟨_, rfl, rfl⟩),
    integerEntries_capacityOf entries (.bigint _) (.bigint _) (Or.inr ⟨_, rfl, rfl⟩)]

end BinaryJoltQed.Spec.Full.Epoch1
