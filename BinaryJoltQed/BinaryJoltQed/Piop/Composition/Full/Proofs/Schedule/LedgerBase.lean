import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Derived

/-!
# The port families and the column closure agree with the ledger

The stage table reads two facts about the families, `portFamilies` and `columnClosure`
(`Shape.derivedFacts`). The full ledger shape `Shape.ledgerShape` reads the same families through
its sections: the Keccak and Xbigint sections and the crossings of its base. This file shows that
the two agree.

## Premise

A family is occupied when the header lists one of its record types. The base finds a crossing
family through its reserved ranks, the sum of its capacities. The two agree when every capacity
is positive, which `RecordEntries.valid` checks and header admission requires.

## Main results

* `familyCapacity_pos_iff`: a family has positive capacity exactly when the header lists it.
* `crossingDimension_isSome`, `crossings_isEmpty`: the base's crossings are the occupied ones.
* `portFamilies_agrees`: the port parameters are drawn exactly when the ledger has a Keccak, an
  Xbigint or a crossing section.
* `columnClosure_agrees`: the column opening closes the cycle reduction exactly when the ledger
  grows.
-/

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Composition.Full.Schedule (familyOccupied)
open Piop.Ledger.Full (FullShape)
open Piop.Ledger.Epoch1 (ReplayShape)

variable (s : Shape) (inputs : LedgerInputs)

/-! ### Capacities -/

/-- **Valid entries have positive capacity.** -/
theorem capacity_pos_of_valid {entries : Full.Epoch1.RecordEntries}
    (valid : entries.valid = true) : ∀ e ∈ entries, 0 < e.capacity := by
  intro e he
  simp only [Full.Epoch1.RecordEntries.valid, Bool.and_eq_true, List.all_eq_true] at valid
  have entry := valid.1 e he
  simp only [Full.Epoch1.RecordEntry.valid, Bool.and_eq_true, decide_eq_true_eq] at entry
  exact entry.1.1.2

/-- **A family has positive capacity exactly when some entry belongs to it**, when every entry
has positive capacity. -/
theorem familyCapacity_pos_iff {entries : Full.Epoch1.RecordEntries}
    (pos : ∀ e ∈ entries, 0 < e.capacity) (k : _root_.BinaryJoltQed.Full.FamilyKind) :
    0 < Full.Epoch1.familyCapacity entries k ↔
      entries.any (fun e => decide (e.type.family = k)) = true := by
  induction entries with
  | nil => simp [Full.Epoch1.familyCapacity]
  | cons e rest ih =>
    have tail := ih fun x hx => pos x (List.mem_cons_of_mem _ hx)
    have head := pos e List.mem_cons_self
    unfold Full.Epoch1.familyCapacity at tail ⊢
    by_cases h : e.type.family = k
    · simp [h, head]
    · simpa [List.filter_cons, h] using tail

/-! ### The crossings of the base -/

/-- The reserved ranks of a crossing family are its capacity sum. -/
theorem crossingRanks_eq (family : Piop.Straddle.Family) :
    s.crossingRanks family =
      Full.Epoch1.familyCapacity s.records (Spec.Epoch1.familyKind family) := rfl

/-- **The base has a crossing family** exactly when the header lists it, for valid entries. -/
theorem crossingDimension_isSome (valid : s.records.valid = true)
    (family : Piop.Straddle.Family) :
    (s.crossingDimension family).isSome = familyOccupied s (Spec.Epoch1.familyKind family) := by
  have iff := familyCapacity_pos_iff (capacity_pos_of_valid valid) (Spec.Epoch1.familyKind family)
  unfold Shape.crossingDimension familyOccupied
  rw [crossingRanks_eq, Shape.core_records]
  cases hocc : s.records.any fun e => decide (e.type.family = Spec.Epoch1.familyKind family)
  · have zero : Full.Epoch1.familyCapacity s.records (Spec.Epoch1.familyKind family) = 0 :=
      Nat.eq_zero_of_not_pos fun hp => by rw [iff.mp hp] at hocc; cases hocc
    simp [zero]
  · have pos : Full.Epoch1.familyCapacity s.records (Spec.Epoch1.familyKind family) ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (iff.mpr hocc)
    simp [pos]

/-- **The base has no crossing** exactly when neither crossing family is listed, for valid
entries. -/
theorem crossings_isEmpty (valid : s.records.valid = true) :
    s.ledgerBase.crossings.isEmpty =
      !(familyOccupied s .straddleLoad || familyOccupied s .straddleStore) := by
  have load := crossingDimension_isSome s valid .load
  have store := crossingDimension_isSome s valid .store
  have kl : Spec.Epoch1.familyKind .load = .straddleLoad := rfl
  have ks : Spec.Epoch1.familyKind .store = .straddleStore := rfl
  rw [kl] at load
  rw [ks] at store
  rw [← load, ← store]
  simp only [ReplayShape.crossings, Shape.ledgerBase]
  cases s.crossingDimension .load <;> cases s.crossingDimension .store <;> rfl

/-! ### The facts against the ledger -/

/-- The ledger has a Keccak section exactly when Keccak is occupied. -/
theorem ledgerShape_keccak_isSome :
    (s.ledgerShape inputs).keccak.isSome = familyOccupied s .keccak := by
  simp only [Shape.ledgerShape]
  cases familyOccupied s .keccak <;> rfl

/-- The ledger has an Xbigint section exactly when Xbigint is occupied. -/
theorem ledgerShape_bigint_isSome :
    (s.ledgerShape inputs).bigint.isSome = familyOccupied s .bigint := by
  simp only [Shape.ledgerShape]
  cases familyOccupied s .bigint <;> rfl

/-- **The port parameters are drawn** exactly when the ledger has a Keccak section, an Xbigint
section or a crossing, for valid entries. -/
theorem portFamilies_agrees (valid : s.records.valid = true) :
    s.derivedFacts.portFamilies =
      ((s.ledgerShape inputs).keccak.isSome || (s.ledgerShape inputs).bigint.isSome ||
        !(s.ledgerShape inputs).base.crossings.isEmpty) := by
  rw [ledgerShape_keccak_isSome, ledgerShape_bigint_isSome]
  show _ = (_ || _ || !s.ledgerBase.crossings.isEmpty)
  rw [crossings_isEmpty s valid]
  simp only [Shape.derivedFacts, List.any_cons, List.any_nil, Bool.or_false, Bool.not_not]
  cases familyOccupied s .keccak <;> cases familyOccupied s .bigint <;>
    cases familyOccupied s .straddleLoad <;> cases familyOccupied s .straddleStore <;> rfl

/-- The base reserves the M table exactly when the shape has an M plan. -/
theorem ledgerBase_reserved_isSome : s.ledgerBase.reserved.isSome = s.mPlan.isSome := by
  simp only [Shape.ledgerBase, ReplayShape.reserved, Shape.mTable, Shape.mPlan]
  cases s.core.placement.integer <;> cases s.core.bitzPlan <;> simp <;>
    cases s.configuration.m <;> rfl

/-- The base has no product exactly when neither product family is listed. -/
theorem ledgerBase_products_isEmpty :
    s.ledgerBase.products.isEmpty =
      !(familyOccupied s .gfMultiply || familyOccupied s .carrylessMultiply) := by
  simp only [Shape.ledgerBase, ReplayShape.products, Shape.product]
  cases familyOccupied s .gfMultiply <;> cases familyOccupied s .carrylessMultiply <;> rfl

/-- **The column opening closes the cycle reduction** exactly when the ledger grows, for valid
entries. Both read whether some family has records and whether the committed sheets exceed the
trace sheets. -/
theorem columnClosure_agrees (valid : s.records.valid = true) :
    (s.ledgerShape inputs).grows = s.derivedFacts.columnClosure := by
  have sheets : decide (s.ledgerBase.logSheets < s.ledgerBase.logCommittedSheets) =
      s.sheetsGrow := rfl
  simp only [FullShape.grows, FullShape.familyReduction, ReplayShape.familyReduction]
  rw [ledgerShape_keccak_isSome, ledgerShape_bigint_isSome]
  show ((s.ledgerBase.reserved.isSome || !s.ledgerBase.products.isEmpty ||
      !s.ledgerBase.crossings.isEmpty || _ || _) &&
    decide (s.ledgerBase.logSheets < s.ledgerBase.logCommittedSheets)) = _
  rw [sheets, ledgerBase_reserved_isSome, ledgerBase_products_isEmpty, crossings_isEmpty s valid]
  simp only [Shape.derivedFacts, Shape.familyRecords, List.any_cons, List.any_nil, Bool.or_false,
    Bool.not_not]
  cases s.mPlan.isSome <;> cases familyOccupied s .gfMultiply <;>
    cases familyOccupied s .carrylessMultiply <;> cases familyOccupied s .keccak <;>
    cases familyOccupied s .bigint <;> cases familyOccupied s .straddleLoad <;>
    cases familyOccupied s .straddleStore <;> cases s.sheetsGrow <;> rfl

end BinaryJoltQed.Spec.Full.Epoch1
