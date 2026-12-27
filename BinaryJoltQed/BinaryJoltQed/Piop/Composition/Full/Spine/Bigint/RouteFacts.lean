import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.OuterCertificate
import BinaryJoltQed.Spec.Defs.PortIdFacts
import BinaryJoltQed.Spec.Full.Epoch1.Admission

/-!
# The facts of an Xbigint route that header admission gives

`BigintParts.OuterRoute` lists the facts at one shape that certify Xbigint's identities through
the exchange before `spartan.outer`. Two of them read only the shape's header, and header
admission (`Shape.HeaderAdmitted`) gives them:

* `front`: a shape with Xbigint records has an Xbigint front. A listed Xbigint entry has a
  positive capacity, so Rust selects a joint plan for the capacity header
  (`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`), and the entry's
  family is enabled, so Xbigint is on.
* `gathers`: the registration's coefficient vector is not empty. The listed entry's class is
  occupied, so the ledger lists a class and the registration draws two coefficients for it.

The others read the parts' fields, which are parameters: `large` the prime source, `valid` and
`exponents` the classes `BigintParts.classes`, `identities` the field `BigintParts.Identities`.

## Main results

* `BigintParts.frontRuns_of_occupied`: header admission gives `OuterRoute.front`.
* `BigintParts.gatherCount_ne_zero`: valid record entries give `OuterRoute.gathers`.
* `BigintParts.identities_of_outerStart`: `OuterRoute.identities` where the parts' identities
  are `outerStart`.
* `BigintParts.OuterRoute.ofAdmitted`: an `OuterRoute` from header admission and the other
  facts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open Spec.Full.Epoch1 (Shape)
open Schedule (familyOccupied)

/-- **A listed Xbigint entry gives its flavour a positive capacity**, on valid record entries:
every valid entry has a positive capacity, and the header's entry of the flavour is the first
one of its type.
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntry::new` -/
theorem bigintCapacity_pos_of_occupied {s : Shape} (valid : s.records.valid = true)
    (occupied : familyOccupied s .bigint = true) :
    ∃ (flavour : Fin 10) (e : Full.Epoch1.RecordEntry), e ∈ s.records ∧
      e.type = .bigint flavour ∧ 0 < s.records.capacityOf (.bigint flavour) := by
  obtain ⟨e, mem, he⟩ := List.any_eq_true.mp occupied
  have family : e.type.family = .bigint := of_decide_eq_true he
  obtain ⟨flavour, hflavour⟩ : ∃ flavour, e.type = .bigint flavour := by
    cases ht : e.type <;> simp only [ht, Full.Epoch1.RecordType.family, reduceCtorEq] at family
    exact ⟨_, rfl⟩
  refine ⟨flavour, e, mem, hflavour, ?_⟩
  have entries := (Bool.and_eq_true _ _).mp valid
  obtain ⟨found, hfound⟩ : ∃ found, s.records.find? (·.type == .bigint flavour) = some found :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨e, mem, by simp [hflavour]⟩)
  have positive := List.all_eq_true.mp entries.1 found (List.mem_of_find?_eq_some hfound)
  simp only [Full.Epoch1.RecordEntry.valid, Bool.and_eq_true, decide_eq_true_eq] at positive
  simp only [Full.Epoch1.RecordEntries.capacityOf, Full.Epoch1.RecordEntries.get, hfound,
    Option.map_some, Option.getD_some]
  exact positive.1.1.2

/-- Raising the counts to the capacities keeps every capacity. -/
theorem capacityOf_reserved (entries : Full.Epoch1.RecordEntries) (t : Full.Epoch1.RecordType) :
    entries.reserved.capacityOf t = entries.capacityOf t := by
  have same : ∀ e : Full.Epoch1.RecordEntry,
      (if e.type.isInteger then { e with count := e.count.map fun _ => e.capacity } else e) =
        { e with count := if e.type.isInteger then e.count.map fun _ => e.capacity
          else e.count } := fun e => by split <;> rfl
  simp only [Full.Epoch1.RecordEntries.capacityOf, Full.Epoch1.RecordEntries.get,
    Full.Epoch1.RecordEntries.reserved, same, List.find?_map, Function.comp_def,
    Option.map_map]

/-- **A shape with Xbigint records has an Xbigint front**, under header admission. The listed
Xbigint entry has a positive capacity, so the reserved Xbigint capacity is positive and the plan
that Rust selects exists (`Spec.Full.Epoch1.jointPlanOf`); the entry's family is enabled, so
Xbigint is on. This is `OuterRoute.front`.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs::read_header` -/
theorem frontRuns_of_occupied {mirrors : Full.Epoch1.Mirrors} {s : Shape}
    (admitted : s.HeaderAdmitted mirrors) (occupied : familyOccupied s .bigint = true) :
    frontRuns s = true := by
  obtain ⟨flavour, e, mem, he, positive⟩ :=
    bigintCapacity_pos_of_occupied admitted.records.1 occupied
  have on : s.configuration.xbigint = true := by
    have := List.all_eq_true.mp admitted.records.2 e mem
    rwa [he] at this
  have reserved : Full.Epoch1.bigintReserved s.records.reserved ≠ 0 := by
    refine Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le positive ?_)
    rw [← capacityOf_reserved]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨flavour, List.mem_finRange _, rfl⟩)
  have chosen := admitted.planChosen
  unfold Spec.Full.Epoch1.jointPlanOf at chosen
  have plan : s.plan.isSome = true := by
    split at chosen
    · rename_i zero
      omega
    · split at chosen
      · rw [← Option.some.inj chosen]
        rfl
      · cases chosen
  show (s.configuration.xbigint && s.plan.isSome) = true
  rw [on, plan]
  rfl

/-- **The registration's coefficient vector is not empty where the family has records**, on
valid record entries: the listed Xbigint entry's class is occupied, so the ledger lists a class,
which takes two coefficients. This is `OuterRoute.gathers`.
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::place_classes` -/
theorem gatherCount_ne_zero {s : Shape} (valid : s.records.valid = true)
    (parts : Spec.Full.Epoch1.BigintRecordParts) (occupied : familyOccupied s .bigint = true) :
    gatherCount s parts ≠ 0 := by
  obtain ⟨flavour, -, -, -, positive⟩ := bigintCapacity_pos_of_occupied valid occupied
  have listed : Ports.bigintCall flavour ∈ Piop.Integer.occupiedBigint s.bigintCounts := by
    simp only [Piop.Integer.occupiedBigint, Piop.Integer.bigintCatalogue, List.mem_filter,
      List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq, Shape.bigintCounts,
      Ports.bigintFlavour_bigintCall]
    exact ⟨⟨flavour, rfl⟩, positive⟩
  have classes : (s.bigintRecords parts).classes ≠ [] := by
    simp only [Shape.bigintRecords, ne_eq, List.map_eq_nil_iff]
    exact List.ne_nil_of_mem listed
  have length := List.length_pos_of_ne_nil classes
  show (s.bigintRecords parts).endpoints + 2 * (s.bigintRecords parts).classes.length ≠ 0
  omega

variable {H : Host} (C : BigintParts H.toHostObjects)

/-- **The route's `identities` holds where the parts' identities are what the exchange
certifies.** The route's lift certifies `outerStart` (the integer equations on the committed
bits and the classes' memberships) for the whole verifier, so `outerStart` is the strongest
identity that an `OuterRoute` gives; the parts whose `Identities` is `outerStart` meet the field
with no premise. -/
theorem identities_of_outerStart {s : Shape} {premise : H.Instance s → (H.Bundle s).Data → Prop}
    (same : ∀ i d, C.Identities s i d ↔ C.outerStart s i d) :
    ∀ i d, C.outerStart s i d → premise i d → C.Identities s i d :=
  fun i d h _ => (same i d).mpr h

/-- **An `OuterRoute` from header admission and the facts that read the parts.** Header
admission gives `front` (`frontRuns_of_occupied`) and `gathers` (`gatherCount_ne_zero`); the
other inputs are the fields of `OuterRoute` that read the parts' prime source, classes and
identities. -/
theorem OuterRoute.ofAdmitted
    {deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop}
    {s : Shape} {premise : H.Instance s → (H.Bundle s).Data → Prop}
    {mirrors : Full.Epoch1.Mirrors} (admitted : s.HeaderAdmitted mirrors)
    (large : ∀ prime hPrime hLarge hFits, C.source s = .fixed prime hPrime hLarge hFits →
      2 ^ (C.system s).logBound ≤ prime)
    (valid : ∀ i j, ∀ record < (C.classes s i j).reduction.live,
      (C.classes s i j).pointer record < 2 ^ s.core.logT)
    (exponents : occupied s = true → ∀ i j, ∃ c ∈ (s.bigintRecords (C.recordParts s)).classes,
      c.logRecords = (C.classes s i j).reduction.logRecords)
    (identities : ∀ i d, C.outerStart s i d → premise i d → C.Identities s i d)
    (lifts : ∀ i d, (∀ t v other,
      letI := C.outerUniform s
      Router.Slots.Checked ((C.outerExchange s i t v).protocol (H.defaultRoute s)) d
        (C.outerStart s i d) (C.outerPost deferred s i d other) (C.outerErrors s)) →
      Router.Slots.Checked (H.remaining s (H.defaultRoute s) i) d (C.outerStart s i d)
        (fun _ _ => True) (H.error s)) :
    C.OuterRoute deferred s premise where
  front := frontRuns_of_occupied admitted
  large := large
  valid := valid
  gathers := gatherCount_ne_zero admitted.records.1 _
  exponents := exponents
  identities := identities
  lifts := lifts

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
