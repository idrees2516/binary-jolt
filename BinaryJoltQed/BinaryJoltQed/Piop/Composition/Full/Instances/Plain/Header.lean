import BinaryJoltQed.Piop.Composition.Full.Instances.Plain.Complete

/-!
# The honest run declares the instance's header at the shape's capacities

The epoch-1 completeness input `Epoch1.Policy.Input` asks that the profile policy of a header
declares the instance's header on the run: the record block that the prover computes from the
run's census, at the capacities that the profile pins, is the instance's record block. This file
proves it at the profile of the shape's capacities, from the full honest input `HonestRun`.

The prover builds the record block type by type in wire order. At the shape's capacities each
type keeps the shape's capacity, and its live count is the run's count of steps of that type
(`IndexedHonest.profile_lookup`). The honest run declares exactly these live counts
(`CensusExact`), and at a base configuration the full census of a lifted program is today's
count (`censusCount_rv64im`, `stepType_liftProgram`). Two valid record blocks with the same entry
at every type are equal, since both list their entries in increasing ID order
(`recordEntries_eq_of_get`).

## Main results

* `recordEntries_eq_of_get`: two valid record blocks with the same lookup are equal.
* `profileHeader_of_honestRunsTo`: an honest run of today's instance declares its header at the
  shape's capacities.
* `profileHeader_of_honestRun`: the same from the full honest input at a projecting statement.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open BinaryJoltQed.Full (fullSet fullHaltSelector)
open _root_.BinaryJoltQed.Full.Epoch1 (RecordEntries RecordEntry RecordType)
open Spec.Full.Epoch1 (shapeOf censusCount BaseTyped liftProgram)
open Spec.Epoch1.IndexedHonest (count header records)

/-- Two lists ordered strictly by a key, with the same members, are equal. -/
private theorem eq_of_mem_iff {α : Type} {key : α → ℕ} :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (fun a b => key a < key b) →
      l₂.Pairwise (fun a b => key a < key b) → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], _, _, _, h => (List.eq_nil_iff_forall_not_mem.2 fun a ha =>
      List.not_mem_nil ((h a).2 ha)).symm
  | a :: _, [], _, _, h => absurd ((h a).1 List.mem_cons_self) List.not_mem_nil
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      by_contra ne
      have ha : a ∈ t₂ := (List.mem_cons.1 ((h a).1 List.mem_cons_self)).resolve_left ne
      have hb : b ∈ t₁ :=
        (List.mem_cons.1 ((h b).2 List.mem_cons_self)).resolve_left (Ne.symm ne)
      exact lt_asymm (h₁.1 b hb) (h₂.1 a ha)
    subst hab
    refine congrArg (a :: ·) (eq_of_mem_iff h₁.2 h₂.2 fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · refine (List.mem_cons.1 ((h c).1 (List.mem_cons_of_mem a hc))).resolve_left fun e => ?_
      subst e
      exact lt_irrefl _ (h₁.1 _ hc)
    · refine (List.mem_cons.1 ((h c).2 (List.mem_cons_of_mem a hc))).resolve_left fun e => ?_
      subst e
      exact lt_irrefl _ (h₂.1 _ hc)

/-- A valid record block lists its entries in strictly increasing ID order. -/
private theorem pairwise_of_valid {es : RecordEntries} (valid : es.valid = true) :
    es.Pairwise (fun a b => a.type.id < b.type.id) := by
  rw [RecordEntries.valid, Bool.and_eq_true, Spec.increasingIds, List.pairwise_map] at valid
  exact valid.2

/-- In a valid record block, an entry is a member exactly when it is the lookup of its type. -/
private theorem mem_iff_get {es : RecordEntries} (valid : es.valid = true) (e : RecordEntry) :
    e ∈ es ↔ es.get e.type = some e :=
  ⟨RecordEntries.get_of_mem valid, List.mem_of_find?_eq_some⟩

/-- **Two valid record blocks with the same entry at every type are equal.** Rust's record block
lists its entries in strictly increasing ID order, so the entries determine the block.
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntries::new` -/
theorem recordEntries_eq_of_get {a b : RecordEntries} (ha : a.valid = true) (hb : b.valid = true)
    (same : ∀ t, a.get t = b.get t) : a = b :=
  eq_of_mem_iff (pairwise_of_valid ha) (pairwise_of_valid hb) fun e => by
    rw [mem_iff_get ha, mem_iff_get hb, same]

/-- The entry that a valid block returns for a type has that type and passes the entry check. -/
private theorem get_spec {es : RecordEntries} (valid : es.valid = true)
    {t : RecordType} {e : RecordEntry} (hit : es.get t = some e) :
    e.type = t ∧ e.valid = true :=
  ⟨eq_of_beq (List.find?_some (p := fun a : RecordEntry => a.type == t) hit),
    List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ valid).1 e
    (List.mem_of_find?_eq_some hit)⟩

/-- A capacity of a valid block is below `2 ^ 32`. -/
private theorem capacityOf_lt {es : RecordEntries} (valid : es.valid = true)
    (t : RecordType) : es.capacityOf t < 2 ^ 32 := by
  unfold RecordEntries.capacityOf
  cases hit : es.get t with
  | none => exact Nat.two_pow_pos 32
  | some e =>
    have ev := (get_spec valid hit).2
    simp only [RecordEntry.valid, Bool.and_eq_true, decide_eq_true_eq] at ev
    exact ev.1.2

variable {c : Spec.Epoch1.Shape}

/-- **The profile of a block's capacities, with its live counts, rebuilds the block.** Take a
valid block `rs` and a run of the instance `i` whose count of each counted type is that type's
live count in `rs`, and whose count of each type is at most its capacity. Then the prover's
record block at the profile of the capacities of `rs` is `rs`.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
private theorem records_profile (i : Spec.Epoch1.Instance c) (n : ℕ) {rs : RecordEntries}
    (valid : rs.valid = true) (le : ∀ t, count i n t ≤ rs.capacityOf t)
    (live : ∀ t, t.hasCount = true → count i n t = rs.liveCount t) :
    records i n (.profile rs.capacityOf) = some rs := by
  have some_ : (header i n (.profile rs.capacityOf)).isSome :=
    (Spec.Epoch1.IndexedHonest.profile_success i n _).2 fun t => ⟨le t, capacityOf_lt valid t⟩
  rw [header, Option.isSome_map] at some_
  obtain ⟨es, built⟩ := Option.isSome_iff_exists.1 some_
  refine built.trans (congrArg some (recordEntries_eq_of_get
    (Spec.Epoch1.IndexedHonest.records_lookup built).1 valid fun t => ?_))
  rw [Spec.Epoch1.IndexedHonest.profile_lookup built t]
  cases hit : rs.get t with
  | none => simp only [RecordEntries.capacityOf, hit, Option.map_none, Option.getD_none,
      ↓reduceIte]
  | some e =>
    obtain ⟨ty, ev⟩ := get_spec valid hit
    simp only [RecordEntry.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ev
    have cap : rs.capacityOf t = e.capacity := by
      simp only [RecordEntries.capacityOf, hit, Option.map_some, Option.getD_some]
    rw [cap, ite_eq_right (Nat.pos_iff_ne_zero.1 ev.1.1.2)]
    obtain ⟨type, capacity, cnt⟩ := e
    subst ty
    cases hc : type.hasCount
    · rw [hc] at ev
      have none_ : cnt = none := Option.not_isSome_iff_eq_none.1 fun h => by
        simp only [h] at ev
        exact absurd ev.1.1.1 Bool.false_ne_true
      simp only [Bool.false_eq_true, ↓reduceIte, none_]
    · rw [hc] at ev
      obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 ev.1.1.1.symm
      have hk : rs.liveCount type = k := by
        simp only [RecordEntries.liveCount, hit, Option.bind_some, Option.getD_some]
      simp only [↓reduceIte, live type hc, hk]

/-- **An honest run of today's instance declares its header at the shape's capacities.** Take an
epoch-1 instance `i` and a record typing that types base instructions as today's census does.
If the lifted source program runs `n` steps from today's admission and halts at the header of
the instance's final PC with an exact census (`HonestRunsTo`), then the prover's header at the
profile of the shape's capacities is the instance's header.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations`,
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records` -/
theorem profileHeader_of_honestRunsTo (i : Spec.Epoch1.Instance c)
    {typing : Spec.Full.Epoch1.RecordTyping (fullSet c.configuration)} (typed : BaseTyped typing)
    (n : ℕ)
    (honest : HonestRunsTo (fullSet c.configuration) typing
      (fullHaltSelector c.configuration) i.base.statement.panic (c.header i.base.finalPc)
      (Spec.Full.Epoch1.Frame.ofBase i.base (Spec.Full.Epoch1.baseChecks_of_admitBase i.checked))
      i.base.statement.program.rows (Spec.Full.Epoch1.baseMemory i.base)
      (liftProgram c.configuration i.source) n) :
    header i n (.profile c.records.capacityOf) = some i.header := by
  obtain ⟨-, st, first, run, census, -⟩ := honest
  obtain ⟨⟨stmt, -, -, -, bounds⟩, -⟩ := Spec.admitBase_checks i.checked
  have sail : Machine.Run.AdmissibleSailRun i.source (Spec.ramImage i.base)
      (Spec.ramWindow c.configuration i.base) i.base.pub i.base.statement.panic
      (Protocol.ProtectedWord i.base.protectedWords) n st := (Spec.Full.Epoch1.fullRun_iff
    (Spec.Full.Epoch1.baseConfiguration_of_inScope i.scope)
    (Spec.Full.Epoch1.sourceAligned_of i.sourceProgram)
    (Spec.Full.Epoch1.codeCovered_of i.sourceProgram bounds)).mp run
  have prefixes := Spec.Full.Epoch1.sailRun_of_retires first sail.steps
  have same : ∀ t, count i n t = censusCount typing (liftProgram c.configuration i.source) st t :=
    fun t => (Spec.Epoch1.IndexedHonest.count_eq i st prefixes t).trans
      ((Spec.Full.Epoch1.censusCount_rv64im i.source st t).symm.trans
        (congrArg Finset.card (Finset.filter_congr fun step _ => by
          rw [Spec.Full.Epoch1.stepType_liftProgram typed])))
  rw [stmt] at sail
  exact (Spec.Epoch1.IndexedHonest.header_eq_iff i st sail prefixes _).2
    (records_profile i n i.records
      (fun t => (same t).trans_le (census.toCensusFits.le_capacityOf i.records t))
      fun t hc => (same t).trans (census.exact t hc))

variable {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan}

/-- **The full honest input declares the projection's header at the shape's capacities.** Take a
full statement `x` at `shapeOf core placement plan` that projects, any input oracle data and a
full witness `w`. If the full honest input `HonestRun` holds of `w` at `x`, then the prover's
header of the projection `x.toEpoch1 h` after `w.1` steps, at the profile of the shape's
capacities, is the projection's header. This is the header clause of `Epoch1.Policy.Input` at
that profile.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations`,
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records` -/
theorem profileHeader_of_honestRun (x : PublicStatement (shapeOf c placement plan))
    (h : x.Projects) (data : (programBundle (shapeOf c placement plan)).Data)
    (w : Spec.Full.Epoch1.Witness (shapeOf c placement plan))
    (honest : HonestRun (Program.committedSupplement fullTyping) (semanticInstance x data) w) :
    header (x.toEpoch1 h) w.1 (.profile (shapeOf c placement plan).core.records.capacityOf) =
      some (x.toEpoch1 h).header := by
  obtain ⟨n, ⟨⟩⟩ := w
  have back := Spec.Full.Epoch1.Instance.ofEpoch1_toEpoch1
    (oracle := tableFreeOracle (fullSet c.configuration)) x h
  rw [← back] at honest
  exact profileHeader_of_honestRunsTo (x.toEpoch1 h) (fullTyping_baseTyped c.configuration) n
    ((congrArg (fun j : BitTableInstance (shapeOf c placement plan) =>
      HonestRun (Program.committedSupplement fullTyping) j ((n, ()) : ℕ × Unit))
      (semanticInstance_publicStatementOf
        (Spec.Full.Epoch1.Instance.ofEpoch1 (core := (shapeOf c placement plan).core)
          (placement := placement) (plan := plan)
          (Program.committedOracle (fullSet c.configuration)) (x.toEpoch1 h) x.admitted))).mp
      honest)

end BinaryJoltQed.Piop.Composition.Full
