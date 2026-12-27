import BinaryJoltQed.Spec.Full.Epoch1.Planner.RequestCosts

/-!
# The late batch of sparse checks from the class catalogue

Some arithmetic classes carry sparse checks. The division classes carry comparisons, and REM and
REMW carry a packed decoder. Rust runs these checks in one late batch after the exponent forests.
Rust's `Placement::of` reads three catalogue values of each present class for that batch: the
word width and the two flags.

This module reads the three values from the class catalogue `classDescriptor` and computes the
late batch of a capacity header.

## Main definitions

* `sparseDimsOf`: the dimensions of one kind of sparse check over the present classes.
* `lateOfEntries`: the late batch of a capacity header, Rust's `Placement::of`.
* `requestLate`: the late batch of a schedule request, a value for `FrontendFacts.late`.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open _root_.BinaryJoltQed.Full (ClassDescriptor classDescriptor)

/-! ### The catalogue values of the sparse checks -/

/-- **No class carries both kinds of sparse check.** -/
theorem classDescriptor_not_both (c : Fin 23) :
    ¬ ((classDescriptor c).comparison = true ∧ (classDescriptor c).decoder = true) := by
  revert c; decide

/-- **Exactly REM and REMW decode.** They are the M classes at positions 6 and 11. -/
theorem classDescriptor_decoder_iff (c : Fin 23) :
    (classDescriptor c).decoder = true ↔ c.val = 6 ∨ c.val = 11 := by
  revert c; decide

/-! ### The late batch -/

/-- **The bit rounds of a comparison.** Every comparison key is zero-extended to 64 bits, so it
has six bit rounds.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::COMPARISON_BIT_ROUNDS` -/
def comparisonBitRounds : ℕ := 6

/-- **The bit rounds of a decoder.** A decoder reads the `w` source bits of its packed word, so
it has `log₂ w` bit rounds.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::Placement::of` -/
def decoderBitRounds (flags : ClassDescriptor) : ℕ := Nat.log2 flags.wordBits

/-- **The union of two sparse dimensions.** It takes the larger value of each field.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::SparseDims::union` -/
def SparseDims.union (a b : SparseDims) : SparseDims :=
  ⟨max a.logRecords b.logRecords, max a.bitRounds b.bitRounds⟩

/-- **The union of a list of sparse dimensions.** It is `none` for the empty list. Otherwise it
folds `SparseDims.union` from the first entry, as Rust's `reduce` does.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::SparseDims::of` -/
def SparseDims.unionAll : List SparseDims → Option SparseDims
  | [] => none
  | d :: ds => some (ds.foldl SparseDims.union d)

/-- **The dimensions of one present class.** The record exponent is `⌈log₂ cap⌉`, which Rust
writes `(cap - 1).bit_width()`. The bit rounds come from the class's catalogue values.

Read `classSparseDims entries bitRounds c`. `bitRounds` gives the bit rounds of a class from its
catalogue values.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::SparseDims::of` -/
def classSparseDims (entries : Full.Epoch1.RecordEntries) (bitRounds : ClassDescriptor → ℕ)
    (c : Fin 23) : SparseDims :=
  { logRecords := _root_.BinaryJoltQed.Full.clog2 (entries.capacityOf (classRecordType c))
    bitRounds := bitRounds (classDescriptor c) }

/-- **The dimensions of one kind of sparse check.** They are the union over the present classes
that `select` picks, or `none` when it picks none.

Read `sparseDimsOf entries select bitRounds`. `select` picks the classes of one kind by their
catalogue values. `bitRounds` gives their bit rounds.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::SparseDims::of` -/
def sparseDimsOf (entries : Full.Epoch1.RecordEntries) (select : ClassDescriptor → Bool)
    (bitRounds : ClassDescriptor → ℕ) : Option SparseDims :=
  SparseDims.unionAll <|
    ((requestClasses entries).filter fun c => select (classDescriptor c)).map
      (classSparseDims entries bitRounds)

/-- **The late batch of a capacity header.** The comparisons have six bit rounds. The decoder has
`log₂ w` bit rounds. `latePlacementOf` then places the two kinds.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::Placement::of` -/
def lateOfEntries (entries : Full.Epoch1.RecordEntries) : Option LatePlacement :=
  latePlacementOf (sparseDimsOf entries ClassDescriptor.comparison fun _ => comparisonBitRounds)
    (sparseDimsOf entries ClassDescriptor.decoder decoderBitRounds)

/-- **The late batch of a schedule request.** It reads only the capacity header. Both Rust
callers, `plan_present_with` and `plan_shared`, pass the present classes of the header. So the
late batch does not depend on the Xbigint flag. This is a value for `FrontendFacts.late`.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def requestLate (_xbigint : Bool) (req : ScheduleRequest) : Option LatePlacement :=
  lateOfEntries req.entries

/-- **Without a sparse-check class the late batch is empty.** This holds for an Xbigint-only
header, for example. -/
theorem lateOfEntries_eq_none (entries : Full.Epoch1.RecordEntries)
    (h : ∀ c ∈ requestClasses entries,
      (classDescriptor c).comparison = false ∧ (classDescriptor c).decoder = false) :
    lateOfEntries entries = none := by
  have hc : ((requestClasses entries).filter fun c => (classDescriptor c).comparison) = [] :=
    List.filter_eq_nil_iff.mpr fun c hc => by simp [(h c hc).1]
  have hd : ((requestClasses entries).filter fun c => (classDescriptor c).decoder) = [] :=
    List.filter_eq_nil_iff.mpr fun c hc => by simp [(h c hc).2]
  simp [lateOfEntries, sparseDimsOf, hc, hd, SparseDims.unionAll, latePlacementOf]

end BinaryJoltQed.Spec.Full.Epoch1
