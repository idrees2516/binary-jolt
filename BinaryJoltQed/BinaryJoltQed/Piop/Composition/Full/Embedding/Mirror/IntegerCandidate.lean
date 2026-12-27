import BinaryJoltQed.Piop.Composition.Full.Embedding.Mirror.Layouts
import BinaryJoltQed.Piop.Composition.Full.Embedding.Mirror.Retained
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.OneSheet

/-!
# The M placement of the mirror takes a chunk-count candidate

The cycle reduction needs the selected placement to occupy one sheet. For the M and Xbigint step
the fact is the premise `Mirrors.IntegerLayoutCandidate`: the step keeps its base layout or takes
a pair of `chunk_count_candidates`. At the placement mirror the step is today's selection lifted
on every in-scope configuration, and today's selection keeps the chunk counts of one of its
address choices, which are those candidates. Outside today's scope the step is the parameter
`outside`, so its property stays a premise (`OutsideLayoutCandidate`).

The mirror reads the RAM exponent through the byte of the epoch-1 header, so the fact holds at
every RAM exponent below 256, which is every exponent that header admission passes to the mirror
and the range that `Mirrors.IntegerLayoutCandidate` quantifies over. At 256 or more it fails
(`not_unboundedRamCandidate_placementMirrors`). So an admitted header at the placement mirror
passes the layout facts under `OutsideLayoutCandidate` alone
(`Shape.HeaderAdmitted.placementLayoutFacts_placementMirrors`).

## Main definitions

* `OutsideLayoutCandidate`: the M placement outside today's scope keeps its base layout or takes
  a chunk-count candidate.
* `KeepsChoice`: a placement keeps the chunk counts of an address choice.

## Main results

* `selectPlacement_chunkCandidate`: today's selection keeps the chunk counts of an address choice.
* `placementMirrors_integerLayoutCandidate`: the M placement of the mirror keeps its base layout
  or takes a chunk-count candidate, at every RAM exponent below 256.
* `not_unboundedRamCandidate_placementMirrors`: at the RAM exponent 264 it does not.
* `Shape.HeaderAdmitted.placementLayoutFacts_placementMirrors`: the layout facts of an admitted
  header at the placement mirror, under `OutsideLayoutCandidate`.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

/-- **The M placement outside today's scope keeps its base layout or takes a chunk-count
candidate.** Unproved: `outside` is the M placement of the Xgf128, Zbc, Keccak and Xbigint
configurations, of which no Lean model exists. Rust's record placement keeps the base layout
when no M record has advice and otherwise returns the layout of the selected plan, built from a
pair of `chunk_count_candidates`; the Xbigint placement keeps the base layout without M.
`crates/binary-jolt-arith/src/integer/placement.rs:138` (`RecordPlacement::place`, no advice),
`crates/binary-jolt-arith/src/integer/placement.rs:181` (`selected.layout`),
`crates/binary-jolt-arith/src/family/unified_layout.rs::UnifiedPlan::select_full` (the candidates of
`select_full`), `statement/integer.rs::FamilyDescriptor::prefix_entries`,
`statement/bigint.rs::FamilyDescriptor::place_classes` -/
def OutsideLayoutCandidate (outside : OutsidePlacement) : Prop :=
  ∀ cfg logT logKRam logKBytecode entries (base placement : _root_.BinaryJoltQed.Full.Placement),
    cfg.InScope = false → outside cfg logT logKRam logKBytecode entries base = some placement →
      placement.native = base.native ∨ ∃ key,
        (key, placement.native.bytecodeChunks, placement.native.ramChunks) ∈
          chunkCandidates logKBytecode logKRam

/-- A placement attempt keeps the chunk counts of its address choice. -/
theorem placeCandidate_chunkCounts {logT : ℕ} {pre : Spec.Epoch1.Prefix}
    {choice : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ} {integer : Option Spec.IntegerPlacement}
    {candidate : Spec.Candidate}
    (placed : Spec.Epoch1.placeCandidate logT pre choice integer = some candidate) :
    candidate.placement.bytecodeChunks = choice.2.1 ∧
      candidate.placement.ramChunks = choice.2.2 := by
  rcases choice with ⟨key, b, r⟩
  simp only [Spec.Epoch1.placeCandidate, Option.bind_eq_bind, Option.bind_eq_some_iff,
    pure] at placed
  obtain ⟨_, _, placed⟩ := placed
  cases placed
  exact ⟨rfl, rfl⟩

/-- The chunk counts of a placement are those of an address choice in `addresses`. -/
def KeepsChoice (addresses : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ)) (placement : Spec.Placement) :
    Prop :=
  ∃ choice ∈ addresses, placement.bytecodeChunks = choice.2.1 ∧
    placement.ramChunks = choice.2.2

/-- The best candidate of the address choices that place keeps the counts of one of them. -/
theorem keepsChoice_of_head {addresses : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ)}
    {attempt : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ → Option Spec.Candidate}
    (attempts : ∀ choice candidate, attempt choice = some candidate →
      candidate.placement.bytecodeChunks = choice.2.1 ∧
        candidate.placement.ramChunks = choice.2.2)
    {best : Spec.Candidate}
    (head : ((addresses.filterMap attempt).mergeSort Spec.Candidate.before).head? = some best) :
    KeepsChoice addresses best.placement := by
  obtain ⟨choice, mem, placed⟩ :=
    List.mem_filterMap.mp (List.mem_mergeSort.mp (List.mem_of_mem_head? head))
  exact ⟨choice, mem, attempts choice best placed⟩

/-- The joint selection of native digits and an M pointer keeps the counts of an address
choice. -/
theorem selectInteger_keepsChoice {logT : ℕ} {pre : Spec.Epoch1.Prefix}
    {capacities : Fin mClassCount → ℕ} {addresses : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ)}
    {interleave : Bool} {selected : Spec.Candidate}
    (chosen : Spec.Epoch1.selectInteger logT pre capacities addresses interleave =
      some selected) :
    KeepsChoice addresses selected.placement := by
  unfold Spec.Epoch1.selectInteger at chosen
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at chosen
  obtain ⟨_, _, _, _, chosen⟩ := chosen
  split at chosen
  · refine keepsChoice_of_head (fun choice candidate placed => ?_) chosen
    simp only [Option.bind_eq_some_iff] at placed
    obtain ⟨_, _, placed⟩ := placed
    exact placeCandidate_chunkCounts placed
  · cases chosen

/-- **Today's selection keeps the chunk counts of an address choice.** Without M it keeps the
best retained candidate; with M it keeps the joint selection or its padded trial, which reuses
the selection's counts. Each candidate keeps the counts of its address choice.

Read `selectPlacement_chunkCandidate chosen`.

`crates/binary-jolt-arith/src/family/unified_layout.rs::UnifiedPlan::select_with`,
`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates` -/
theorem selectPlacement_chunkCandidate {logT : ℕ} {pre : Spec.Epoch1.Prefix}
    {capacities : Fin mClassCount → ℕ} {logKBytecode logKRam : ℕ} {placement : Spec.Placement}
    (chosen : Spec.Epoch1.selectPlacement logT pre capacities logKBytecode logKRam =
      some placement) :
    KeepsChoice (chunkCandidates logKBytecode logKRam) placement := by
  unfold Spec.Epoch1.selectPlacement at chosen
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at chosen
  obtain ⟨retained, head, chosen⟩ := chosen
  split at chosen
  · cases chosen
    exact keepsChoice_of_head (fun _ _ placed => placeCandidate_chunkCounts placed) head
  · simp only [Option.bind_eq_some_iff] at chosen
    obtain ⟨_, _, interleaved, interleavedChosen, chosen⟩ := chosen
    have interleavedKeeps := selectInteger_keepsChoice interleavedChosen
    split at chosen
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.bind_some] at chosen
      obtain ⟨separate, separateChosen, chosen⟩ := chosen
      have keeps := selectInteger_keepsChoice separateChosen
      generalize hselected : (if separate.placement.logSheets ≤ interleaved.placement.logSheets
        then separate else interleaved) = selected at chosen
      replace keeps : KeepsChoice (chunkCandidates logKBytecode logKRam) selected.placement := by
        rw [← hselected]
        split
        · exact keeps
        · exact interleavedKeeps
      obtain ⟨choice, mem, bytecode, ram⟩ := keeps
      split at chosen
      · split at chosen
        · have counts := placeCandidate_chunkCounts (by assumption)
          split at chosen <;> cases chosen
          · exact ⟨choice, mem, counts.1.trans bytecode, counts.2.trans ram⟩
          · exact ⟨choice, mem, bytecode, ram⟩
        · cases chosen
          exact ⟨choice, mem, bytecode, ram⟩
      · cases chosen
    · simp only [Option.pure_def, Option.bind_some] at chosen
      have keeps := interleavedKeeps
      obtain ⟨choice, mem, bytecode, ram⟩ := keeps
      split at chosen
      · split at chosen
        · have counts := placeCandidate_chunkCounts (by assumption)
          split at chosen <;> cases chosen
          · exact ⟨choice, mem, counts.1.trans bytecode, counts.2.trans ram⟩
          · exact ⟨choice, mem, bytecode, ram⟩
        · cases chosen
          exact ⟨choice, mem, bytecode, ram⟩
      · cases chosen

variable {outside : OutsidePlacement} {parts : TabledParts}

/-- **The M placement of the placement mirror keeps its base layout or takes a chunk-count
candidate, at every RAM exponent below 256.** On an in-scope configuration the mirror's M step
is today's selection, lifted; the selection keeps the chunk counts of an address choice
(`selectPlacement_chunkCandidate`), and the lift keeps the counts. Outside today's scope the step
is `outside`, and `outsideCandidate` is its property.

The premise `Mirrors.IntegerLayoutCandidate` quantifies over RAM exponents below 256. The
mirror reads the exponent through the byte of the epoch-1 header (`capacityHeader`), so above it
the selection runs at the exponent modulo 256 and the fact fails
(`not_unboundedRamCandidate_placementMirrors`). Header admission passes a byte
(`Mirrors.choosePlacement` at `logKRam.toNat`), so the restriction loses no admitted shape.

Read `placementMirrors_integerLayoutCandidate outsideCandidate`.

`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities`,
`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates` -/
theorem placementMirrors_integerLayoutCandidate
    (outsideCandidate : OutsideLayoutCandidate outside) :
    (placementMirrors outside parts).IntegerLayoutCandidate := by
  intro cfg logT logKRam logKBytecode entries base placement byte placed
  change todayIntegers outside cfg logT logKRam logKBytecode entries base = some placement
    at placed
  unfold todayIntegers at placed
  split at placed
  · obtain ⟨selected, chosen, rfl⟩ := Option.map_eq_some_iff.mp placed
    have ram : (capacityHeader cfg logT logKRam entries).logKRam.toNat = logKRam := by
      simp only [capacityHeader]
      exact Nat.mod_eq_of_lt byte
    unfold Spec.Epoch1.selectedPlacement at chosen
    rw [ram] at chosen
    obtain ⟨choice, mem, bytecode, ramChunks⟩ := selectPlacement_chunkCandidate chosen
    refine Or.inr ⟨choice.1, ?_⟩
    have same : (choice.1, selected.bytecodeChunks, selected.ramChunks) = choice := by
      rw [bytecode, ramChunks]
    exact same ▸ mem
  · exact outsideCandidate _ _ _ _ _ _ _ (Bool.eq_false_iff.mpr ‹_›) placed

/-- An M-only configuration, in today's scope. -/
private def mOnly : Configuration :=
  ⟨true, false, false, false, false, false⟩

/-- A placement with no chunks, no sheets and no rectangles. -/
private def emptyPlacement : _root_.BinaryJoltQed.Full.Placement where
  native := { bytecodeChunks := 0, ramChunks := 0 }
  searched := { bytecodeChunks := 0, ramChunks := 0 }
  pointerDigits := none
  logSheets := 0
  integer := none
  integerPointer := none
  integerSegments := []
  rects := []
  integerRects := []
  classRects := []

/-- **Without the byte bound on the RAM exponent, `Mirrors.IntegerLayoutCandidate` fails at the
placement mirror.** Take the M-only
configuration, a trace exponent of 10, a program-table exponent of 2, no records, a base layout of
no chunks and a RAM exponent of 264. The mirror reads the RAM exponent as the byte 8 and selects
a layout of 8 RAM bits, so of at least one RAM chunk, not the base layout. No pair of at most 12
chunks of at most 5 bits covers 264 bits, so 264 has no chunk-count candidate. The fact holds at
every exponent below 256 (`placementMirrors_integerLayoutCandidate`), which is why the premise
quantifies only over those. -/
theorem not_unboundedRamCandidate_placementMirrors :
    ¬ ∀ cfg logT logKRam logKBytecode entries
      (base placement : _root_.BinaryJoltQed.Full.Placement),
      (placementMirrors outside parts).placeIntegers cfg logT logKRam logKBytecode entries base =
          some placement →
        placement.native = base.native ∨ ∃ key,
          (key, placement.native.bytecodeChunks, placement.native.ramChunks) ∈
            chunkCandidates logKBytecode logKRam := by
  intro candidate
  let header := capacityHeader mOnly 10 264 []
  let native : _root_.BinaryJoltQed.Full.NativeLayout := ⟨1, 2⟩
  have zero : ∑ i, header.integerCapacity i = 0 := by decide
  have one : OneSheet 2 header.logKRam.toNat native := by
    unfold OneSheet
    decide
  have segments : header.prefix.segments = [] := by decide
  have placed := allocate_nil (logT := 10) (leading := fun _ => false) (by decide)
    one.2.2.2.2.2.2
  rw [← segments] at placed
  obtain ⟨best, sheets', rects', bestOne, -, selected, -⟩ := selectedPlacement_least zero one placed
  have empty : chunkCandidates 2 264 = [] := by decide
  rcases candidate mOnly 10 264 2 [] emptyPlacement
      (liftPlacement 10 [] header.prefix.segments.length emptyPlacement
        ⟨best.bytecodeChunks, best.ramChunks, sheets', none, rects'⟩) (by
        change Option.map (liftPlacement 10 [] header.prefix.segments.length emptyPlacement)
          (Spec.Epoch1.selectedPlacement header 2) = _
        rw [selected]
        rfl) with kept | ⟨key, mem⟩
  · have ram := congrArg (·.ramChunks) kept
    simp only [liftPlacement, emptyPlacement] at ram
    exact absurd ram (Nat.pos_iff_ne_zero.mp bestOne.2.2.2.1)
  · rw [empty] at mem
    cases mem

/-- **The placement of an admitted header at the placement mirror passes the layout facts**,
when the M placement outside today's scope keeps its base layout or takes a chunk-count
candidate (`OutsideLayoutCandidate`). On today's configurations the mirror's M step is today's
selection, which keeps the chunk counts of an address choice
(`placementMirrors_integerLayoutCandidate`), and the cycle reduction's context at the
placement's widths needs nothing more (`Shape.HeaderAdmitted.placementLayoutFacts`).
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities`,
`crates/binary-jolt-arith/src/layout.rs::Layout::from_widths` -/
theorem Shape.HeaderAdmitted.placementLayoutFacts_placementMirrors {s : Shape}
    (admitted : s.HeaderAdmitted (placementMirrors outside parts))
    (outsideCandidate : OutsideLayoutCandidate outside) : PlacementLayoutFacts s :=
  admitted.placementLayoutFacts (placementMirrors_integerLayoutCandidate outsideCandidate)

end BinaryJoltQed.Spec.Full.Epoch1
