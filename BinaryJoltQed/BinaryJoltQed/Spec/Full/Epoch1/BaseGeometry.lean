import BinaryJoltQed.Spec.Full.Epoch1.Admission
import BinaryJoltQed.Spec.Full.Proofs.Header
import BinaryJoltQed.Spec.Defs.Instance.Admission
import BinaryJoltQed.Spec.Defs.Placement.Epoch1

/-!
# The full placement of today's shape and its compiled geometry

Today's epoch-1 instance is a full shape with a public program and no advice. This module builds
the full placement of today's shape from today's placement. It then proves that today's instance
passes the compiled geometry check on that placement, and that today's crossing prefix is the
full list of crossing segments.

## Main definitions

* `fullRect`: a rectangle of today's placement as a full rectangle.
* `searchedLayout`: the native layout of today's search before the M placement.
* `fullInteger`: the M reservation and the M pointer of today's placement.
* `fullPlacement`: today's placement as a full placement.

## Main results

* `enabled_of_instance`: every record entry of today's instance has an enabled family.
* `binaryFamilies_eq_nil`, `keccakPartitions_eq_nil`: a configuration in scope has no binary
  family and no Keccak partition.
* `boundOf_fullPlacement`: the resources of the full placement fit today's resource counts.
* `geometry_of_instance`: today's instance passes the compiled geometry check.
* `prefix_segments_eq_straddleSegments`: today's crossing prefix is the full crossing segments.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

/-! ### The full placement of today's shape -/

/-- A rectangle of today's placement as a rectangle of the full placement. The two structures have
the same four fields. It is the inverse of `baseRect`. -/
def fullRect (rect : Spec.Rect) : _root_.BinaryJoltQed.Full.Rect :=
  { column := rect.column
    row := rect.row
    logColumns := rect.logColumns
    logRows := rect.logRows }

/-- The native layout of today's search before the M placement. It is the best retained candidate,
or the final layout when the search finds none.

Read `searchedLayout core`. Today's search places the crossing prefix on every candidate layout
and keeps the least one. The M placement may then select another layout. The full placement
records the first choice as its searched layout.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
def searchedLayout (core : Spec.Epoch1.Shape) : _root_.BinaryJoltQed.Full.NativeLayout :=
  let candidates := (chunkCandidates core.logKBytecode core.logKRam.toNat).filterMap fun choice =>
    Spec.Epoch1.placeCandidate core.logT (core.header 0).prefix choice none
  match (candidates.mergeSort Spec.Candidate.before).head? with
  | some best =>
    { bytecodeChunks := best.placement.bytecodeChunks
      ramChunks := best.placement.ramChunks }
  | none =>
    { bytecodeChunks := core.placement.bytecodeChunks
      ramChunks := core.placement.ramChunks }

/-- The M reservation and the M pointer widths of today's placement, `none` without M capacities.

Read `fullInteger core`. The reservation takes the M capacities of the records. Its advice choice
is today's, and it is padded when today's placement has more ranks than reserved records. The
pointer has today's chunk count, balanced over the trace bits.

`statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
def fullInteger (core : Spec.Epoch1.Shape) :
    Option (_root_.BinaryJoltQed.Full.IntegerReservation × List ℕ) :=
  core.placement.integer.bind fun integer =>
    (Full.Epoch1.integerReservation core.records integer.inWord
        (decide (integer.ranks ≠ Full.Epoch1.integerReserved core.records))).map fun reservation =>
      (reservation, Protocol.Layout.balancedWidths core.logT integer.pointerChunks)

/-- The M segments of a full reservation and pointer: the advice segments, then the pointer cells
over the physical ranks. Without M capacities there are none.

`statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
def fullIntegerSegments :
    Option (_root_.BinaryJoltQed.Full.IntegerReservation × List ℕ) → List ℕ
  | some (reservation, widths) =>
    reservation.adviceSegments ++
      Full.pieceExponents (Full.pointerCommittedBits widths) reservation.ranks
  | none => []

/-- Today's placement as a full placement.

* The native layout has today's chunk counts. The searched layout is `searchedLayout core`.
* A shape with a crossing family has a binary pointer of the first searched digit count. No
  binary family reads it on a base configuration.
* The M part is `fullInteger core`.
* Today's rectangles split into the crossing prefix and the M rectangles. There are no Xbigint
  rectangles.

Read `fullPlacement core`. `basePlacement` maps it back to today's placement when today's M ranks
are not padded.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
def fullPlacement (core : Spec.Epoch1.Shape) : _root_.BinaryJoltQed.Full.Placement :=
  let prefixCount := (core.header 0).prefix.segments.length
  { native :=
      { bytecodeChunks := core.placement.bytecodeChunks
        ramChunks := core.placement.ramChunks }
    searched := searchedLayout core
    pointerDigits :=
      if Full.Epoch1.retained core.records then (Full.pointerDigitCounts core.logT).head?
      else none
    logSheets := core.placement.logSheets
    integer := (fullInteger core).map Prod.fst
    integerPointer := (fullInteger core).map Prod.snd
    integerSegments := fullIntegerSegments (fullInteger core)
    rects := (core.placement.rects.take prefixCount).map fullRect
    integerRects := (core.placement.rects.drop prefixCount).map fullRect
    classRects := [] }

/-! ### Checks that today's instance already makes -/

/-- Every record entry of today's instance has a family that the configuration enables.

Read `enabled_of_instance i`. The capacity check admits only types of the registered keys. The
keys of a registration are those of its enabled families.

`descriptor/capacity.rs::RegistrationDescriptor::check_capacities` -/
theorem enabled_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    core.records.enabled core.configuration = true :=
  Full.Epoch1.enabled_of_admitted i.domain.capacities

/-! ### The compiled geometry of the full placement -/

/-- In a configuration in scope, an enabled record entry is not of family `kind` when the
configuration disables `kind`. -/
private theorem family_ne_of_disabled {cfg : Configuration} {entries : Full.Epoch1.RecordEntries}
    (enabled : entries.enabled cfg = true) {kind : Full.FamilyKind}
    (disabled : kind.enabled cfg = false) :
    ∀ entry ∈ entries, entry.type.family ≠ kind := by
  intro entry mem same
  have h := List.all_eq_true.mp enabled entry mem
  rw [same, disabled] at h
  exact Bool.false_ne_true h

/-- An enabled family that the configuration disables has no capacity. -/
private theorem familyCapacity_eq_zero {cfg : Configuration}
    {entries : Full.Epoch1.RecordEntries} (enabled : entries.enabled cfg = true)
    {kind : Full.FamilyKind} (disabled : kind.enabled cfg = false) :
    Full.Epoch1.familyCapacity entries kind = 0 := by
  have empty : entries.filter (·.type.family == kind) = [] := by
    rw [List.filter_eq_nil_iff]
    intro entry mem
    simpa using family_ne_of_disabled enabled disabled entry mem
  simp [Full.Epoch1.familyCapacity, empty]

/-- **A configuration in scope has no Xgf128 or Zbc family.** Every record entry of its records
has an enabled family, and scope disables both binary families.

Read `binaryFamilies_eq_nil scope enabled`. `scope` says the configuration has only M and
Zicclsm. `enabled` says the configuration enables the family of every entry.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::new` -/
theorem binaryFamilies_eq_nil {cfg : Configuration} {entries : Full.Epoch1.RecordEntries}
    (scope : cfg.InScope = true) (enabled : entries.enabled cfg = true) :
    Full.Epoch1.binaryFamilies entries = [] := by
  simp only [Configuration.InScope, Bool.and_eq_true, Bool.not_eq_true'] at scope
  have gf := familyCapacity_eq_zero enabled (kind := .gfMultiply)
    (by simp [Full.FamilyKind.enabled, scope])
  have clmul := familyCapacity_eq_zero enabled (kind := .carrylessMultiply)
    (by simp [Full.FamilyKind.enabled, scope])
  simp [Full.Epoch1.binaryFamilies, gf, clmul]

/-- **A configuration in scope has no Keccak partition.** Read `keccakPartitions_eq_nil scope
enabled`, with the premises of `binaryFamilies_eq_nil`. -/
theorem keccakPartitions_eq_nil {cfg : Configuration} {entries : Full.Epoch1.RecordEntries}
    (scope : cfg.InScope = true) (enabled : entries.enabled cfg = true) :
    Full.Epoch1.keccakPartitions entries = [] := by
  simp only [Configuration.InScope, Bool.and_eq_true, Bool.not_eq_true'] at scope
  have none : ∀ sponge, entries.get (.keccak sponge) = none := by
    intro sponge
    rw [Full.Epoch1.RecordEntries.get, List.find?_eq_none]
    intro entry mem same
    have family : entry.type.family = .keccak := by
      rw [eq_of_beq same]; rfl
    exact family_ne_of_disabled enabled (kind := .keccak)
      (by simp [Full.FamilyKind.enabled, scope]) entry mem family
  simp [Full.Epoch1.keccakPartitions, none]

/-- The pointer and port charges of the full placement: in scope only the M pointer, with
today's digit widths. -/
private theorem chargesOf_fullPlacement {core : Spec.Epoch1.Shape}
    (scope : core.configuration.InScope = true)
    (enabled : core.records.enabled core.configuration = true) :
    ∃ charges, Full.Epoch1.chargesOf (fullPlacement core) core.configuration core.logT
        core.logKRam.toNat core.logKBytecode core.records = some charges ∧
      charges.coefficientEntries ≤ (core.placement.integer.map fun integer =>
        ((Protocol.Layout.balancedWidths core.logT integer.pointerChunks).map (2 ^ ·)).sum).getD 0 ∧
      charges.pointerReadEntries ≤ core.placement.pointerReadEntries core.logT := by
  have pointer : (fullPlacement core).integerPointer = (fullInteger core).map Prod.snd := rfl
  unfold Full.Epoch1.chargesOf
  rw [keccakPartitions_eq_nil scope enabled, binaryFamilies_eq_nil scope enabled, pointer]
  rcases hpd : (fullPlacement core).pointerDigits with _ | d <;>
    rcases hI : core.placement.integer with _ | integer <;>
    simp [fullInteger, hI, Spec.Placement.pointerReadEntries] <;>
    cases Full.Epoch1.integerReservation core.records integer.inWord
      (decide (integer.ranks ≠ Full.Epoch1.integerReserved core.records)) <;>
    simp [Full.PortCharges.add, Full.integerPointerCharges, Protocol.Layout.balancedWidths]

/-- **The resources of the full placement fit today's resource counts.** The tiles are today's
rectangles. The expanded coefficients and pointer reads are at most today's counts.

Read `boundOf_fullPlacement scope enabled`. The full count adds the charges of the binary
pointer, the M pointer and the Keccak ports. In scope only the M pointer is present, and it
has today's digit widths. The full M pointer is absent when no M capacity is positive, so the
two counts agree up to that case.

`crates/binary-jolt-verifier/src/admission/bounds.rs::CompilationBound::staged` -/
theorem boundOf_fullPlacement {core : Spec.Epoch1.Shape}
    (scope : core.configuration.InScope = true)
    (enabled : core.records.enabled core.configuration = true) :
    ∃ bound, Full.Epoch1.boundOf (fullPlacement core) core.configuration core.logT
        core.logKRam.toNat core.logKBytecode core.records = some bound ∧
      bound.tiles = core.placement.rects.length ∧
      bound.coefficientEntries ≤
        core.placement.expandedCoefficients core.logT core.logKBytecode core.logKRam.toNat ∧
      bound.pointerReadEntries ≤ core.placement.pointerReadEntries core.logT := by
  obtain ⟨charges, h, coefficients, reads⟩ := chargesOf_fullPlacement scope enabled
  refine ⟨_, by simp only [Full.Epoch1.boundOf, h]; rfl, ?_, ?_, reads⟩
  · simp only [Full.Placement.allRects, fullPlacement, List.length_append, List.length_map,
      List.length_take, List.length_drop, List.length_nil]
    omega
  · simp only [Spec.Placement.expandedCoefficients]
    exact Nat.add_le_add (le_of_eq rfl) coefficients

/-- The full placement has today's native sheet count. -/
theorem fullPlacement_nativeLogSheets (core : Spec.Epoch1.Shape) :
    (fullPlacement core).native.logSheets core.logKBytecode core.logKRam.toNat =
      core.placement.nativeLogSheets core.logKBytecode core.logKRam.toNat := by
  simp [Full.NativeLayout.logSheets, Spec.Placement.nativeLogSheets, Full.clog2_eq_clog,
    Full.NativeLayout.usedColumns, Full.NativeLayout.widths, Spec.Placement.widths, fullPlacement,
    Protocol.Layout.width]

/-- The registration's resource caps are within the global compilation caps. -/
private theorem caps_valid {r : Full.Epoch1.Registration} (valid : r.Valid) :
    r.caps.tiles ≤ Full.maxCompilationTiles ∧
      r.caps.expandedCoefficients ≤ Full.maxCoefficientEntries ∧
      r.caps.pointerReadEntries ≤ Full.maxPointerReadEntries := by
  simp only [Full.Epoch1.Registration.Valid, Full.Epoch1.Registration.valid,
    Bool.and_eq_true] at valid
  have caps := valid.1.2
  simp only [Full.ResourceCaps.valid, Bool.and_eq_true, decide_eq_true_eq] at caps
  exact ⟨caps.1.1, caps.1.2, caps.2⟩

/-- **Today's instance passes the compiled geometry check on its full placement.** The native
sheets, digits, committed rows and resources are today's, which `PublicDomain` checks.

Read `geometry_of_instance i`. The global caps follow from the registration's caps, which
`RegistrationDescriptor::new` bounds by them.

`descriptor/domain.rs::RegistrationDescriptor::check_compiled_geometry` -/
theorem geometry_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    geometryAdmitted core.registration core.logT core.logKRam.toNat core.logKBytecode
      core.records (fullPlacement core) = true := by
  obtain ⟨bound, h, tiles, coefficients, reads⟩ :=
    boundOf_fullPlacement i.scope (enabled_of_instance i)
  obtain ⟨tilesMax, coefficientsMax, readsMax⟩ := caps_valid i.domain.valid
  have domain := i.domain
  unfold geometryAdmitted
  rw [h]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Full.CompilationBound.staged]
  refine ⟨⟨⟨?_, ?_⟩, domain.committed⟩, ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · rw [fullPlacement_nativeLogSheets]
    exact domain.nativeSheets
  · refine List.all_eq_true.mpr fun xs mem => ?_
    obtain ⟨count, width⟩ := domain.digits xs mem
    simpa [List.all_eq_true] using ⟨count, width⟩
  all_goals
    have := domain.tiles
    have := domain.coefficients
    have := domain.reads
    omega

/-! ### The crossing segments -/

/-- **Today's dyadic spans are the full capacity spans.** Both list the set bits of `n`, largest
first. Today's list runs over `Nat.size n` bits, the full one over `bitWidth n`, which agree.

`crates/binary-jolt-arith/src/family/capacity.rs::spans` -/
theorem dyadicSpans_eq_capacitySpans (n : ℕ) : Spec.dyadicSpans n = Full.capacitySpans n := by
  simp [Spec.dyadicSpans, Full.capacitySpans, Full.bitWidth_eq_size]

/-- **Today's crossing prefix is the full list of crossing segments.** Both list the loads, then
the stores. Each segment offset expands over the spans of the family's capacity.

Read `prefix_segments_eq_straddleSegments core pc`. The prefix does not depend on the final PC.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/retained.rs::build_straddles` -/
theorem prefix_segments_eq_straddleSegments (core : Spec.Epoch1.Shape) (pc : UInt64) :
    (core.header pc).prefix.segments =
      Full.Epoch1.straddleSegments core.logT core.logKRam.toNat core.records := by
  have load : (Spec.StraddleFamily.load == Spec.StraddleFamily.store) = false := by decide
  simp [load, Spec.Epoch1.Header.prefix, Spec.StraddleFamily.all, Spec.Epoch1.Header.straddlePrefix,
    Spec.Epoch1.straddleSegments, Full.Epoch1.straddleSegments, Spec.Epoch1.Shape.header,
    Spec.Epoch1.Header.familyReserved, dyadicSpans_eq_capacitySpans, Full.Epoch1.straddleKind]

end BinaryJoltQed.Spec.Full.Epoch1
