import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.PlacedContext
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.DefaultWidths
import BinaryJoltQed.Piop.Integer.Records.Proofs.PointerDigits

/-!
# The placement's widths pass the layout facts

The cycle reduction reads the layout that the record placement selects, so its context needs the
layout facts of the placement's widths: Rust's per-width checks, one sheet, and the sums. Header
admission already checks the chunk counts of the selected layout. The remaining fact is that the
layout occupies one sheet, and each step of Rust's placement keeps that:

* `check_layout` takes a pair of `chunk_count_candidates`, whose indicators fit one sheet.
* The retained search skips every layout of more than one sheet.
* The M and Xbigint placement keeps its base layout or takes a pair of
  `chunk_count_candidates`. The Lean placement leaves this step as a parameter of the mirrors,
  so the fact is a premise, `Mirrors.IntegerLayoutCandidate`.

`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedChoices::choose`,
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::place`

## Main definitions

* `Mirrors.IntegerLayoutCandidate`: the M and Xbigint placement keeps its base layout or takes a
  chunk-count candidate.

## Main results

* `NativeLayout.layoutFacts`: admitted chunk counts in one sheet pass the layout facts.
* `Mirrors.selectRetained_logSheets`: the retained search selects a layout of one sheet.
* `Shape.HeaderAdmitted.placementLayoutFacts`: the placement of an admitted header passes the
  layout facts.
* `Shape.HeaderAdmitted.placementLayoutFacts_of_plain`: the same without M and Xbigint, with no
  premise on the mirrors.
-/

namespace BinaryJoltQed.Full

open Protocol.Layout (balancedWidths)

/-- An admitted chunk count is positive. -/
theorem chunkCountAdmitted_pos {bits count : ℕ} (admitted : chunkCountAdmitted bits count = true) :
    0 < count := by
  simp only [chunkCountAdmitted, Bool.and_eq_true, decide_eq_true_eq] at admitted
  exact admitted.1.1.1

/-- **An admitted chunk count passes Rust's per-width checks.** With `count` chunks, at most
`bits` and twelve, and `bits` at most six bits per chunk, the balanced digits number from one to
twelve and each is one to six bits wide.
`crates/binary-jolt-arith/src/layout.rs::Layout::from_widths` -/
theorem widthListChecked_of_admitted {bits count : ℕ}
    (admitted : chunkCountAdmitted bits count = true) :
    Exec.WidthList.Checked (balancedWidths bits count) := by
  simp only [chunkCountAdmitted, Bool.and_eq_true, decide_eq_true_eq] at admitted
  obtain ⟨⟨⟨pos, le⟩, few⟩, wide⟩ := admitted
  simp only [maxChunks, maxExecutionChunkBits] at few wide
  have length : (balancedWidths bits count).length = count := by
    simp only [balancedWidths, List.length_map, List.length_range]
  refine ⟨fun empty => by rw [empty, List.length_nil] at length; omega, by omega, ?_⟩
  intro w mem
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 mem
  have low : 0 < bits / count := Nat.div_pos le pos
  have high : bits / count ≤ 6 := Nat.div_le_of_le_mul wide
  have split := Nat.div_add_mod bits count
  split
  · have narrow : count * (bits / count) < count * 6 := by omega
    have := Nat.lt_of_mul_lt_mul_left narrow
    omega
  · omega

/-- **A native layout of no sheet exponent occupies one sheet.** Its sheet exponent rounds the
used columns up to sheets, so it is zero only when they fit one sheet.
`crates/binary-jolt-arith/src/layout.rs::Layout::log_sheets` -/
theorem NativeLayout.admissible_of_logSheets {native : NativeLayout} {b a : ℕ}
    (sheet : native.logSheets b a = 0) : Protocol.Layout.Admissible (native.widths b a) := by
  unfold NativeLayout.logSheets clog2 bitWidth NativeLayout.usedColumns at sheet
  unfold Protocol.Layout.Admissible
  unfold Protocol.Layout.width at sheet ⊢
  split at sheet <;> omega

/-- **Admitted chunk counts in one sheet pass the layout facts.** Their balanced widths pass
Rust's per-width checks and sum to the exponents.
`crates/binary-jolt-arith/src/layout.rs::Layout::from_widths` -/
theorem NativeLayout.layoutFacts {native : NativeLayout} {b a : ℕ}
    (counts : chunkCountAdmitted b native.bytecodeChunks = true ∧
      chunkCountAdmitted a native.ramChunks = true)
    (sheet : Protocol.Layout.Admissible (native.widths b a)) :
    Verifier.LayoutFacts b a (native.widths b a) :=
  ⟨⟨widthListChecked_of_admitted counts.1, widthListChecked_of_admitted counts.2⟩, sheet,
    Protocol.Layout.balancedWidths_sum _ _ (chunkCountAdmitted_pos counts.2),
    Protocol.Layout.balancedWidths_sum _ _ (chunkCountAdmitted_pos counts.1)⟩

/-- **The default native layout occupies one sheet**: it is a chunk-count candidate.
`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates` -/
theorem NativeLayout.admissible_of_default {b a : ℕ} {native : NativeLayout}
    (chosen : NativeLayout.default b a = some native) :
    Protocol.Layout.Admissible (native.widths b a) := by
  obtain ⟨_, mem⟩ := NativeLayout.mem_candidates_of_default chosen
  exact admissible_of_candidate mem

namespace Epoch1

open BinaryJoltQed.Bytecode (Configuration)

/-- A fold in `Option` keeps an invariant that each step keeps. -/
private theorem foldlM_invariant {α β : Type} (P : β → Prop) {f : β → α → Option β} :
    ∀ {l : List α}, (∀ b a, a ∈ l → P b → ∀ b', f b a = some b' → P b') →
      ∀ {b r : β}, P b → l.foldlM f b = some r → P r
  | [], _, _, _, start, done => by
    rw [List.foldlM_nil] at done
    cases done
    exact start
  | a :: l, step, b, r, start, done => by
    rw [List.foldlM_cons] at done
    obtain ⟨b', first, rest⟩ := Option.bind_eq_some_iff.1 done
    exact foldlM_invariant P (fun c x mem => step c x (List.mem_cons_of_mem a mem))
      (step b a List.mem_cons_self start b' first) rest

/-- **The retained search selects a layout of one sheet.** It tries only the layouts whose sheet
exponent is zero, and every candidate it keeps has its layout.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedChoices::choose` -/
theorem Mirrors.selectRetained_logSheets {mirrors : Mirrors} {cfg : Configuration}
    {logT a b : ℕ} {entries : RecordEntries} {placement : Placement}
    (chosen : mirrors.selectRetained cfg logT a b entries = some placement) :
    placement.native.logSheets b a = 0 := by
  unfold Mirrors.selectRetained at chosen
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at chosen
  obtain ⟨found, folded, least⟩ := chosen
  obtain ⟨c, mem, rfl⟩ := Option.map_eq_some_iff.1 least
  refine foldlM_invariant (fun found : List (List ℕ × Placement) =>
    ∀ c ∈ found, c.2.native.logSheets b a = 0) ?_ (fun _ none => by cases none) folded c
    (leastBy_mem _ mem)
  intro found native mem_native inv found' inner
  have sheet : native.logSheets b a = 0 := by
    obtain ⟨_, _, row⟩ := List.mem_flatMap.1 mem_native
    obtain ⟨_, _, eq⟩ := List.mem_filterMap.1 row
    split at eq
    · rename_i kept
      cases eq
      simp only [Bool.and_eq_true, beq_iff_eq] at kept
      exact kept.2
    · cases eq
  refine foldlM_invariant (fun found : List (List ℕ × Placement) =>
    ∀ c ∈ found, c.2.native.logSheets b a = 0) ?_ inv inner
  intro found digits _ inv found' step
  split at step
  · split at step
    · cases step
      exact inv
    · cases step
  · split at step
    · cases step
      exact inv
    · split at step
      · cases step
        exact inv
      · cases step
        intro c mem
        rcases List.mem_append.1 mem with old | new
        · exact inv c old
        · rw [List.mem_singleton] at new
          subst new
          exact sheet

/-- **The M and Xbigint placement keeps its base layout or takes a chunk-count candidate.**

Unproved: it is a fact about Rust's record placement, which `Mirrors.placeIntegers` leaves as a
parameter. `RecordPlacement::with_native_entries` keeps the base layout when no M record has
advice, and otherwise returns the layout of the selected plan. `UnifiedPlan::select_with` keeps
the base layout when it has more than one sheet, and otherwise builds its layout with
`with_read_address_counts` from a pair of `chunk_count_candidates`; the padded replacement
keeps that layout. The M placement calls it from `with_integer_capacities`, and the Xbigint
placement from `place_classes`, which keeps the base layout without M.

The RAM exponent is a byte: header admission passes the header's byte (`logKRam.toNat`), and a
mirror may read the exponent through it, as the placement mirror does, so at 256 or more the fact
need not hold. At the placement mirror it holds on today's configurations, and outside them it is
the premise `OutsideLayoutCandidate` (`placementMirrors_integerLayoutCandidate`).
`crates/binary-jolt-arith/src/integer/placement.rs:138` (no advice: `base.clone()`),
`crates/binary-jolt-arith/src/integer/placement.rs:181` (`selected.layout`),
`crates/binary-jolt-arith/src/family/unified_layout.rs::UnifiedPlan::select_with`,
`family/unified_layout.rs::UnifiedPlan::select_full` (the candidates of `select_full`),
`crates/binary-jolt-arith/src/family/unified_layout/incremental.rs:213` (the candidates of the
incremental search), `statement/integer.rs::FamilyDescriptor::with_integer_capacities`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::place_classes` -/
def Mirrors.IntegerLayoutCandidate (mirrors : Mirrors) : Prop :=
  ∀ cfg logT logKRam logKBytecode entries (base placement : Placement), logKRam < 2 ^ 8 →
    mirrors.placeIntegers cfg logT logKRam logKBytecode entries base = some placement →
      placement.native = base.native ∨ ∃ key,
        (key, placement.native.bytecodeChunks, placement.native.ramChunks) ∈
          Verifier.chunkCandidates logKBytecode logKRam

/-- **The empty placement takes the default native layout.** Without retained families,
`placeEmpty` keeps the chunk counts of `NativeLayout.default`.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem Mirrors.placeEmpty_native {mirrors : Mirrors} {cfg : Configuration}
    {logT logKRam logKBytecode : ℕ} {placement : Placement}
    (placed : mirrors.placeEmpty cfg logT logKRam logKBytecode = some placement) :
    NativeLayout.default logKBytecode logKRam = some placement.native := by
  unfold Mirrors.placeEmpty at placed
  cases chosen : NativeLayout.default logKBytecode logKRam with
  | none => simp [chosen] at placed
  | some native =>
    simp only [chosen, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at placed
    obtain ⟨_, _, _, _, built⟩ := placed
    cases built
    rfl

/-- **The placement before M and Xbigint occupies one sheet**: the retained search's layout or
the default layout.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem Mirrors.placeRetained_admissible {mirrors : Mirrors} {cfg : Configuration}
    {logT a b : ℕ} {entries : RecordEntries} {placement : Placement}
    (chosen : mirrors.placeRetained cfg logT a b entries = some placement) :
    Protocol.Layout.Admissible (placement.native.widths b a) := by
  unfold Mirrors.placeRetained at chosen
  split at chosen
  · exact NativeLayout.admissible_of_logSheets (Mirrors.selectRetained_logSheets chosen)
  · exact NativeLayout.admissible_of_default (Mirrors.placeEmpty_native chosen)

/-- **The selected placement occupies one sheet**, when the M and Xbigint placement keeps its
base layout or takes a chunk-count candidate, at a RAM exponent below 256.
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
theorem Mirrors.choosePlacement_admissible {mirrors : Mirrors}
    (integers : mirrors.IntegerLayoutCandidate) {cfg : Configuration} {logT a b : ℕ}
    (byte : a < 2 ^ 8) {entries : RecordEntries} {placement : Placement}
    (chosen : mirrors.choosePlacement cfg logT a b entries = some placement) :
    Protocol.Layout.Admissible (placement.native.widths b a) := by
  unfold Mirrors.choosePlacement at chosen
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at chosen
  obtain ⟨_, _, base, retained, placed⟩ := chosen
  have one := Mirrors.placeRetained_admissible retained
  split at placed
  · rcases integers _ _ _ _ _ _ _ byte placed with kept | ⟨_, mem⟩
    · rw [kept]
      exact one
    · exact admissible_of_candidate mem
  · cases placed
    exact one

/-- **Without M and Xbigint the selected placement occupies one sheet**: it is the placement
before M and Xbigint.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem Mirrors.choosePlacement_admissible_of_plain {mirrors : Mirrors} {cfg : Configuration}
    (plain : (cfg.m || cfg.xbigint) = false) {logT a b : ℕ} {entries : RecordEntries}
    {placement : Placement}
    (chosen : mirrors.choosePlacement cfg logT a b entries = some placement) :
    Protocol.Layout.Admissible (placement.native.widths b a) := by
  unfold Mirrors.choosePlacement at chosen
  simp only [plain, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at chosen
  obtain ⟨_, _, base, retained, placed⟩ := chosen
  cases placed
  exact Mirrors.placeRetained_admissible retained

end Epoch1

end BinaryJoltQed.Full

namespace BinaryJoltQed.Spec.Full.Epoch1

/-- **The placement of an admitted header passes the layout facts**, when the M and Xbigint
placement keeps its base layout or takes a chunk-count candidate. Admission checks the chunk
counts of the selected layout, and the selection keeps one sheet at every step: the default
layout and the retained search by their definitions, the M and Xbigint placement by the premise.
So the cycle reduction's context at the placement's widths (`Instance.placedContext`) needs no
layout premise beyond `integers`.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities`,
`crates/binary-jolt-arith/src/layout.rs::Layout::from_widths` -/
theorem Shape.HeaderAdmitted.placementLayoutFacts
    {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors} {s : Shape}
    (admitted : s.HeaderAdmitted mirrors) (integers : mirrors.IntegerLayoutCandidate) :
    PlacementLayoutFacts s :=
  _root_.BinaryJoltQed.Full.NativeLayout.layoutFacts admitted.placementValid.nativeCounts
    (_root_.BinaryJoltQed.Full.Epoch1.Mirrors.choosePlacement_admissible integers
      (UInt8.toNat_lt _) admitted.placementChosen)

/-- **The placement of an admitted header without M and Xbigint passes the layout facts**, with
no premise on the mirrors: the default layout and the retained search select one sheet by
their definitions.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem Shape.HeaderAdmitted.placementLayoutFacts_of_plain
    {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors} {s : Shape}
    (admitted : s.HeaderAdmitted mirrors) (noM : s.configuration.m = false)
    (noXbigint : s.configuration.xbigint = false) : PlacementLayoutFacts s :=
  _root_.BinaryJoltQed.Full.NativeLayout.layoutFacts admitted.placementValid.nativeCounts
    (_root_.BinaryJoltQed.Full.Epoch1.Mirrors.choosePlacement_admissible_of_plain
      (by rw [noM, noXbigint]; rfl) admitted.placementChosen)

end BinaryJoltQed.Spec.Full.Epoch1
