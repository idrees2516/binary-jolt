import BinaryJoltQed.Piop.Composition.Full.Program.HeaderAtFrame
import BinaryJoltQed.Spec.Proofs.Instance.Admission

/-!
# The placement mirror runs today's allocation

Rust selects the committed placement of an epoch-1 header once. `with_retained_layout` places the
crossing prefix on the best one-sheet native layout, and `with_integer_capacities` then searches
the native layout again jointly with the M records. Two Lean models describe this one allocation:
`Full.Epoch1.Mirrors.choosePlacement`, which keeps the allocator abstract, and
`Spec.Epoch1.selectedPlacement`, today's executable model. `TodaySelectionLaw` states that the
two agree wherever the mirror succeeds on an in-scope configuration.

Today's allocator places each segment in a spare rectangle right of the native columns or in a
sheet that growth adds above the trace rows. So within the size law of the release rows, today's
selected placement passes every clause of today's placement check
(`Spec.Epoch1.placement_of_selection`). Header admission at a placement therefore gives today's
check at its projection, with the selection law as the only premise about the mirror.

## Main definitions

* `TodaySelectionLaw`: the mirror's placement projects to today's selected placement.

## Main results

* `selected_of_selectionLaw`: header admission and the law give today's selection.
* `placementAdmitted_of_selectionLaw`: within the size law, they give today's placement check.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-- **The placement mirror runs the allocation that today's model describes.** For the mirror
`placementMirrors` it holds with no premise (`selectionLaw_placementMirrors`); for an abstract
mirror it is a premise.

Read `TodaySelectionLaw mirrors`: for every in-scope configuration and epoch-1 header whose entries
the configuration enables, if the mirror chooses a placement for the capacity header, then today's
model selects its projection `basePlacement placement`.

The entries must be enabled. Rust's header reader rejects an entry of a disabled family
(`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs::read_header`), and admission
checks it (`Shape.IndexCompatible.records`). Without it the law fails: under RV64I, which has no M,
a header with one MUL entry of capacity 1 makes the mirror skip the M step, while today's model
reserves an M rank.

Both sides model the same Rust calls. Without a crossing family Rust keeps the default layout
and places nothing (`crates/binary-jolt-verifier/src/statement.rs:384-385`); with one it runs the
retained search (`crates/binary-jolt-verifier/src/statement.rs:370-380`,
`crates/binary-jolt-verifier/src/statement.rs:439-452`). With M,
`statement/integer.rs::FamilyDescriptor::with_integer_capacities` runs
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::place` over the
retained layout: zero capacities re-place the prefix on that layout, and otherwise
`crates/binary-jolt-arith/src/family/unified_layout.rs::UnifiedPlan::select_with` searches
the one-sheet layouts of `crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates` again,
then tries the separate advice and the padded ranks. Today's `selectPlacement` follows these steps
over `chunkCandidates`. The law asks only that the two agree where the mirror succeeds; the
projection forgets the searched layout and the binary pointer, which in scope carry no rectangle. -/
def TodaySelectionLaw (mirrors : Full.Epoch1.Mirrors) : Prop :=
  ∀ (cfg : Configuration) (logT logKBytecode : ℕ) (header : Spec.Epoch1.Header cfg logT)
    (placement : _root_.BinaryJoltQed.Full.Placement),
    cfg.InScope = true → header.records.enabled cfg = true →
    mirrors.choosePlacement cfg logT header.logKRam.toNat logKBytecode header.records.reserved =
      some placement →
    Spec.Epoch1.selectedPlacement header logKBytecode = some (basePlacement placement)

variable {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan} {mirrors : Full.Epoch1.Mirrors}

/-- **Header admission and the selection law give today's selection.** Header admission says the
mirror chose the placement for the capacity header, and today's header reads the same exponents
and records at every final PC.

Read `selected_of_selectionLaw selection scope header finalPc`. -/
theorem selected_of_selectionLaw (selection : TodaySelectionLaw mirrors)
    (scope : core.configuration.InScope = true)
    (header : (shapeOf core placement plan).HeaderAdmitted mirrors) (finalPc : UInt64) :
    Spec.Epoch1.selectedPlacement ((shapeOf core placement plan).core.header finalPc)
      core.logKBytecode = some (basePlacement placement) :=
  selection _ _ _ _ _ scope header.records.2 header.placementChosen

/-- The program-table exponent of an admitted shape is from 1 to 28.
`crates/binary-jolt-arith/src/layout.rs::Layout::check_domain` -/
private theorem bytecode_of_headerAdmitted
    (header : (shapeOf core placement plan).HeaderAdmitted mirrors) :
    1 ≤ core.logKBytecode ∧ core.logKBytecode ≤ 28 := by
  have range := header.layout.2
  simp only [_root_.BinaryJoltQed.Full.layoutExponentsAdmitted,
    _root_.BinaryJoltQed.Full.maxLogBytecode, Bool.and_eq_true, decide_eq_true_eq] at range
  exact ⟨range.1.1.1, Nat.le_of_ble_eq_true range.1.1.2⟩

/-- **Within the size law, header admission and the selection law give today's placement check
at the projected placement.** Today's allocator puts every rectangle of its selected placement
at its segment's size, inside the committed rows, right of the native columns or above the trace
rows, and apart from the others. The size law of every release row except the node's bounds the
trace exponent by 28 and the RAM exponent by 31, the range in which that is proved.

Read `placementAdmitted_of_selectionLaw selection scope header trace ram finalPc`.

`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs::general_sizes`,
`crates/binary-jolt-arith/src/family/segments.rs::Placement::spare` -/
theorem placementAdmitted_of_selectionLaw (selection : TodaySelectionLaw mirrors)
    (scope : core.configuration.InScope = true)
    (header : (shapeOf core placement plan).HeaderAdmitted mirrors) (trace : core.logT ≤ 28)
    (ram : core.logKRam.toNat ≤ 31) (finalPc : UInt64) :
    Spec.Epoch1.PlacementAdmitted core.registration
      ((shapeOf core placement plan).core.header finalPc) core.logKBytecode
      (basePlacement placement) :=
  Spec.Epoch1.placement_of_selection header.records.1 header.capacities
    ⟨(Piop.Composition.Full.Program.admitted_trace header.toIndexCompatible).1, trace⟩
    ⟨header.layout.1, ram⟩ (bytecode_of_headerAdmitted header)
    (selected_of_selectionLaw selection scope header finalPc)

end BinaryJoltQed.Spec.Full.Epoch1
