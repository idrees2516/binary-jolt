import BinaryJoltQed.Piop.Composition.Full.Embedding.Mirror.Geometry

/-!
# The selection law at the placement mirror

`TodaySelectionLaw` says that the placement mirror selects today's placement on every in-scope
configuration. At `placementMirrors` it splits in two.

* With M, the mirror's M step is today's selected placement, lifted to a full placement, and the
  lift projects back (`basePlacement_liftPlacement`).
* Without M, the mirror's placement is the retained placement, which `Mirrors.selectRetained`
  searches over the one-sheet layouts with the least key, and today's model keeps the best
  candidate of its search over `chunkCandidates`. `RetainedSelection` states that the two agree.

## Main definitions

* `RetainedSelection`: without M, the mirror's retained placement projects to today's selection.

## Main results

* `todaySelectionLaw_placementMirrors`: the retained agreement gives the selection law.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-- **Without M, the retained placement of a mirror projects to today's selected placement.**

Read `RetainedSelection mirrors`: for every in-scope configuration without M and every epoch-1
header whose entries it enables, if the mirror's retained placement of the capacity header is
`base`, then today's model selects `basePlacement base`.

Both sides model Rust's retained search
(`stages/link/binary/descriptor.rs::RetainedChoices::choose`) and, with no retained family, the
default layout (`crates/binary-jolt-verifier/src/statement.rs:384-385`). -/
def RetainedSelection (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) : Prop :=
  ∀ (cfg : Configuration) (logT logKBytecode : ℕ) (header : Spec.Epoch1.Header cfg logT)
    (base : _root_.BinaryJoltQed.Full.Placement),
    cfg.InScope = true → header.records.enabled cfg = true → cfg.m = false →
    mirrors.placeRetained cfg logT header.logKRam.toNat logKBytecode header.records.reserved =
      some base →
    Spec.Epoch1.selectedPlacement header logKBytecode = some (basePlacement base)

variable {outside : OutsidePlacement} {parts : TabledParts}

/-- **The retained agreement gives the selection law at the placement mirror.** With M the
mirror's M step lifts today's selected placement of the capacity header, which is today's
selection at the proof header (`selectedPlacement_capacityHeader`), and the lift projects back
(`basePlacement_liftPlacement`). Without M the mirror keeps the retained placement, and
`retained` applies.

Read `todaySelectionLaw_placementMirrors retained`.

`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
theorem todaySelectionLaw_placementMirrors
    (retained : RetainedSelection (placementMirrors outside parts)) :
    TodaySelectionLaw (placementMirrors outside parts) := by
  intro cfg logT logKBytecode header placement scope enabled chosen
  simp only [_root_.BinaryJoltQed.Full.Epoch1.Mirrors.choosePlacement, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at chosen
  obtain ⟨_, _, base, placed, chosen⟩ := chosen
  have xbigint : cfg.xbigint = false := by
    cases h : cfg.xbigint
    · rfl
    · simp [Configuration.InScope, h] at scope
  cases m : cfg.m with
  | false =>
    rw [m, xbigint] at chosen
    obtain rfl := Option.some.inj chosen
    exact retained cfg logT logKBytecode header base scope enabled m placed
  | true =>
    rw [m] at chosen
    change todayIntegers outside cfg logT header.logKRam.toNat logKBytecode
      header.records.reserved base = some placement at chosen
    simp only [todayIntegers, scope, ↓reduceIte] at chosen
    obtain ⟨selection, selected, rfl⟩ := Option.map_eq_some_iff.mp chosen
    rw [← selectedPlacement_capacityHeader header logKBytecode, selected,
      basePlacement_liftPlacement (entries := header.records.reserved) selected]

end BinaryJoltQed.Spec.Full.Epoch1
