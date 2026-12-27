import BinaryJoltQed.Piop.Composition.Full.Embedding.Projection
import BinaryJoltQed.Piop.Composition.Full.Program.HeaderAtFrame

/-!
# An admitted full statement has the native layout of its exponents

Rust's `check_layout` builds the chunk widths of the native layout from the program-table and RAM
exponents alone, for every configuration, and checks them. The full frame records that check
(`Frame.nativeLayout`), and the instance ties the frame's exponents to the shape's. So the
frame's widths are `layoutOf` of the shape's exponents, they pass the layout facts, and with
shape admission they lie in the exponent range. These are the fields `widths`, `layout` and
`trace` of `Instance.Projects`; the plain flags give its field `scope`.

The widths here are the native widths. A record placement may select other chunk counts for the
committed table: the M placement (`crates/binary-jolt-verifier/src/statement/integer.rs:81`) and
the retained search (`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs:742`)
replace the layout, and the cycle reduction reads the replaced one.

## Main results

* `Instance.layoutOf_eq`, `Instance.layoutFacts`, `Instance.exponentRange`,
  `Instance.logT_le`: what every admitted full statement gives.
* `Instance.projects_widths`, `Instance.projects_layout`, `Instance.projects_trace`,
  `Instance.projects_scope`: the four fields of `Instance.Projects` at a plain shape.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Verifier
open Protocol (ExponentRange)
open BinaryJoltQed.Full (InstructionSet fullSet)

namespace Instance

section Any

variable {I : InstructionSet} {oracle : CommittedOracle I} {s : Shape} (x : Instance I oracle s)

/-- **The frame's widths are the native layout of the shape's exponents.** `check_layout`
builds them from the program-table and RAM exponents, which the instance fixes to the shape's.
`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-arith/src/layout.rs::Layout::new_with_configuration` -/
theorem layoutOf_eq : layoutOf s.logKBytecode s.logKRam.toNat = some x.frame.widths := by
  have native := x.frame.nativeLayout.1
  rw [show x.frame.metadata.logKBytecode = s.logKBytecode from x.bytecodeExponent,
    show Protocol.Tables.logKRam x.frame.widths = s.logKRam.toNat from x.ramExponent] at native
  exact native

/-- **The frame's widths pass the layout facts at the shape's exponents**: Rust's per-width
checks, one sheet, and the sums.
`crates/binary-jolt-arith/src/layout.rs::Layout::from_widths` -/
theorem layoutFacts : LayoutFacts s.logKBytecode s.logKRam.toNat x.frame.widths := by
  have facts := x.frame.nativeLayout.2
  rw [show x.frame.metadata.logKBytecode = s.logKBytecode from x.bytecodeExponent,
    show Protocol.Tables.logKRam x.frame.widths = s.logKRam.toNat from x.ramExponent] at facts
  exact facts

include x in
/-- **The trace exponent is at most 31.** The registration admits it.
`crates/binary-jolt-arith/src/trace_exponent.rs::TraceExponent::try_from` -/
theorem logT_le : s.logT ≤ 31 :=
  (Piop.Composition.Full.Program.admitted_trace x.admitted).2

/-- **The frame's widths are in the exponent range**: the trace exponent from 1 to 32, the RAM
exponent from 5 to 32 and the program-table exponent from 1 to 28.
`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-arith/src/layout.rs::Layout::check_domain` -/
theorem exponentRange : ExponentRange s.logT x.frame.widths := by
  obtain ⟨-, -, ram, bytecode⟩ := x.layoutFacts
  have trace := Piop.Composition.Full.Program.admitted_trace x.admitted
  obtain ⟨low, exponents⟩ := x.admitted.layout
  simp only [_root_.BinaryJoltQed.Full.layoutExponentsAdmitted, Bool.and_eq_true,
    decide_eq_true_eq] at exponents
  simp only [_root_.BinaryJoltQed.Full.minLogRam, _root_.BinaryJoltQed.Full.maxLogBytecode,
    _root_.BinaryJoltQed.Full.maxLogKRam, _root_.BinaryJoltQed.Full.logTMax] at low exponents trace
  refine ⟨⟨trace.1, by omega⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

end Any

section Plain

variable {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
  {oracle : CommittedOracle (fullSet core.configuration)}
  (x : Instance (fullSet core.configuration) oracle (shapeOf core placement plan))

/-- **The field `widths` of `Instance.Projects` holds**: the frame's widths are those that Rust's
layout selects for the two exponents. -/
theorem projects_widths : layoutOf core.logKBytecode core.logKRam.toNat = some x.frame.widths :=
  x.layoutOf_eq

/-- **The field `layout` of `Instance.Projects` holds**: the exponent range and the layout facts
of `admitLayout`. -/
theorem projects_layout : ExponentRange core.logT x.frame.widths ∧
    LayoutFacts core.logKBytecode core.logKRam.toNat x.frame.widths :=
  ⟨x.exponentRange, x.layoutFacts⟩

include x in
/-- **The field `trace` of `Instance.Projects` holds**: the proof decoder's trace bound. -/
theorem projects_trace : core.logT ≤ 31 :=
  x.logT_le

/-- **The field `scope` of `Instance.Projects` holds at a plain configuration**: Zbc, Xgf128,
Xkeccak and Xbigint are off, so the configuration is in today's scope. -/
theorem projects_scope
    (flags : core.configuration.zbc = false ∧ core.configuration.xgf128 = false ∧
      core.configuration.xkeccak = false ∧ core.configuration.xbigint = false) :
    core.configuration.InScope = true :=
  inScope_of_baseConfiguration flags

end Plain

end Instance

end BinaryJoltQed.Spec.Full.Epoch1
