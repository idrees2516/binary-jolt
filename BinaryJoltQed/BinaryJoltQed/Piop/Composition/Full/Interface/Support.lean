import BinaryJoltQed.Spec.Full.Epoch1.Shape

/-!
# Which shapes a proof covers so far

The full verifier is defined once for all 64 configurations, for public and committed programs,
with or without advice. The soundness proof widens in steps. Each step turns on one more
feature: committed programs, advice, Zbc, Xgf128, Xkeccak or Xbigint.

`SupportFlags` records which of these features a proof covers. `SupportedShape f s` says that
the shape `s` uses only covered features. A proof stated under `SupportedShape f` holds for
those shapes. M and Zicclsm have no flag: today's epoch-1 proofs already cover them.

## Main definitions

* `SupportFlags`: one switch per feature that the proof may not cover yet.
* `SupportedShape`: a shape uses only the covered features.
* `SupportFlags.all`: every feature is covered.
* `SupportFlags.Le`: one set of flags covers no more than another.

## Main results

* `SupportedShape.mono`: a shape that fewer flags support is supported by more flags.
* `supportedShape_all`: with every flag on, every shape is supported.
-/

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape)

/-- **The features that a proof covers.** Each switch that is `true` lets the proof cover
shapes that use the feature. A `false` switch forces the feature off.

* `committed`: programs committed by key, not only public programs.
* `advice`: an untrusted advice region.
* `zbc`, `xgf128`, `xkeccak`, `xbigint`: the four add-ons beyond M and Zicclsm.

`crates/binary-jolt-arith/src/configuration.rs::Addon` -/
structure SupportFlags where
  /-- Committed programs are covered. -/
  committed : Bool
  /-- An advice region is covered. -/
  advice : Bool
  /-- The add-on Zbc is covered. -/
  zbc : Bool
  /-- The add-on Xgf128 is covered. -/
  xgf128 : Bool
  /-- The add-on Xkeccak is covered. -/
  xkeccak : Bool
  /-- The add-on Xbigint is covered. -/
  xbigint : Bool
  deriving DecidableEq, Repr

/-- **The shape uses only covered features.** Each conjunct reads: if the shape uses the
feature, then the flag covers it. -/
def SupportedShape (f : SupportFlags) (s : Shape) : Prop :=
  (s.program.mode = .committed → f.committed = true) ∧
  (s.advice.isSome = true → f.advice = true) ∧
  (s.configuration.zbc = true → f.zbc = true) ∧
  (s.configuration.xgf128 = true → f.xgf128 = true) ∧
  (s.configuration.xkeccak = true → f.xkeccak = true) ∧
  (s.configuration.xbigint = true → f.xbigint = true)

namespace SupportFlags

/-- **Every feature is covered.** The final theorem uses these flags. -/
def all : SupportFlags :=
  ⟨true, true, true, true, true, true⟩

/-- **The flags `f` cover no more than the flags `g`.** Each switch on in `f` is on in `g`. -/
def Le (f g : SupportFlags) : Prop :=
  (f.committed = true → g.committed = true) ∧ (f.advice = true → g.advice = true) ∧
  (f.zbc = true → g.zbc = true) ∧ (f.xgf128 = true → g.xgf128 = true) ∧
  (f.xkeccak = true → g.xkeccak = true) ∧ (f.xbigint = true → g.xbigint = true)

end SupportFlags

/-- **More flags support more shapes.** A shape that `f` supports is supported by any `g` that
covers at least what `f` covers. -/
theorem SupportedShape.mono {f g : SupportFlags} {s : Shape} (le : f.Le g)
    (h : SupportedShape f s) : SupportedShape g s :=
  ⟨le.1 ∘ h.1, le.2.1 ∘ h.2.1, le.2.2.1 ∘ h.2.2.1, le.2.2.2.1 ∘ h.2.2.2.1,
    le.2.2.2.2.1 ∘ h.2.2.2.2.1, le.2.2.2.2.2 ∘ h.2.2.2.2.2⟩

/-- **With every flag on, every shape is supported.** The final theorem therefore needs no
support premise. -/
theorem supportedShape_all (s : Shape) : SupportedShape SupportFlags.all s :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end BinaryJoltQed.Piop.Composition.Full
