import BinaryJoltQed.Piop.Composition.Full.Interface.Host

/-!
# What an add-on means

An add-on is one of the six configuration flags: M, Zicclsm, Zbc, Xgf128, Xkeccak or Xbigint.
Its instructions are already part of `fullSet`, and `stepOwner` fixes which steps and record
types it answers for. What it adds is a set of identities on the committed data. Its main
obligation is replay: when its flag is on, the core identities and its own identities make its
steps valid on the run that the data encodes.

## Main definitions

* `ExtensionSemantics`: the add-on's flag, its identities and its replay obligation.
* `ExtensionSemantics.enabled`: whether a configuration turns the add-on on.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)

/-- **The meaning of an add-on, relative to the host `H`.**

* `addon` names the add-on. It fixes the switch and the steps and record types it owns.
* `Identities s i d` is what the add-on's checks establish about the committed data `d`.
* `identities_of_disabled` says that a disabled add-on demands nothing.
* `replay` is the add-on's main obligation. Suppose its flag is on. Then the core identities
  and its identities make its steps valid on the run that the data encodes. Validity is read at
  the semantic instance of the statement `i` and the data `d`.

The add-on cannot shrink what it owns: `AddonStepValid` reads ownership from `stepOwner`. The
meaning reads only the host's objects, not its verifier.
`crates/binary-jolt-arith/src/configuration.rs::Addon` -/
structure ExtensionSemantics (H : HostObjects) where
  /-- The add-on. -/
  addon : Addon
  /-- The identities that the add-on's checks establish. -/
  Identities : (s : Shape) → H.Instance s → (H.Bundle s).Data → Prop
  /-- A disabled add-on demands nothing. -/
  identities_of_disabled : ∀ s i d, addon.enabled s.configuration = false → Identities s i d
  /-- **Replay.** With the flag on, the core identities and the add-on's identities make the
  add-on's steps valid on the decoded run. -/
  replay : ∀ s, addon.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    Identities s i d → AddonStepValid H.sup addon (H.semantic s i d) (H.decodeRun s i d)

namespace ExtensionSemantics

variable {H : HostObjects}

/-- Whether the configuration turns the add-on on. -/
abbrev enabled (e : ExtensionSemantics H) (c : Bytecode.Configuration) : Bool := e.addon.enabled c

end ExtensionSemantics

end BinaryJoltQed.Piop.Composition.Full
