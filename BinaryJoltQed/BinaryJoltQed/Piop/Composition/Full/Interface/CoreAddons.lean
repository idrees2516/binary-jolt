import BinaryJoltQed.Piop.Composition.Full.Interface.Examples

/-!
# Extraction when the core checks M and Zicclsm

M and Zicclsm add instructions and record types, but no stage of their own runs in an add-on
slot. Rust checks M's steps in the integer front and its gather registration, and Zicclsm's
crossing accesses in the crossing value and weight stages. All of these are host stages. So no
`ExtensionSlots` value carries M or Zicclsm, and `extracts_of_identities` cannot close a shape
with either flag on: its coverage premise asks for a slot of each enabled add-on.

This file states the extraction with that premise asked only for the other four add-ons. For M
and Zicclsm it asks instead that the core identities make their steps valid.

## Main definitions

* `CoreChecksAddon`: at a shape where the add-on is on, the core identities make its steps
  valid on the decoded run. No module proves it yet for M or Zicclsm.

## Main results

* `extracts_of_core_addons`: the core identities, the identities of a list that covers every
  enabled add-on other than M and Zicclsm, and the core's check of those two make the decoded
  witness a witness of the relation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)

variable {H : HostObjects} {s : Shape}

/-- **The core checks the steps of the add-on `a` at the shape `s`.** When `a` is on at `s`, the
core identities on a statement `i` and committed data `d` make every step and record type that
`a` owns valid on the run that `d` encodes, at the semantic instance of `i` and `d`.

This is a fact about the core of the verifier and is not proved yet. The host leaves
`CoreIdentities` abstract, and the full configuration takes it as an open field. It is
meant for M and Zicclsm, whose checks are host stages. Rust checks M in the integer front
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_prepared_stream`
and its registration
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer`. It
checks Zicclsm's crossing families in the crossing values
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:228-247`
(`ValuePoint::draw`) and the crossing weights
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:735`
(`Straddles::bind`). -/
def CoreChecksAddon (H : HostObjects) (a : Addon) (s : Shape) : Prop :=
  a.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    AddonStepValid H.sup a (H.semantic s i d) (H.decodeRun s i d)

/-- **The add-ons and the core close the relation.** Take a list of add-ons that covers every
add-on enabled at `s` other than M and Zicclsm, and suppose the core checks the steps of M and
of Zicclsm at `s`. When the core identities and every listed add-on's identities hold on the
statement `i` and the data `d`, the decoded witness witnesses the relation. Its input is `i`
with the input oracle's data of `d`.

The list may still hold slots for M or Zicclsm. Their identities are then asked but not used. -/
theorem extracts_of_core_addons (l : List (ExtensionSlots H)) (i : H.Instance s)
    (d : (H.Bundle s).Data)
    (covers : ∀ a : Addon, a ≠ .m → a ≠ .zicclsm → a.enabled s.configuration = true →
      ∃ e ∈ l, e.semantics.addon = a)
    (m : CoreChecksAddon H .m s) (zicclsm : CoreChecksAddon H .zicclsm s)
    (core : H.CoreIdentities s i d) (ids : ∀ e ∈ l, e.semantics.Identities s i d) :
    H.Holds s (i, H.inputData s d) (H.decodeWitness s i d) :=
  H.extracts s i d core fun a on => by
    by_cases isM : a = .m
    · subst isM
      exact m on i d core
    by_cases isZicclsm : a = .zicclsm
    · subst isZicclsm
      exact zicclsm on i d core
    obtain ⟨e, he, rfl⟩ := covers a isM isZicclsm on
    exact e.semantics.replay s on i d core (ids e he)

end BinaryJoltQed.Piop.Composition.Full
