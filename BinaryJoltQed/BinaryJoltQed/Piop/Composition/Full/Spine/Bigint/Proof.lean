import BinaryJoltQed.Piop.Composition.Full.Interface.Examples
import BinaryJoltQed.Piop.Composition.Full.Interface.PricedExchange
import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.OuterCertificate
import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.Prices

/-!
# The proofs of Xbigint, as far as the stages certify them

The assembled soundness theorem reads, for each add-on, its slots together with an
`ExtensionProof` of them (`ProvedExtension`). Of the proof's seven fields it reads three:
`premise` and `sound` through the add-on's soundness block (`ExtensionProof.block`,
`blocksOf`), and `advice` through the combined advice sum
(`combinedAdviceCount_eq_coverage`). It also reads the slots' `replay` law
(`ExtensionSemantics.replay`), which turns the identities into valid steps of the decoded run.
`honest`, `prices`, `encodes` and `sources_agree` serve completeness, the ledger and the
provider contract.

The slots are `BigintParts.slots` (`Full/Spine/Bigint/Contents.lean`), which put the Xbigint
stage scripts at their exchange positions. The general lemmas below hold for any slots whose
add-on is Xbigint; `proof` applies them to that value.

* `sound`: where Xbigint is off, the identities hold on every data
  (`ExtensionSemantics.identities_of_disabled`), so the certificate is free. Only the shapes with
  Xbigint on need a certificate of the whole verifier (`sound_of_route`).
* `prices`: where Xbigint is off, the slots are empty (`ExtensionSlots.disabled_empty`), so they
  have no rows and the empty exchange at every position (`prices_of_disabled`). Where it is on,
  `BigintParts.pricesOn` (`Full/Spine/Bigint/Prices.lean`) prices them.

The other fields stay named premises of `proof`.

## Main definitions

* `BigintParts.proof`: the proofs of the slots `BigintParts.slots`, with `sound` and `prices`
  reduced to the shapes where Xbigint is on. With the slots it forms the `ProvedExtension` value
  that the assembled soundness theorem takes.

## Main results

* `BigintParts.sound_of_route`: the `sound` field at one shape from a certificate where Xbigint
  is on.
* `BigintParts.prices_of_disabled`: where Xbigint is off, the ledger prices the slots.
* `BigintParts.sound_of_outer`: the `sound` field at one shape from the certificate of the
  exchange before `spartan.outer` (`outerExchange_checked`) and its lift (`OuterRoute`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)

variable {H : Host} (ext : ExtensionSlots H.toHostObjects)

/-- Where Xbigint is off, the slots' add-on is disabled. -/
private theorem disabled_of_off (addon : ext.semantics.addon = .xbigint) {s : Shape}
    (off : ¬ Addon.xbigint.enabled s.configuration = true) :
    ext.semantics.enabled s.configuration = false := by
  rw [ExtensionSemantics.enabled, addon]
  exact Bool.eq_false_of_ne_true off

/-- **The verifier certifies Xbigint's identities at one shape, given a certificate where
Xbigint is on.** Where Xbigint is off, the identities hold on every data, and a true claim has a
certificate at every error. -/
theorem sound_of_route (addon : ext.semantics.addon = .xbigint) {s : Shape}
    (premise : H.Instance s → (H.Bundle s).Data → Prop)
    (route : Addon.xbigint.enabled s.configuration = true →
      ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
        fun i d => premise i d → ext.semantics.Identities s i d) :
    ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
      fun i d => premise i d → ext.semantics.Identities s i d := by
  by_cases on : Addon.xbigint.enabled s.configuration = true
  · exact route on
  · exact ExtensionProof.sound_of_checked fun i d => Router.Slots.Checked.of_holds fun _ =>
      ext.semantics.identities_of_disabled s i d (disabled_of_off ext addon on)

/-- **Where the add-on is off, the ledger prices its slots.** Disabled slots are empty: they have
no rows and the empty exchange at every position, and the empty list prices the empty protocol.
-/
theorem prices_of_disabled {s : Shape} (off : ext.semantics.enabled s.configuration = false) :
    AddonPricesMatch H ext.semantics.addon ext.contents s := by
  have empty := ext.disabled_empty s off
  intro p
  refine ⟨⟨fun _ => ?_, fun _ => empty.skips p⟩, fun _ _ => empty.events p⟩
  rw [empty.events p, empty.spec p]
  exact exactlyPricedBy_done

/-- **The verifier certifies Xbigint's identities at one shape, from the exchange before
`spartan.outer`.** Where Xbigint is on, the route's lift carries the exchange's certificate
(`outerExchange_checked`) to the whole verifier, and its `identities` read the identities off
what the exchange certifies. `tail` and `keeps` are the tail's unproved facts.

The inputs are four unproved facts: `tail`, `keeps`, the route `route`, and `replay`
(`C.Replay`). `replay` is asked at every shape where Xbigint is on, supported or not: the core
and Xbigint identities make the Xbigint steps valid on the decoded run. The route certifies only
the identities; no module derives that semantic step from them, and without `replay` the slots
`C.slots replay` cannot be formed, although this proof never reads it. -/
theorem sound_of_outer (C : BigintParts H.toHostObjects) (replay : C.Replay)
    {deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop}
    (tail : C.TailChecked deferred) (keeps : C.TailKeeps) {s : Shape}
    (premise : H.Instance s → (H.Bundle s).Data → Prop)
    (route : Addon.xbigint.enabled s.configuration = true → C.OuterRoute deferred s premise) :
    ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
      fun i d => premise i d → (C.slots replay).semantics.Identities s i d :=
  sound_of_route (C.slots replay) rfl premise fun on =>
    ExtensionProof.sound_of_checked fun i d =>
      ((route on).lifts i d fun t v other =>
        C.outerExchange_checked tail keeps (route on).front (route on).large i t v
          (H.defaultRoute s) d other ((route on).valid i) (route on).gathers
          fun ho => (route on).exponents ho i).weaken
        (fun h p _ => (route on).identities i d h p) fun _ _ h => h

/-- **The proofs of Xbigint's slots `BigintParts.slots`.** `sound` is `sound_of_outer`, and
`prices` is `prices_of_disabled` where Xbigint is off and `pricesOn` where it is on. Each
other input is an unproved fact named after its field; what each needs:

* `replay` (`C.Replay`): at every shape where Xbigint is on, supported or not, the core and
  Xbigint identities make the Xbigint steps valid on the decoded run. The slots need it, and
  the route certifies only the identities, not this semantic step.

* `premise`: what Xbigint assumes on committed data. The registration assumes the membership
  of each class (`Bigint.ClassRecords.MembershipHolds`), and the record phase assumes true
  pushes and counts (`Bigint.RecordInputsTrue`), which the cycle member's certificate gives.
* `deferred`, `tail`, `keeps`, `outer`: the tail's unproved facts (`TailChecked`,
  `TailKeeps`) and, per shape where Xbigint is on, an `OuterRoute`: the exchange before
  `spartan.outer` is certified (`outerExchange_checked`); missing is its lift through the host
  stages to the whole verifier (`OuterRoute.lifts`), as `Products.ProductSegment.Lifts` is for
  the products.
* `honest`: the honest run's Xbigint values pass each stage. Missing: completeness of each
  stage. `HonestAddonPasses` asks each exchange of the slice to accept with probability one
  (`PerfectlyComplete`), so it rules out a sampler abort. Where the front samples its prime,
  the verifier's sampler aborts with positive probability (a repeated draw of a multiple of
  three exhausts the meter or a cap), so `honest` cannot hold at a supported honest input with
  Xbigint on and a sampled source, and completeness up to the sampler's abort cannot supply it.
* `encodes`: the honest commitment holds Xbigint's records. Missing: the placement of the
  Xbigint records in the commitment.
* `sources_agree`: every provider's source values are its tables at the common points. The
  Xbigint provider has it (`BigintGathers.provider_sourcesAgree`); missing: the slots'
  providers as that provider.
* `advice`: the slots' advice term is the host's coverage term for Xbigint, the live-record
  count of the classes (`MemberClass.trueCount_eq` gives it at a one-hot pointer).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:164-167`
(`RegisteredBigint::register`),
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:743`
(`RegisteredBigint::prepare`), `crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`
(the abort) -/
def proof (C : BigintParts H.toHostObjects) (replay : C.Replay) (support : SupportFlags)
    (premise : (s : Shape) → H.Instance s → (H.Bundle s).Data → Prop)
    {deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop}
    (tail : C.TailChecked deferred) (keeps : C.TailKeeps)
    (outer : ∀ s, SupportedShape support s → Addon.xbigint.enabled s.configuration = true →
      C.OuterRoute deferred s (premise s))
    (honest : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      HonestAddonPasses H (C.slots replay) s x w)
    (encodes : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      H.EncodesRecords s x w .xbigint)
    (sources_agree : ∀ s, SupportedShape support s → ∀ i e r (d : (H.Bundle s).Data)
      (bitPoint : Fin wordBits → F128) (cyclePoint : Fin s.core.logT → F128)
      (native : List F128), H.NativeTrue s d bitPoint cyclePoint native →
      ∀ p ∈ (C.slots replay).contents.cycleProviders s i e r,
        p.SourcesAgree d bitPoint cyclePoint native)
    (advice : ∀ s, SupportedShape support s → ∀ i d r,
      (C.slots replay).contents.adviceCount s i d r = H.coverageTerm s i d .xbigint r) :
    ExtensionProof H (C.slots replay) support where
  premise := premise
  sound _ s hs := sound_of_outer C replay tail keeps (premise s) (outer s hs)
  honest := honest
  prices s hs := by
    by_cases on : Addon.xbigint.enabled s.configuration = true
    · exact C.pricesOn replay on
    · exact prices_of_disabled (C.slots replay) (disabled_of_off (C.slots replay) rfl on)
  encodes := encodes
  sources_agree := sources_agree
  advice := advice

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
