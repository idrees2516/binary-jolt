import BinaryJoltQed.Piop.Composition.Full.Proofs.Products.SegmentLift
import BinaryJoltQed.Piop.Composition.Full.Spine.Gf.Slots

/-!
# The soundness of the Xgf128 product from its segment

This file derives the `sound` field of the Xgf128 product's `ExtensionProof` from the product's
segment, as `Spine/ZbcSound.lean` does for the carry-less product. The segment is the binary
component's segment with the write term: the Xgf128 record draw has the write coefficient, and
the input claim adds that coefficient times the high increment
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:151`).

The segment certifies the component's relation (`Products.ProductSegment.checked_remaining`).
The relation gives the field product equation at every live record
(`GfParts.productsHold_of_relation`). So the identities follow, and the premise is never used.

Where Xgf128 is off no segment runs: the verifier registers a binary product only for a product
endpoint in the proof (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`:210-217`). There the identities hold vacuously, and a true claim has a certificate at every error
(`Router.Slots.Checked.of_holds`).

## Main definitions

* `GfParts.SegmentRoute`: the product segments at one shape and the facts about them that
  `Products.ProductSegment.checked_remaining` takes.
* `GfParts.proofOfSegment`: the proofs of the Xgf128 slots, with the `sound` field proved from one
  route per supported shape where Xgf128 is on.

## Main results

* `GfParts.sound_of_route`: the `sound` field at one shape, for any premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)
open Products (ProductSegment)

namespace GfParts

variable {H : Host} (C : GfParts H.toHostObjects) (replay : C.Replay)

/-- **The Xgf128 product's segments at one shape**, with the facts that lift them to the whole
verifier. There is one segment per instance, on the Xgf128 view and digits, with the write term:
an Xgf128 record draws the count coefficient $\beta$ and the high-increment coefficient
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:151`).

How to read the fields: `start` is any further claim the segment certifies with the relation.
`outerSound`, `decoded` and `preSound` are the host's facts around the segment. `readsMemory` and
`hostsPorts` are the unproved checks of the port exit inside the segment
(`Products.ProductSegment.ReadsMemory`, `Products.ProductSegment.HostsPorts`), and `lifts` is the
unproved step from the segment to the whole verifier (`Products.ProductSegment.Lifts`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
structure SegmentRoute (s : Shape) where
  /-- The product segment of each instance. -/
  seg : (i : H.Instance s) → ProductSegment (C.view s) (C.digits s) true
  /-- The further claim that each segment certifies with the relation. -/
  start : H.Instance s → (H.Bundle s).Data → Prop
  /-- The outer batch around each segment is sound. -/
  outerSound : ∀ i data,
    (seg i).host.OuterSound (seg i).input data (start i data) (seg i).outerOk (seg i).outerErr
  /-- The digits decode to the record pointers. -/
  decoded : (C.view s).PointerDecoded (C.digits s)
  /-- The host's steps before each cycle join are sound. -/
  preSound : ∀ i data,
    (seg i).link.PreSound (seg i).ports (C.digits s) data (seg i).outerOk (seg i).preErr
  /-- `memory.read` checks each segment's memory claim (unproved). -/
  readsMemory : ∀ i, (seg i).ReadsMemory
  /-- Each segment's bytecode batch hosts the port families (unproved). -/
  hostsPorts : ∀ i, (seg i).HostsPorts
  /-- The whole verifier certifies what each segment certifies (unproved). -/
  lifts : ∀ i, (seg i).Lifts i (start i)

/-- **The verifier certifies the Xgf128 identities at one shape, for any premise.** Where Xgf128
is on, the route's segments certify the component's relation
(`Products.ProductSegment.checked_remaining`), and the relation gives the field product
equation at every live record (`productsHold_of_relation`). Where Xgf128 is off, the identities
hold on every data, so no route is needed.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem sound_of_route {s : Shape} (premise : H.Instance s → (H.Bundle s).Data → Prop)
    (route : Addon.xgf128.enabled s.configuration = true → C.SegmentRoute s) :
    ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
      fun i d => premise i d → (C.slots replay).semantics.Identities s i d := by
  by_cases on : Addon.xgf128.enabled s.configuration = true
  · let r := route on
    exact ExtensionProof.sound_of_checked fun i d =>
      ((r.seg i).checked_remaining i (r.start i) (r.outerSound i) r.decoded (r.preSound i)
        (r.readsMemory i) (r.hostsPorts i) (r.lifts i) d).weaken
        (fun h _ _ => ⟨h.1, C.productsHold_of_relation h.1⟩) fun _ _ _ => trivial
  · exact ExtensionProof.sound_of_checked fun _ _ =>
      Router.Slots.Checked.of_holds fun _ hon => absurd hon on

/-- **The proofs of the Xgf128 product, with soundness from the segment.** The premise is `True`:
the add-on assumes nothing on committed data. The `sound` field is `sound_of_route` at one route
per supported shape where Xgf128 is on. The other fields are hypotheses named after the fields of
`ExtensionProof`, as in `CarrylessParts.proof`, whose docstring says what each one needs. -/
def proofOfSegment (support : SupportFlags)
    (route : ∀ s, SupportedShape support s → Addon.xgf128.enabled s.configuration = true →
      C.SegmentRoute s)
    (honest : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      HonestAddonPasses H (C.slots replay) s x w)
    (prices : ∀ s, SupportedShape support s →
      AddonPricesMatch H (C.slots replay).semantics.addon (C.slots replay).contents s)
    (encodes : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      H.EncodesRecords s x w .xgf128)
    (sources_agree : ∀ s, SupportedShape support s → ∀ i e r (d : (H.Bundle s).Data)
      (bitPoint : Fin wordBits → F128) (cyclePoint : Fin s.core.logT → F128)
      (native : List F128), H.NativeTrue s d bitPoint cyclePoint native →
      ∀ p ∈ (C.slots replay).contents.cycleProviders s i e r,
        p.SourcesAgree d bitPoint cyclePoint native)
    (advice : ∀ s, SupportedShape support s → ∀ i d r,
      (C.slots replay).contents.adviceCount s i d r = H.coverageTerm s i d .xgf128 r) :
    ExtensionProof H (C.slots replay) support where
  premise _ _ _ := True
  sound _ s hs := C.sound_of_route replay _ (route s hs)
  honest := honest
  prices := prices
  encodes := encodes
  sources_agree := sources_agree
  advice := advice

end GfParts

end BinaryJoltQed.Piop.Composition.Full.Spine
