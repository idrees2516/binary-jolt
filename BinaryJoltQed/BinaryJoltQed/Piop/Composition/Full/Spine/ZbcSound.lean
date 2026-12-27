import BinaryJoltQed.Piop.Composition.Full.Proofs.Products.SegmentLift
import BinaryJoltQed.Piop.Composition.Full.Spine.CarrylessProof

/-!
# The soundness of the carry-less product from its segment

`CarrylessParts.proof` takes the `sound` field of the carry-less product's `ExtensionProof` as a
hypothesis. This file derives that field from the product's segment
(`Products.carryless_sound_of_segment`), so the add-on needs no premise on committed data.

The segment is needed only where Zbc is on. The verifier registers a binary product only for a
product endpoint in the proof
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:210-217`). So where
Zbc is off no segment runs, and no lift to the whole verifier can hold. There the identities hold
vacuously, and a true claim has a certificate at every error (`Router.Slots.Checked.of_holds`).

## Main definitions

* `CarrylessParts.SegmentRoute`: the product segments at one shape and the facts about them that
  `Products.carryless_sound_of_segment` takes.
* `CarrylessParts.proofOfSegment`: the proofs of the carry-less slots, with the `sound` field
  proved from one route per supported shape where Zbc is on.

## Main results

* `CarrylessParts.sound_of_route`: the `sound` field at one shape, for any premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)
open Products (ProductSegment)

namespace CarrylessParts

variable {H : Host} (C : CarrylessParts H.toHostObjects)
  (replay : ∀ s, Addon.zbc.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    (C.view s).Relation (C.digits s) d →
      AddonStepValid H.sup .zbc (H.semantic s i d) (H.decodeRun s i d))

/-- **The carry-less product's segments at one shape**, with the facts that lift them to the whole
verifier. There is one segment per instance, on the carry-less view and digits, with no write
term: a carry-less record draws only the count coefficient $\beta$, not the high-increment one
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:157`).

How to read the fields: `start` is any further claim the segment certifies with the relation.
`outerSound`, `decoded` and `preSound` are the host's facts around the segment. `readsMemory` and
`hostsPorts` are the unproved checks of the port exit inside the segment
(`Products.ProductSegment.ReadsMemory`, `Products.ProductSegment.HostsPorts`), and `lifts` is the
unproved step from the segment to the whole verifier (`Products.ProductSegment.Lifts`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
structure SegmentRoute (s : Shape) where
  /-- The product segment of each instance. -/
  seg : (i : H.Instance s) → ProductSegment (C.view s) (C.digits s) false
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

/-- **The verifier certifies the carry-less identities at one shape, for any premise.** Where Zbc
is on, this is `Products.carryless_sound_of_segment` at the route's segments. Where Zbc is off,
the identities hold on every data, so no route is needed. -/
theorem sound_of_route {s : Shape} (premise : H.Instance s → (H.Bundle s).Data → Prop)
    (route : Addon.zbc.enabled s.configuration = true → C.SegmentRoute s) :
    ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
      fun i d => premise i d → (C.slots replay).semantics.Identities s i d := by
  by_cases on : Addon.zbc.enabled s.configuration = true
  · let r := route on
    exact Products.carryless_sound_of_segment C replay s premise r.seg r.start r.outerSound
      r.decoded r.preSound r.readsMemory r.hostsPorts r.lifts
  · exact ExtensionProof.sound_of_checked fun _ _ =>
      Router.Slots.Checked.of_holds fun _ hon => absurd hon on

/-- **The proofs of the carry-less product, with soundness from the segment.** The premise is
`True`: the add-on assumes nothing on committed data. The `sound` field is `sound_of_route` at one
route per supported shape where Zbc is on. The other fields are hypotheses, as in
`CarrylessParts.proof`, whose docstring says what each one needs. -/
def proofOfSegment (support : SupportFlags)
    (route : ∀ s, SupportedShape support s → Addon.zbc.enabled s.configuration = true →
      C.SegmentRoute s)
    (honest : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      HonestAddonPasses H (C.slots replay) s x w)
    (prices : ∀ s, SupportedShape support s →
      AddonPricesMatch H (C.slots replay).semantics.addon (C.slots replay).contents s)
    (encodes : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      H.EncodesRecords s x w .zbc)
    (sources_agree : ∀ s, SupportedShape support s → ∀ i e r (d : (H.Bundle s).Data)
      (bitPoint : Fin wordBits → F128) (cyclePoint : Fin s.core.logT → F128)
      (native : List F128), H.NativeTrue s d bitPoint cyclePoint native →
      ∀ p ∈ (C.slots replay).contents.cycleProviders s i e r,
        p.SourcesAgree d bitPoint cyclePoint native)
    (advice : ∀ s, SupportedShape support s → ∀ i d r,
      (C.slots replay).contents.adviceCount s i d r = H.coverageTerm s i d .zbc r) :
    ExtensionProof H (C.slots replay) support :=
  C.proof replay support (fun _ _ _ => True)
    (fun _ s hs => C.sound_of_route replay _ (route s hs)) honest prices encodes sources_agree
    advice

end CarrylessParts

end BinaryJoltQed.Piop.Composition.Full.Spine
