import BinaryJoltQed.Piop.Composition.Full.Interface.Proof
import BinaryJoltQed.Piop.Composition.Full.Spine.CarrylessSlots

/-!
# The proofs of the carry-less product, as far as they exist

`ExtensionProof` asks seven fields of an add-on. For the carry-less product no field follows from
a proved theorem over a host yet. So `CarrylessParts.proof` takes each field as a hypothesis
named after it. The docstring of `CarrylessParts.proof` says what each one needs.

One field reduces at once. Where the slots run (Zbc on and the carry-less family has records),
the slots' advice term is the live-record count `CarrylessParts.adviceCount`
(`slots_adviceCount_of_runs`), and elsewhere it is zero. So `advice` asks that the host's coverage
term for Zbc is that count where the slots run and zero elsewhere.

## Main definitions

* `CarrylessParts.proof`: the proofs of the carry-less slots from one hypothesis per field.

## Main results

* `CarrylessParts.slots_adviceCount_of_runs`: where the slots run, the advice term is the count.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)

namespace CarrylessParts

variable {H : Host} (C : CarrylessParts H.toHostObjects)
  (replay : ∀ s, Addon.zbc.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    (C.view s).Relation (C.digits s) d →
      AddonStepValid H.sup .zbc (H.semantic s i d) (H.decodeRun s i d))

/-- **Where the slots run, their advice term is the live-record count.** -/
theorem slots_adviceCount_of_runs {s : Shape} (on : runs s = true)
    (i : H.Instance s) (d : (H.Bundle s).Data) (r : Fin s.core.logT → F128) :
    (C.slots replay).contents.adviceCount s i d r = C.adviceCount s d r := by
  simp only [slots, gatedContents, on, ↓reduceIte]
  rfl

/-- **The proofs of the carry-less product, one hypothesis per field.** No field follows from a
proved theorem over a host yet. Each hypothesis is named after its field.

* `premise`: what the product assumes. The component assumes the host's steps around it are
  sound (`OuterSound`, `PreSound`, the bytecode batch).
* `sound`: `CarrylessParts.proofOfSegment` proves it from the product segment, under the
  unproved lift to the whole verifier (`Products.ProductSegment.Lifts`) and the port exit's
  checks. The segment draws $\tau$ itself, but Rust draws it in the host's outer phase.
* `honest`: needs the honest product records and `Binary.BinaryView.segment_claims_complete`.
* `prices`: needs the product's rows in the full ledger (`Binary.binaryGather_mem_nodes`).
* `encodes`: needs the placement package's `EncodesRecords`.
* `sources_agree`: needs `Binary.BinaryView.binaryProvider_sourcesAgree` and the host's
  `NativeTrue`.
* `advice`: needs the host's coverage term to be the count where the slots run
  (`slots_adviceCount_of_runs`). -/
def proof (support : SupportFlags)
    (premise : (s : Shape) → H.Instance s → (H.Bundle s).Data → Prop)
    (sound : Integer.PublishedPrimeCountBound → ∀ s, SupportedShape support s →
      ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
        fun i d => premise s i d → (C.slots replay).semantics.Identities s i d)
    (honest : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      HonestAddonPasses H (C.slots replay) s x w)
    (prices : ∀ s, SupportedShape support s →
      AddonPricesMatch H (C.slots replay).semantics.addon (C.slots replay).contents s)
    (encodes : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      H.EncodesRecords s x w .zbc)
    (sources_agree : ∀ s, SupportedShape support s → ∀ i e r (d : (H.Bundle s).Data)
      (bitPoint : Fin wordBits → F128) (cyclePoint : Fin s.core.logT → F128) (native : List F128),
      H.NativeTrue s d bitPoint cyclePoint native →
      ∀ p ∈ (C.slots replay).contents.cycleProviders s i e r,
        p.SourcesAgree d bitPoint cyclePoint native)
    (advice : ∀ s, SupportedShape support s → ∀ i d r,
      (C.slots replay).contents.adviceCount s i d r = H.coverageTerm s i d .zbc r) :
    ExtensionProof H (C.slots replay) support where
  premise := premise
  sound := sound
  honest := honest
  prices := prices
  encodes := encodes
  sources_agree := sources_agree
  advice := advice

end CarrylessParts

end BinaryJoltQed.Piop.Composition.Full.Spine
