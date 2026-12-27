import BinaryJoltQed.Piop.Composition.Full.Spine.Keccak.Slots
import BinaryJoltQed.Piop.Composition.Full.Interface.Examples
import BinaryJoltQed.Piop.Composition.Full.Interface.PricedExchange

/-!
# Xkeccak as a proved add-on, from its remaining certificates

`ExtensionProof` asks six things of an add-on. For Xkeccak, this file proves one and takes the
others as hypotheses, each named after its field.

* `sources_agree` holds with no premise: Xkeccak gives `router.cycles` no provider
  (`KeccakParts.slots_cycleProviders`). Its RAM gathers are read by `router.slots` only
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:181`, `register_ram`).
* `premise` is `True`: Xkeccak assumes nothing on committed data.
* `sound`, `honest`, `prices`, `encodes` and `advice` are hypotheses of `KeccakParts.proofOf`.

## Main definitions

* `KeccakParts.proofOf`: the proofs of the Xkeccak slots, from the five remaining fields.
* `KeccakParts.provedExtension`: Xkeccak as a `ProvedExtension`.

## Main statements

* `KeccakParts.pricesMatch_of_exact`, `KeccakParts.prices_of_exact`: the `prices` field, from
  the exact pricing of the record link exchange by `linkEvents` where the slots run. The native
  exchange is the native chain, priced by `KeccakParts.native_exactlyPricedBy`. `linkSpec` is a
  field, so its pricing stays a premise; for the concrete protocol it is
  `keccakRecords_exactlyPricedBy`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)
open Schedule (Addon)

namespace KeccakParts

variable {H : Host} (C : KeccakParts H.toHostObjects) (replay : C.Replay)

/-! ### The ledger prices -/

/-- Xkeccak has no exchange in a host stage. -/
theorem xkeccak_hostedAt (p : ExchangePosition) : Addon.xkeccak.hostedAt p = false := by
  cases p <;> rfl

/-- **Where the slots run, both Xkeccak exchanges run.** Before `spartan.outer` the exchange runs
at `keccakNative`, or at `keccakRam` under shared ticks. Before `memory.bytecode` it runs at
`keccakRecords`. Each needs only that the Keccak family has records.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:114-119` (`read_body`) -/
theorem xkeccak_runsAt_of_runs {s : Shape} (on : runs s = true) {p : ExchangePosition}
    (hp : p = .beforeOuter ∨ p = .beforeBytecode) :
    Addon.xkeccak.runsAt s.derivedFacts s p = true := by
  rw [runs, Bool.and_eq_true] at on
  rcases hp with rfl | rfl <;>
    simp only [Schedule.Addon.runsAt, Schedule.Addon.callStage?, Schedule.Addon.stagesAt,
      Schedule.Addon.partCondition, Schedule.Stage.condition, Schedule.Condition.holds,
      List.find?_cons, on.1, on.2, Bool.true_and] <;>
    (try split) <;> rfl

/-- Where the slots run, their rows are the rows of `contents`. -/
theorem slots_events_of_runs {s : Shape} (on : runs s = true) (p : ExchangePosition) :
    (C.slots replay).contents.events s p = C.contents.events s p := by
  simp only [slots, gatedContents, on, ↓reduceIte]

/-- Where the slots run, their protocols are the protocols of `contents`. -/
theorem slots_spec_of_runs {s : Shape} (on : runs s = true) (p : ExchangePosition) :
    (C.slots replay).contents.spec s p = C.contents.spec s p := by
  simp only [slots, gatedContents]
  rw [on]
  rfl

/-- **The ledger prices the Xkeccak slots** at a shape where, if the slots run, `linkEvents`
prices the record link draws exactly. `nativeEvents` prices the native chain with the RAM draw
(`native_exactlyPricedBy`). Where the slots do not run, they are empty. The other two positions have
no exchange and no row. Both exchanges run wherever the slots do (`xkeccak_runsAt_of_runs`), so
no row lies at an idle exchange.
`crates/binary-jolt-verifier/src/grinding.rs:379` (`PhaseTable::from_statement_schedule`) -/
theorem pricesMatch_of_exact {s : Shape}
    (link : runs s = true → ExactlyPricedBy (C.linkEvents s) (C.linkSpec s)) :
    AddonPricesMatch H .xkeccak (C.slots replay).contents s := by
  intro p
  refine ⟨⟨fun _ => ?_, fun hosted => absurd hosted (by rw [xkeccak_hostedAt]; decide)⟩,
    fun _ idle => ?_⟩
  · cases on : runs s
    · have empty : EmptySlots (C.slots replay).contents s :=
        gatedContents_empty runs C.contents s on
      rw [empty.events p, empty.spec p]
      exact exactlyPricedBy_done
    rw [C.slots_events_of_runs replay on, C.slots_spec_of_runs replay on]
    cases p
    · exact C.native_exactlyPricedBy s
    · exact exactlyPricedBy_done
    · exact exactlyPricedBy_done
    · exact link on
  · cases on : runs s
    · exact (gatedContents_empty runs C.contents s on).events p
    rw [C.slots_events_of_runs replay on]
    cases p
    · exact absurd (xkeccak_runsAt_of_runs on (.inl rfl)) (by rw [idle]; decide)
    · rfl
    · rfl
    · exact absurd (xkeccak_runsAt_of_runs on (.inr rfl)) (by rw [idle]; decide)

/-- **The `prices` field of `proofOf`**, from the exact pricing of the record link exchange at each
supported shape where the slots run (`pricesMatch_of_exact`). -/
theorem prices_of_exact (support : SupportFlags)
    (link : ∀ s, SupportedShape support s → runs s = true →
      ExactlyPricedBy (C.linkEvents s) (C.linkSpec s)) :
    ∀ s, SupportedShape support s →
      AddonPricesMatch H (C.slots replay).semantics.addon (C.slots replay).contents s :=
  fun s supported => C.pricesMatch_of_exact replay (link s supported)

/-- **The proofs of Xkeccak, from the five fields it does not prove.** The premise is `True`.
Source agreement holds because Xkeccak has no provider. The other fields are hypotheses named after
the fields of `ExtensionProof`.

What each hypothesis needs.
* `sound`: the verifier certifies the Keccak relation. It spans the native chain and the GKR
  (stage `keccakNative`), the RAM gathers (`keccakRam`), the early link (`keccakRecords`, with
  the partitions' early members at `memory.bytecode`) and the routing finish (`keccakFinish`).
* `honest`: an honest input passes the two Xkeccak exchanges and the early members.
* `prices`: the ledger prices `nativeEvents` and `linkEvents`.
* `encodes`: the honest commitment holds the Keccak records in the declared placement.
* `advice`: `adviceCount` is the host's Keccak term of the advice coverage equation. -/
def proofOf (support : SupportFlags)
    (sound : Integer.PublishedPrimeCountBound → ∀ s, SupportedShape support s →
      ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
        fun i d => True → (C.slots replay).semantics.Identities s i d)
    (honest : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      HonestAddonPasses H (C.slots replay) s x w)
    (prices : ∀ s, SupportedShape support s →
      AddonPricesMatch H (C.slots replay).semantics.addon (C.slots replay).contents s)
    (encodes : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      H.EncodesRecords s x w .xkeccak)
    (advice : ∀ s, SupportedShape support s → ∀ i d r,
      (C.slots replay).contents.adviceCount s i d r = H.coverageTerm s i d .xkeccak r) :
    ExtensionProof H (C.slots replay) support where
  premise _ _ _ := True
  sound := sound
  honest := honest
  prices := prices
  encodes := encodes
  sources_agree s _ i e r _ _ _ _ _ p mem := by
    rw [C.slots_cycleProviders replay s i e r] at mem
    exact absurd mem List.not_mem_nil
  advice := advice

/-- **Xkeccak as a proved add-on**, from the hypotheses of `proofOf`. -/
def provedExtension (support : SupportFlags)
    (sound : Integer.PublishedPrimeCountBound → ∀ s, SupportedShape support s →
      ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
        fun i d => True → (C.slots replay).semantics.Identities s i d)
    (honest : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      HonestAddonPasses H (C.slots replay) s x w)
    (prices : ∀ s, SupportedShape support s →
      AddonPricesMatch H (C.slots replay).semantics.addon (C.slots replay).contents s)
    (encodes : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      H.EncodesRecords s x w .xkeccak)
    (advice : ∀ s, SupportedShape support s → ∀ i d r,
      (C.slots replay).contents.adviceCount s i d r = H.coverageTerm s i d .xkeccak r) :
    ProvedExtension H support :=
  ⟨C.slots replay, C.proofOf replay support sound honest prices encodes advice⟩

end KeccakParts

end BinaryJoltQed.Piop.Composition.Full.Spine
