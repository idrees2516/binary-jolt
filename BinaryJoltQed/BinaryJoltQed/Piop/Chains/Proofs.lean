import BinaryJoltQed.Piop.Chains.Defs
import BinaryJoltQed.Piop.Chains.Proofs.MergedTick
import BinaryJoltQed.Piop.Chains.Proofs.Tick

/-!
# Security of end-aligned chains

The chain of two streams is complete and round-by-round sound, with the explicit error
`chainsError`, whenever every layer of both streams is sound (`Layer.Sound`). Without one
stream, the chain is the other stream alone.

The proof runs the lone layers first and then the shared ticks (`tick_secure`), composing them
with `Hosted.Secure.bind`. The chain with merged ticks (`mergedChains`) is secure in the same way,
from `mergedTick_secure`, when every split layer is sound (`SplitLayer.Sound`).

## Main statements

* `chains_secure`, `chains_complete`, `chains_round_by_round_sound`: the chain is complete and
  round-by-round sound with the error `chainsError`.
* `chains_without_second`, `chains_without_first`: without one stream, the chain is the other
  stream alone.
* `mergedChains_secure`, `mergedChains_complete`, `mergedChains_round_by_round_sound`,
  `mergedChains_without_second`, `mergedChains_without_first`: the same for the chain with merged
  ticks, with the error `mergedChainsError`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor CoreDefinitions Verifier.Transcript
  MvPolynomial
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X Y : Type}

/-- The layers of a list in reverse protocol order are sound between consecutive languages:
the head is the last layer, after all the others. -/
private def ChainedRev (L : ℕ → Set (X × O.Data)) : List (Layer O X) → Prop
  | [] => True
  | u :: us => ChainedRev L us ∧ u.Sound (L us.length) (L (us.length + 1))

/-- The reversed layers of a stream are chained. -/
private theorem chainedRevOfSound (L : ℕ → Set (X × O.Data)) (l : List (Layer O X))
    (h : ∀ i (hi : i < l.length), l[i].Sound (L i) (L (i + 1))) : ChainedRev L l.reverse := by
  induction l using List.reverseRecOn with
  | nil => trivial
  | append_singleton l a ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    refine ⟨ih fun i hi => ?_, ?_⟩
    · have hAppend := h i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hi] at hAppend
    · have hLast := h l.length (by simp)
      rw [List.length_reverse]
      simpa using hLast

/-- The lone forms of chained layers run in sequence, under every side condition. -/
private theorem aloneRevSecure (L : ℕ → Set (X × O.Data)) :
    ∀ us : List (Layer O X), ChainedRev L us → ∀ extra : O.Data → Prop,
      Secure True (aloneRev us) (restrict (L 0) extra) (restrict (L us.length) extra)
        (restrict (L us.length) extra) (aloneErrorRev us)
  | [], _, _ => doneSecure _
  | _ :: us, h, extra => (aloneRevSecure L us h.1 extra).bind (h.2.alone extra)

/-- Two end-aligned lists of chained layers run securely. -/
private theorem alignedRevSecure (LX : ℕ → Set (X × O.Data)) (LY : ℕ → Set (Y × O.Data)) :
    ∀ (us : List (Layer O X)) (vs : List (Layer O Y)), ChainedRev LX us → ChainedRev LY vs →
      Secure True (alignedRev us vs) (pairLanguage (LX 0) (LY 0))
        (pairLanguage (LX us.length) (LY vs.length))
        (pairLanguage (LX us.length) (LY vs.length)) (alignedErrorRev us vs)
  | [], [], _, _ => secureFrameFirst (aloneRevSecure LX [] trivial)
  | u :: us, [], hu, _ => secureFrameFirst (aloneRevSecure LX (u :: us) hu)
  | [], v :: vs, _, hv => secureFrameSecond (aloneRevSecure LY (v :: vs) hv)
  | _ :: us, _ :: vs, hu, hv =>
    (alignedRevSecure LX LY us vs hu.1 hv.1).bind (tick_secure hu.2 hv.2)

/-- **The chain is complete and round-by-round sound**, from both streams' claims before their
first layers to both streams' claims after their last layers, with the error `chainsError`.
An absent stream's claim is always true. -/
theorem chains_secure (first : Option (LayerStream O X)) (second : Option (LayerStream O Y)) :
    Secure True (chains first second) (chainsInput first second) (chainsOutput first second)
      (chainsOutput first second) (chainsError first second) := by
  match first, second with
  | some a, some b =>
    have h := alignedRevSecure a.language b.language a.layers.reverse b.layers.reverse
      (chainedRevOfSound _ _ a.sound) (chainedRevOfSound _ _ b.sound)
    rw [List.length_reverse, List.length_reverse] at h
    exact h
  | some a, none =>
    have h := secureFrameFirst (M := (Set.univ : Set (Y × O.Data)))
      (aloneRevSecure a.language a.layers.reverse (chainedRevOfSound _ _ a.sound))
    rw [List.length_reverse] at h
    exact h
  | none, some b =>
    have h := secureFrameSecond (L := (Set.univ : Set (X × O.Data)))
      (aloneRevSecure b.language b.layers.reverse (chainedRevOfSound _ _ b.sound))
    rw [List.length_reverse] at h
    exact h
  | none, none => exact doneSecure _

/-- **The chain is perfectly complete**: on true input claims, the honest prover makes the
verifier accept, with true output claims. -/
theorem chains_complete (first : Option (LayerStream O X)) (second : Option (LayerStream O Y)) :
    Choreo.PerfectlyComplete (chains first second) {x | x.1 ∈ chainsInput first second}
      {y | y.1 ∈ chainsOutput first second} :=
  (chains_secure first second).complete trivial

/-- **The chain is round-by-round sound** with the error `chainsError`: from a false input claim,
each challenge makes the claim true with probability at most its error. -/
theorem chains_round_by_round_sound (first : Option (LayerStream O X))
    (second : Option (LayerStream O Y)) :
    (Choreo.oracleVerifier (chains first second)).rbrSoundnessUsing (chainsInput first second)
      (chainsOutput first second) ⟨Choreo.uniformDraw _⟩ (chainsError first second) :=
  (chains_secure first second).sound

/-- **Without the second stream, the chain is the first stream alone.** The second statement
passes through unchanged, and the messages, challenges and errors are the first stream's. -/
theorem chains_without_second (a : LayerStream O X) :
    chains (some a) (none : Option (LayerStream O Y)) = frameFirst a.alone ∧
      chainsError (some a) (none : Option (LayerStream O Y)) =
        aloneErrorRev a.layers.reverse :=
  ⟨rfl, rfl⟩

/-- **Without the first stream, the chain is the second stream alone.** The first statement
passes through unchanged, and the messages, challenges and errors are the second stream's. -/
theorem chains_without_first (b : LayerStream O Y) :
    chains (none : Option (LayerStream O X)) (some b) = frameSecond b.alone ∧
      chainsError (none : Option (LayerStream O X)) (some b) =
        aloneErrorRev b.layers.reverse :=
  ⟨rfl, rfl⟩

/-! ### The chain with merged ticks -/

/-- Split layers in reverse protocol order are sound between consecutive languages: the head is
the last layer, after all the others. -/
private def SplitChainedRev (L : ℕ → Set (X × O.Data)) : List (SplitLayer O X) → Prop
  | [] => True
  | v :: vs => SplitChainedRev L vs ∧ v.Sound (L vs.length) (L (vs.length + 1))

/-- Chained split layers give chained layers. -/
private theorem SplitChainedRev.layers (L : ℕ → Set (X × O.Data)) :
    ∀ vs : List (SplitLayer O X), SplitChainedRev L vs → ChainedRev L (vs.map SplitLayer.layer)
  | [], _ => trivial
  | _ :: vs, h => ⟨SplitChainedRev.layers L vs h.1, by rw [List.length_map]; exact h.2.layer⟩

/-- The reversed split layers of a stream are chained. -/
private theorem splitChainedRevOfSound (L : ℕ → Set (X × O.Data)) (l : List (SplitLayer O X))
    (h : ∀ i (hi : i < l.length), l[i].Sound (L i) (L (i + 1))) :
    SplitChainedRev L l.reverse := by
  induction l using List.reverseRecOn with
  | nil => trivial
  | append_singleton l a ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    refine ⟨ih fun i hi => ?_, ?_⟩
    · have hAppend := h i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hi] at hAppend
    · have hLast := h l.length (by simp)
      rw [List.length_reverse]
      simpa using hLast

/-- Two end-aligned lists of chained layers with merged shared ticks run securely. -/
private theorem mergedAlignedRevSecure (LX : ℕ → Set (X × O.Data))
    (LY : ℕ → Set (Y × O.Data)) :
    ∀ (us : List (Layer O X)) (vs : List (SplitLayer O Y)), ChainedRev LX us →
      SplitChainedRev LY vs →
      Secure True (mergedAlignedRev us vs) (pairLanguage (LX 0) (LY 0))
        (pairLanguage (LX us.length) (LY vs.length))
        (pairLanguage (LX us.length) (LY vs.length)) (mergedAlignedErrorRev us vs)
  | [], [], _, _ => secureFrameFirst (aloneRevSecure LX [] trivial)
  | u :: us, [], hu, _ => secureFrameFirst (aloneRevSecure LX (u :: us) hu)
  | [], v :: vs, _, hv => by
    have h := secureFrameSecond (L := LX 0) (aloneRevSecure LY ((v :: vs).map SplitLayer.layer)
      (SplitChainedRev.layers LY _ hv))
    rw [List.length_map] at h
    exact h
  | _ :: us, _ :: vs, hu, hv =>
    (mergedAlignedRevSecure LX LY us vs hu.1 hv.1).bind
      (mergedTick_secure hu.2 hv.2.layer.tail hv.2.split.choose_spec)

/-- **The chain with merged ticks is complete and round-by-round sound**, with the error
`mergedChainsError`. It goes from both streams' claims before their first layers to both streams'
claims after their last layers. An absent stream's claim is always true.

The languages are those of `chains` on the second stream without its split openings
(`SplitStream.toStream`). -/
theorem mergedChains_secure (first : Option (LayerStream O X))
    (second : Option (SplitStream O Y)) :
    Secure True (mergedChains first second)
      (chainsInput first (second.map SplitStream.toStream))
      (chainsOutput first (second.map SplitStream.toStream))
      (chainsOutput first (second.map SplitStream.toStream)) (mergedChainsError first second) := by
  match first, second with
  | some a, some b =>
    have h := mergedAlignedRevSecure a.language b.language a.layers.reverse b.layers.reverse
      (chainedRevOfSound _ _ a.sound) (splitChainedRevOfSound _ _ b.sound)
    rw [List.length_reverse, List.length_reverse] at h
    show Secure True _ (pairLanguage (a.language 0) (b.language 0))
      (pairLanguage (a.language a.layers.length)
        (b.language (b.layers.map SplitLayer.layer).length))
      (pairLanguage (a.language a.layers.length)
        (b.language (b.layers.map SplitLayer.layer).length)) _
    rw [List.length_map]
    exact h
  | some a, none =>
    have h := secureFrameFirst (M := (Set.univ : Set (Y × O.Data)))
      (aloneRevSecure a.language a.layers.reverse (chainedRevOfSound _ _ a.sound))
    rw [List.length_reverse] at h
    exact h
  | none, some b =>
    have h := secureFrameSecond (L := (Set.univ : Set (X × O.Data)))
      (aloneRevSecure b.language b.toStream.layers.reverse
        (chainedRevOfSound _ _ b.toStream.sound))
    rw [List.length_reverse] at h
    exact h
  | none, none => exact doneSecure _

/-- **The chain with merged ticks is perfectly complete**: on true input claims, the honest
prover makes the verifier accept, with true output claims. -/
theorem mergedChains_complete (first : Option (LayerStream O X))
    (second : Option (SplitStream O Y)) :
    Choreo.PerfectlyComplete (mergedChains first second)
      {x | x.1 ∈ chainsInput first (second.map SplitStream.toStream)}
      {y | y.1 ∈ chainsOutput first (second.map SplitStream.toStream)} :=
  (mergedChains_secure first second).complete trivial

/-- **The chain with merged ticks is round-by-round sound** with the error `mergedChainsError`:
from a false input claim, each challenge makes the claim true with probability at most its
error. -/
theorem mergedChains_round_by_round_sound (first : Option (LayerStream O X))
    (second : Option (SplitStream O Y)) :
    (Choreo.oracleVerifier (mergedChains first second)).rbrSoundnessUsing
      (chainsInput first (second.map SplitStream.toStream))
      (chainsOutput first (second.map SplitStream.toStream)) ⟨Choreo.uniformDraw _⟩
      (mergedChainsError first second) :=
  (mergedChains_secure first second).sound

/-- **Without the second stream, the chain with merged ticks is the first stream alone.** -/
theorem mergedChains_without_second (a : LayerStream O X) :
    mergedChains (some a) (none : Option (SplitStream O Y)) = frameFirst a.alone ∧
      mergedChainsError (some a) (none : Option (SplitStream O Y)) =
        aloneErrorRev a.layers.reverse :=
  ⟨rfl, rfl⟩

/-- **Without the first stream, the chain with merged ticks is the second stream alone**, without
its split openings. -/
theorem mergedChains_without_first (b : SplitStream O Y) :
    mergedChains (none : Option (LayerStream O X)) (some b) = frameSecond b.toStream.alone ∧
      mergedChainsError (none : Option (LayerStream O X)) (some b) =
        aloneErrorRev b.toStream.layers.reverse :=
  ⟨rfl, rfl⟩

end BinaryJoltQed.Piop.Chains
