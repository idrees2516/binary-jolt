import BinaryJoltQed.Piop.Chains.Defs
import BinaryJoltQed.Piop.Chains.Defs.Widen

/-!
# A split stream on a larger oracle bundle

The chain with merged ticks runs its second stream with split openings (`SplitStream`). When the
two streams read one larger bundle `J`, the split stream moves there through an oracle map
`route : OracleMap J O`, as `LayerStream.widen` moves a stream. The body of each split opening
runs through `widenStep`. The point, the finish and the errors stay the same.

A body moves only when it returns its input data on every transcript (`StageProof.Keeps`). The
moved split opening is then sound between the languages pulled back along `route`.

## Main definitions

* `SplitOpening.widen`, `SplitLayer.widen`, `SplitStream.widen`: a split opening, a split layer
  and a split stream on the larger bundle.
* `SplitLayer.KeepsData`: every step of a split layer returns its input data.

## Main statements

* `SplitOpening.Sound.widen`, `SplitLayer.Sound.widen`: the moved objects are sound between the
  pulled-back languages.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open Interactive Interaction
open BinaryJoltQed.Piop.Integer.StageProof (Keeps widenStep pullLanguage)

variable {O J : OracleBundle} {X C : Type}

/-- **A split opening on a larger bundle.** The body of `w` runs through `widenStep route`, which
answers its oracle queries through `route`. The point set, the finish and the errors are those
of `w`.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks` -/
def SplitOpening.widen (w : SplitOpening O X C) (route : OracleMap J O) : SplitOpening J X C where
  Mid := w.Mid
  bodySpec := w.bodySpec
  bodyUniform := w.bodyUniform
  body := widenStep route w.body
  bodyError := w.bodyError
  Point := w.Point
  pointFintype := w.pointFintype
  pointSampleable := w.pointSampleable
  finish := w.finish
  pointError := w.pointError

/-- **A split opening on a larger bundle is sound** between the pulled-back languages. Let `w` be
sound from `input` through `mid` to `claims`, and let its body return its input data. Then
`w.widen route` is sound from `pullLanguage route input` through `pullLanguage route mid` to
`pullLanguage route claims`. The body uses `StageProof.Secure.widen`. The point reads the
mapped data. -/
theorem SplitOpening.Sound.widen {w : SplitOpening O X C} (route : OracleMap J O)
    (keeps : ∀ x, Keeps (w.body x)) {input : Set (X × O.Data)} {mid : Set (w.Mid × O.Data)}
    {claims : Set (C × O.Data)} (h : w.Sound input mid claims) :
    (w.widen route).Sound (pullLanguage route input) (pullLanguage route mid)
      (pullLanguage route claims) where
  body extra := by
    have hs := Integer.StageProof.Secure.widen route keeps (h.body fun _ => True) extra
    simp only [restrict_true] at hs
    exact hs
  finish_mem m d hm s := h.finish_mem m (route.f d) hm s
  point_le m d hm := h.point_le m (route.f d) hm

/-- **Every step of a split layer returns its input data**: every step of the layer, and the
body of the split opening. A split layer moves to a larger bundle only under this premise. -/
structure SplitLayer.KeepsData (v : SplitLayer O X) : Prop where
  /-- Every step of the layer returns its input data. -/
  layer : v.layer.KeepsData
  /-- The body of the split opening returns its input data. -/
  body : ∀ x, Keeps (v.split.body x)

/-- **A split layer on a larger bundle**: the layer and its split opening, both moved along
`route`. -/
def SplitLayer.widen (v : SplitLayer O X) (route : OracleMap J O) : SplitLayer J X :=
  ⟨v.layer.widen route, v.split.widen route⟩

/-- **A split layer on a larger bundle is sound** between the pulled-back languages, when every
step of it returns its input data. The true Sum-check claims of the moved layer are the pulled
back claims of `v.layer`, by definition. -/
theorem SplitLayer.Sound.widen {v : SplitLayer O X} (route : OracleMap J O) (keeps : v.KeepsData)
    {input output : Set (X × O.Data)} (h : v.Sound input output) :
    (v.widen route).Sound (pullLanguage route input) (pullLanguage route output) :=
  ⟨h.layer.widen route keeps.layer,
    let ⟨mid, hmid⟩ := h.split
    ⟨pullLanguage route mid, hmid.widen route keeps.body⟩⟩

/-- **A split stream on a larger bundle.** Its layers are the layers of `b` moved along `route`,
and its language before layer `i` is the language of `b` pulled back along `route`. The premise
`keeps` says that every step of every layer returns its input data.
`crates/binary-jolt-verifier/src/chains.rs::Chains` -/
def SplitStream.widen (b : SplitStream O X) (route : OracleMap J O)
    (keeps : ∀ v ∈ b.layers, v.KeepsData) : SplitStream J X where
  layers := b.layers.map fun v => v.widen route
  language i := pullLanguage route (b.language i)
  sound i h := by
    have hi : i < b.layers.length := by simpa using h
    simp only [List.getElem_map]
    exact (b.sound i hi).widen route (keeps _ (List.getElem_mem hi))

/-- The layers of a moved split stream are the moved layers. -/
theorem SplitStream.widen_layers (b : SplitStream O X) (route : OracleMap J O)
    (keeps : ∀ v ∈ b.layers, v.KeepsData) :
    (b.widen route keeps).layers = b.layers.map fun v => v.widen route :=
  rfl

end BinaryJoltQed.Piop.Chains
