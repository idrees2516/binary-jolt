import BinaryJoltQed.Piop.Chains.Defs.Layer
import BinaryJoltQed.Piop.Integer.Proofs.Stage.Widen

/-!
# A layer stream on a larger oracle bundle

The chain runs two streams on one bundle. A stream built on a smaller bundle `O` moves to a
larger bundle `J` through an oracle map `route : OracleMap J O`. Every step runs through
`widenStep`, and the summand and the report read the mapped data `route.f d`. The messages,
challenges, degrees and errors stay the same.

A step moves only when it returns its input data on every transcript (`StageProof.Keeps`). The
moved layer is then sound between the languages pulled back along `route`. The moved stream
needs that soundness, so it sits here beside the definitions. Lemmas about the moved stream are
in `Piop/Chains/Proofs/Widen.lean`.

## Main definitions

* `Layer.KeepsData`: every step of a layer returns its input data.
* `Layer.widen`, `LayerStream.widen`: a layer and a stream on the larger bundle.

## Main statements

* `restrict_true`: the side condition `True` changes nothing.
* `Layer.Sound.widen`: the moved layer is sound between the pulled-back languages.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open Interactive Interaction
open BinaryJoltQed.Piop.Integer.StageProof (Keeps widenStep pullLanguage)

variable {O J : OracleBundle} {X : Type}

/-- **Every step of a layer returns its input data**: the lone form, the opening and the
closing, on every input and every transcript. A layer moves to a larger bundle only under this
premise, since the moved step discards the output data of the step. -/
structure Layer.KeepsData (u : Layer O X) : Prop where
  /-- The lone form returns its input data. -/
  alone : ∀ x, Keeps (u.alone x)
  /-- The opening returns its input data. -/
  opening : ∀ x, Keeps (u.opening x)
  /-- The closing returns its input data. -/
  closing : ∀ e, Keeps (u.closing e)

/-- **A layer on a larger bundle.** Each step of `u` runs through `widenStep route`, which
answers its oracle queries through `route`. The summand and the report read the mapped data
`route.f d`. The messages, challenges, rounds, degrees, terms and errors are those of `u`.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks` -/
def Layer.widen (u : Layer O X) (route : OracleMap J O) : Layer J X where
  aloneSpec := u.aloneSpec
  aloneUniform := u.aloneUniform
  alone := widenStep route u.alone
  aloneError := u.aloneError
  Claim := u.Claim
  openSpec := u.openSpec
  openUniform := u.openUniform
  opening := widenStep route u.opening
  openError := u.openError
  claimedSum := u.claimedSum
  rounds := u.rounds
  degrees := u.degrees
  summand c d := u.summand c (route.f d)
  Report := u.Report
  report c r d := u.report c r (route.f d)
  term := u.term
  closeSpec := u.closeSpec
  closeUniform := u.closeUniform
  closing := widenStep route u.closing
  closeError := u.closeError

/-- The side condition `True` keeps every member of a language. -/
@[simp] theorem restrict_true (L : Set (X × O.Data)) : restrict L (fun _ => True) = L := by
  ext z
  simp [restrict]

/-- **A layer on a larger bundle is sound** between the pulled-back languages. Let `u` be sound
from `input` to `output`, and let every step of `u` return its input data. Then `u.widen route`
is sound from `pullLanguage route input` to `pullLanguage route output`.

Each step uses `StageProof.Secure.widen` on the security of `u` with the side condition `True`.
The premise `keeps` is the one `Secure.widen` asks. -/
theorem Layer.Sound.widen {u : Layer O X} (route : OracleMap J O) (keeps : u.KeepsData)
    {input output : Set (X × O.Data)} (h : u.Sound input output) :
    (u.widen route).Sound (pullLanguage route input) (pullLanguage route output) where
  alone extra := by
    have hs := Integer.StageProof.Secure.widen route keeps.alone (h.alone fun _ => True) extra
    simp only [restrict_true] at hs
    exact hs
  opening extra := by
    have hs := Integer.StageProof.Secure.widen route keeps.opening (h.opening fun _ => True) extra
    simp only [restrict_true] at hs
    exact hs
  degrees_pos := h.degrees_pos
  degreeOf_summand_le c d j := h.degreeOf_summand_le c (route.f d) j
  report_term c r d := h.report_term c r (route.f d)
  closing extra := by
    have hs := Integer.StageProof.Secure.widen route keeps.closing (h.closing fun _ => True) extra
    simp only [restrict_true] at hs
    exact hs

/-- **A stream on a larger bundle.** Its layers are the layers of `a` moved along `route`, and its
language before layer `i` is the language of `a` pulled back along `route`. The premise `keeps`
says that every step of every layer returns its input data.
`crates/binary-jolt-verifier/src/chains.rs::Chains` -/
def LayerStream.widen (a : LayerStream O X) (route : OracleMap J O)
    (keeps : ∀ u ∈ a.layers, u.KeepsData) : LayerStream J X where
  layers := a.layers.map fun u => u.widen route
  language i := pullLanguage route (a.language i)
  sound i h := by
    have hi : i < a.layers.length := by simpa using h
    simp only [List.getElem_map]
    exact (a.sound i hi).widen route (keeps _ (List.getElem_mem hi))

end BinaryJoltQed.Piop.Chains
