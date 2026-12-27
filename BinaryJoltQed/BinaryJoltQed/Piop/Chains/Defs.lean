import BinaryJoltQed.Piop.Chains.Defs.MergedTick

/-!
# End-aligned chains of layer sum-checks

A proof with both an arithmetic front and Keccak runs two streams of layer sum-checks side by
side (`LayerStream`). The streams are *end-aligned*: their last layers meet in the same tick.
The longer stream first runs its extra layers alone. Every later tick is *shared*: it batches one
layer of each stream into a single Sum-check (`tick`).

`chains` takes two optional streams, as Rust does. Without the second stream it is the first
stream alone, and the reverse.

Rust draws the second opening's last point and the two batching coefficients as one challenge.
`mergedChains` is the chain whose shared ticks do so (`mergedTick`). Its second stream carries a
split opening for each layer (`SplitStream`).

## Main definitions

* `chains`, `chainsSpec`, `chainsError`: the end-aligned chain of two optional streams.
* `chainsInput`, `chainsOutput`: its input and output languages.
* `SplitLayer`, `SplitStream`: a layer and a stream whose openings are split at the last draw.
* `mergedChains`, `mergedChainsSpec`, `mergedChainsError`: the chain with merged shared ticks.

## Main statements

None here; see `BinaryJoltQed.Piop.Chains.Proofs`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open Interactive Interaction PFunctor CoreDefinitions Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X Y : Type}

/-! ### End alignment -/

/-- The messages and challenges of two end-aligned lists of layers, both in reverse protocol
order. While both lists have layers, their heads form the last shared tick. Once one list is
empty, the rest of the other list runs alone first. -/
def alignedSpecRev : List (Layer O X) → List (Layer O Y) → OracleProtocolSpec
  | [], [] => aloneSpecRev ([] : List (Layer O X))
  | u :: us, [] => aloneSpecRev (u :: us)
  | [], v :: vs => aloneSpecRev (v :: vs)
  | u :: us, v :: vs => FreeM.append (alignedSpecRev us vs) fun _ => tickSpec u v

/-- The challenges of two end-aligned lists of layers are uniform. -/
instance alignedSpecRev.uniform : (us : List (Layer O X)) → (vs : List (Layer O Y)) →
    Choreo.HasUniformChallenges (alignedSpecRev us vs)
  | [], [] => aloneSpecRev.uniform ([] : List (Layer O X))
  | u :: us, [] => aloneSpecRev.uniform (u :: us)
  | [], v :: vs => aloneSpecRev.uniform (v :: vs)
  | u :: us, v :: vs =>
    have := alignedSpecRev.uniform us vs
    Choreo.HasUniformChallenges.append (alignedSpecRev us vs) fun _ => tickSpec u v

/-- **Two end-aligned lists of layers**, both in reverse protocol order. Their heads are the last
layers, and they meet in the last shared tick. Removing both heads leaves the earlier ticks.
When one list runs out, the other list's remaining layers run alone, before every shared tick.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains` -/
def alignedRev : (us : List (Layer O X)) → (vs : List (Layer O Y)) →
    Step O (X × Y) (X × Y) (alignedSpecRev us vs)
  | [], [] => frameFirst (aloneRev ([] : List (Layer O X)))
  | u :: us, [] => frameFirst (aloneRev (u :: us))
  | [], v :: vs => frameSecond (aloneRev (v :: vs))
  | u :: us, v :: vs => fun x => (alignedRev us vs x).bind (tick u v)

/-- The round-by-round error of `alignedRev`: each challenge is charged the error of its layer
run alone or of its shared tick. -/
def alignedErrorRev : (us : List (Layer O X)) → (vs : List (Layer O Y)) →
    ChallengeNode oracleRoles (alignedSpecRev us vs) → ℝ≥0∞
  | [], [] => aloneErrorRev ([] : List (Layer O X))
  | u :: us, [] => aloneErrorRev (u :: us)
  | [], v :: vs => aloneErrorRev (v :: vs)
  | u :: us, v :: vs => combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (alignedSpecRev us vs)
      (fun _ => tickSpec u v) (alignedErrorRev us vs) fun _ => tickError u v

/-! ### The chain of two optional streams -/

/-- **The messages and challenges of the chain** of two optional streams. -/
def chainsSpec : Option (LayerStream O X) → Option (LayerStream O Y) → OracleProtocolSpec
  | some a, some b => alignedSpecRev a.layers.reverse b.layers.reverse
  | some a, none => aloneSpecRev a.layers.reverse
  | none, some b => aloneSpecRev b.layers.reverse
  | none, none => OracleProtocolSpec.done

/-- The challenges of the chain are uniform. -/
instance chainsSpec.uniform : (first : Option (LayerStream O X)) →
    (second : Option (LayerStream O Y)) → Choreo.HasUniformChallenges (chainsSpec first second)
  | some a, some b => alignedSpecRev.uniform a.layers.reverse b.layers.reverse
  | some a, none => aloneSpecRev.uniform a.layers.reverse
  | none, some b => aloneSpecRev.uniform b.layers.reverse
  | none, none => Choreo.HasUniformChallenges.done

/-- **The end-aligned chain of two optional streams.** The statement is a pair: the first
stream's statement and the second stream's statement.
* With both streams, the longer stream first runs its extra layers alone. Then each shared tick
  batches one layer of each stream (`tick`), until both streams end together.
* With one stream, it runs alone, and the absent stream's statement passes through unchanged.
* With neither stream, nothing happens.

`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains`,
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def chains : (first : Option (LayerStream O X)) → (second : Option (LayerStream O Y)) →
    Step O (X × Y) (X × Y) (chainsSpec first second)
  | some a, some b => alignedRev a.layers.reverse b.layers.reverse
  | some a, none => frameFirst a.alone
  | none, some b => frameSecond b.alone
  | none, none => fun x => Choreo.done x (OracleMap.id O)

/-- **The round-by-round error of the chain**: each challenge is charged the error of the layer
or shared tick it belongs to (`aloneErrorRev`, `tickError`). -/
def chainsError : (first : Option (LayerStream O X)) → (second : Option (LayerStream O Y)) →
    ChallengeNode oracleRoles (chainsSpec first second) → ℝ≥0∞
  | some a, some b => alignedErrorRev a.layers.reverse b.layers.reverse
  | some a, none => aloneErrorRev a.layers.reverse
  | none, some b => aloneErrorRev b.layers.reverse
  | none, none => fun _ => 0

/-- The language before the first layer of an optional stream; everything when it is absent. -/
def startLanguage : Option (LayerStream O X) → Set (X × O.Data)
  | some a => a.language 0
  | none => Set.univ

/-- The language after the last layer of an optional stream; everything when it is absent. -/
def endLanguage : Option (LayerStream O X) → Set (X × O.Data)
  | some a => a.language a.layers.length
  | none => Set.univ

/-- **The input language of the chain**: both streams' claims before their first layers. -/
def chainsInput (first : Option (LayerStream O X)) (second : Option (LayerStream O Y)) :
    Set ((X × Y) × O.Data) :=
  pairLanguage (startLanguage first) (startLanguage second)

/-- **The output language of the chain**: both streams' claims after their last layers. -/
def chainsOutput (first : Option (LayerStream O X)) (second : Option (LayerStream O Y)) :
    Set ((X × Y) × O.Data) :=
  pairLanguage (endLanguage first) (endLanguage second)

/-! ### The chain with merged ticks -/

/-- **A layer with its opening split at the last draw.** The merged tick runs the split opening
`split` in place of the opening of `layer`. The lone form stays the layer's own. -/
structure SplitLayer (O : OracleBundle) (Stmt : Type) where
  /-- The layer. -/
  layer : Layer O Stmt
  /-- The layer's opening, split at its last draw. -/
  split : SplitOpening O Stmt layer.Claim

/-- **A split layer is sound** from `input` to `output`.
* `layer`: the layer is sound (`Layer.Sound`).
* `split`: the split opening reduces `input` to the layer's true Sum-check claims. Some language
  `mid` lies between its body and its point (`SplitOpening.Sound`). -/
structure SplitLayer.Sound (v : SplitLayer O X) (input output : Set (X × O.Data)) : Prop where
  /-- The layer is sound. -/
  layer : v.layer.Sound input output
  /-- The split opening is sound through some language after its body. -/
  split : ∃ mid, v.split.Sound input mid v.layer.claimLanguage

/-- **A stream of split layers**, in protocol order, with the language before each layer. Every
layer is sound between the languages before and after it. -/
structure SplitStream (O : OracleBundle) (Stmt : Type) where
  /-- The layers in protocol order. -/
  layers : List (SplitLayer O Stmt)
  /-- The language before layer `i`. -/
  language : ℕ → Set (Stmt × O.Data)
  /-- Each layer is sound between the languages before and after it. -/
  sound : ∀ i (h : i < layers.length), layers[i].Sound (language i) (language (i + 1))

/-- **The stream of the layers alone**, forgetting the split openings. -/
def SplitStream.toStream (b : SplitStream O Y) : LayerStream O Y where
  layers := b.layers.map SplitLayer.layer
  language := b.language
  sound i h := by
    rw [List.getElem_map]
    exact (b.sound i (by simpa using h)).layer

/-- The messages and challenges of two end-aligned lists of layers with merged shared ticks, both
in reverse protocol order. It is `alignedSpecRev` with `mergedTickSpec` for each shared tick. -/
def mergedAlignedSpecRev : List (Layer O X) → List (SplitLayer O Y) → OracleProtocolSpec
  | [], [] => aloneSpecRev ([] : List (Layer O X))
  | u :: us, [] => aloneSpecRev (u :: us)
  | [], v :: vs => aloneSpecRev ((v :: vs).map SplitLayer.layer)
  | u :: us, v :: vs =>
    FreeM.append (mergedAlignedSpecRev us vs) fun _ => mergedTickSpec u v.layer v.split

/-- The challenges of two end-aligned lists with merged shared ticks are uniform. -/
instance mergedAlignedSpecRev.uniform : (us : List (Layer O X)) → (vs : List (SplitLayer O Y)) →
    Choreo.HasUniformChallenges (mergedAlignedSpecRev us vs)
  | [], [] => aloneSpecRev.uniform ([] : List (Layer O X))
  | u :: us, [] => aloneSpecRev.uniform (u :: us)
  | [], v :: vs => aloneSpecRev.uniform ((v :: vs).map SplitLayer.layer)
  | u :: us, v :: vs =>
    have := mergedAlignedSpecRev.uniform us vs
    Choreo.HasUniformChallenges.append (mergedAlignedSpecRev us vs) fun _ =>
      mergedTickSpec u v.layer v.split

/-- **Two end-aligned lists of layers with merged shared ticks**, both in reverse protocol order.
It is `alignedRev` with `mergedTick` for each shared tick. Each shared tick draws the second
layer's last point and the two batching coefficients as one challenge.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def mergedAlignedRev : (us : List (Layer O X)) → (vs : List (SplitLayer O Y)) →
    Step O (X × Y) (X × Y) (mergedAlignedSpecRev us vs)
  | [], [] => frameFirst (aloneRev ([] : List (Layer O X)))
  | u :: us, [] => frameFirst (aloneRev (u :: us))
  | [], v :: vs => frameSecond (aloneRev ((v :: vs).map SplitLayer.layer))
  | u :: us, v :: vs => fun x => (mergedAlignedRev us vs x).bind (mergedTick u v.layer v.split)

/-- The round-by-round error of `mergedAlignedRev`: each challenge is charged the error of its
layer run alone or of its merged tick (`mergedTickError`). -/
def mergedAlignedErrorRev : (us : List (Layer O X)) → (vs : List (SplitLayer O Y)) →
    ChallengeNode oracleRoles (mergedAlignedSpecRev us vs) → ℝ≥0∞
  | [], [] => aloneErrorRev ([] : List (Layer O X))
  | u :: us, [] => aloneErrorRev (u :: us)
  | [], v :: vs => aloneErrorRev ((v :: vs).map SplitLayer.layer)
  | u :: us, v :: vs =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (mergedAlignedSpecRev us vs)
      (fun _ => mergedTickSpec u v.layer v.split) (mergedAlignedErrorRev us vs) fun _ =>
        mergedTickError u v.layer v.split

/-- **The messages and challenges of the chain with merged ticks** of two optional streams. -/
def mergedChainsSpec : Option (LayerStream O X) → Option (SplitStream O Y) → OracleProtocolSpec
  | some a, some b => mergedAlignedSpecRev a.layers.reverse b.layers.reverse
  | some a, none => aloneSpecRev a.layers.reverse
  | none, some b => aloneSpecRev b.toStream.layers.reverse
  | none, none => OracleProtocolSpec.done

/-- The challenges of the chain with merged ticks are uniform. -/
instance mergedChainsSpec.uniform : (first : Option (LayerStream O X)) →
    (second : Option (SplitStream O Y)) →
    Choreo.HasUniformChallenges (mergedChainsSpec first second)
  | some a, some b => mergedAlignedSpecRev.uniform a.layers.reverse b.layers.reverse
  | some a, none => aloneSpecRev.uniform a.layers.reverse
  | none, some b => aloneSpecRev.uniform b.toStream.layers.reverse
  | none, none => Choreo.HasUniformChallenges.done

/-- **The end-aligned chain of two optional streams, with merged shared ticks.** It is `chains`
with `mergedTick` for each shared tick. Each shared tick draws the second layer's last point and
the two batching coefficients as one challenge, as Rust does. The second stream carries the split
openings. Without both streams, it is `chains` of the streams alone.

`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def mergedChains : (first : Option (LayerStream O X)) → (second : Option (SplitStream O Y)) →
    Step O (X × Y) (X × Y) (mergedChainsSpec first second)
  | some a, some b => mergedAlignedRev a.layers.reverse b.layers.reverse
  | some a, none => frameFirst a.alone
  | none, some b => frameSecond b.toStream.alone
  | none, none => fun x => Choreo.done x (OracleMap.id O)

/-- **The round-by-round error of the chain with merged ticks**: each challenge is charged the
error of its layer run alone or of its merged tick (`aloneErrorRev`, `mergedTickError`). The merged
draw of a tick costs `pointError + 1/|F|` on one node. -/
def mergedChainsError : (first : Option (LayerStream O X)) →
    (second : Option (SplitStream O Y)) →
    ChallengeNode oracleRoles (mergedChainsSpec first second) → ℝ≥0∞
  | some a, some b => mergedAlignedErrorRev a.layers.reverse b.layers.reverse
  | some a, none => aloneErrorRev a.layers.reverse
  | none, some b => aloneErrorRev b.toStream.layers.reverse
  | none, none => fun _ => 0

end BinaryJoltQed.Piop.Chains
