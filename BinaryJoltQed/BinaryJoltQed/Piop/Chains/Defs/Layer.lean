import ArkLib.Interactive.Choreo.Lift
import BinaryJoltQed.Piop.Hosted.Proofs.Batch

/-!
# Layers and streams of layer sum-checks

A proof with both an arithmetic front and Keccak runs two streams of layer sum-checks side by
side. The first stream is the BitZ forest of the front; the second is the Keccak GKR chain. This
file defines what one stream must provide.

A stream is abstract here (`LayerStream`). It lists its layers in protocol order, with a
language before and after every layer. Each layer (`Layer`) comes in two forms.
* Its *lone form* is a whole reduction from the claim on this layer to the claim on the next.
* Its *member form* splits the layer into an opening, a Sum-check summand, a report and a
  closing, so that a shared tick can batch it with a layer of the other stream.

The two forms differ in Rust: a lone Keccak layer encodes its rounds differently from a Keccak
layer inside a shared tick. So a stream supplies both. `Layer.Sound` lists what each form must
satisfy. The Keccak GKR chain is the instance `BinaryJoltQed.Piop.Keccak.keccakStream`, in
`BinaryJoltQed.Piop.Keccak.Chains.Proofs.Stream`. An adapter that makes the BitZ forest a
`LayerStream` is planned work and does not exist yet. `BinaryJoltQed.Piop.Chains.Example` gives a
small instance, `productStream`.

Every step must be perfectly complete. A Keccak layer draws its product point outside the
subfield $\mathbb{F}_{2^{64}}$. Rust redraws a point in that subfield at most three times, then
rejects. A Keccak instance should model the conditional ideal draw: uniform outside the subfield.
Rust's literal sampler then aborts an honest layer with probability at most $2^{-256}$. That
allowance belongs at the concrete transcript, not in these statements.

## Main definitions

* `Layer`, `Layer.Sound`: one layer, and what its soundness must provide.
* `Layer.claimLanguage`, `Layer.reportLanguage`: true Sum-check claims and honest reports.
* `LayerStream`, `LayerStream.alone`: a stream of layers, and the stream run alone.
* `frameFirst`, `frameSecond`, `pairLanguage`: a step on one statement of a pair.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open Interactive Interaction PFunctor CoreDefinitions Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X Y : Type}

/-! ### Layers and streams -/

/-- **A language with a side condition on the oracle data.** `restrict L extra` keeps the pairs
of `L` whose data satisfies `extra`. A layer must stay secure when such a side condition rides
along. In a chain, the side condition is the claim of the other stream. -/
def restrict {S : Type} (L : Set (S × O.Data)) (extra : O.Data → Prop) : Set (S × O.Data) :=
  {x | x ∈ L ∧ extra x.2}

/-- **One layer of a stream of layer sum-checks**, with statements of type `Stmt` and the oracles
`O` attached throughout.

The lone form `alone` reduces the claim on this layer to the claim on the next layer. Its
messages and challenges are `aloneSpec`, and `aloneError` is its round-by-round error.

The member form has three steps around the batched rounds.
1. `opening` reduces the layer claim to a Sum-check claim of type `Claim`. Its claimed sum is
   `claimedSum`. The summand `summand` has `rounds` variables, and round `j` has degree at most
   `degrees j`. The opening may draw challenges of its own. A Keccak layer draws its product
   point here.
2. After the rounds end at a point `r`, the prover sends a report of type `Report`. The honest
   report is `report`. The verifier computes the term `term` from the report. The honest report's
   term is the summand at `r`.
3. `closing` reduces the claim that the report is honest to the claim on the next layer.

`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_layer`,
`crates/binary-jolt-keccak-gkr/src/verify.rs::verify_layer` -/
structure Layer (O : OracleBundle) (Stmt : Type) where
  /-- The messages and challenges of the lone form. -/
  aloneSpec : OracleProtocolSpec
  /-- The challenges of the lone form are uniform. -/
  [aloneUniform : Choreo.HasUniformChallenges aloneSpec]
  /-- The layer run alone, from the claim on this layer to the claim on the next. -/
  alone : Step O Stmt Stmt aloneSpec
  /-- The round-by-round error of the lone form at each challenge. -/
  aloneError : ChallengeNode oracleRoles aloneSpec → ℝ≥0∞
  /-- What the verifier knows after the opening, including the Sum-check claim. -/
  Claim : Type
  /-- The messages and challenges of the opening. -/
  openSpec : OracleProtocolSpec
  /-- The challenges of the opening are uniform. -/
  [openUniform : Choreo.HasUniformChallenges openSpec]
  /-- The opening, from the claim on this layer to a Sum-check claim. -/
  opening : Step O Stmt Claim openSpec
  /-- The round-by-round error of the opening at each challenge. -/
  openError : ChallengeNode oracleRoles openSpec → ℝ≥0∞
  /-- The claimed sum of the summand over the Boolean cube. -/
  claimedSum : Claim → F128
  /-- The number of Sum-check rounds of the layer. -/
  rounds : ℕ
  /-- The degree bound of each round. -/
  degrees : Fin rounds → ℕ
  /-- The summand of the layer, a polynomial in its `rounds` variables. -/
  summand : Claim → O.Data → MvPolynomial (Fin rounds) F128
  /-- The values the prover reports at the final point. -/
  Report : Type
  /-- The honest report at a point. -/
  report : Claim → (Fin rounds → F128) → O.Data → Report
  /-- The term the verifier computes from a report at a point. -/
  term : Claim → (Fin rounds → F128) → Report → F128
  /-- The messages and challenges of the closing. -/
  closeSpec : OracleProtocolSpec
  /-- The challenges of the closing are uniform. -/
  [closeUniform : Choreo.HasUniformChallenges closeSpec]
  /-- The closing, from the claim, the point and the report to the claim on the next layer. -/
  closing : Step O (Claim × (Fin rounds → F128) × Report) Stmt closeSpec
  /-- The round-by-round error of the closing at each challenge. -/
  closeError : ChallengeNode oracleRoles closeSpec → ℝ≥0∞

attribute [instance] Layer.aloneUniform Layer.openUniform Layer.closeUniform

/-- The statement after the member form of `u` has sent its report: the claim, the layer's own
point and the report. -/
abbrev Layer.Ending (u : Layer O X) : Type :=
  u.Claim × (Fin u.rounds → F128) × u.Report

/-- **The true Sum-check claims of a layer**: the claimed sum is the sum of the summand over the
Boolean cube. -/
def Layer.claimLanguage (u : Layer O X) : Set (u.Claim × O.Data) :=
  {c | u.claimedSum c.1 = cubeSum (u.summand c.1 c.2)}

/-- **The honest reports of a layer**: the report equals the honest report at the claim, the
point and the data.

A report with the right term need not be honest. BitZ children $(1,0,0,0)$ and $(0,0,0,0)$
have the same product. The child selector $(0,0)$ then gives different next claims. So the
closing starts from honest reports, and it must catch a dishonest report itself.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::absorb_children` (`draw_child`) -/
def Layer.reportLanguage (u : Layer O X) : Set (u.Ending × O.Data) :=
  {z | z.1.2.2 = u.report z.1.1 z.1.2.1 z.2}

/-- **What a layer must provide**, for the language `input` before it and `output` after it.
Every step is complete and round-by-round sound (`Hosted.Secure`). Each security statement
holds for every side condition `extra` on the data, which the step must leave alone.
* `alone`: the lone form reduces `input` to `output`.
* `opening`: the opening reduces `input` to true Sum-check claims.
* `degrees_pos`, `degreeOf_summand_le`: every round has degree at least one, and the summand
  respects the degrees. The verifier needs a positive degree to recover the round polynomial.
* `report_term`: the honest report gives the summand's value. The terminal check of a tick
  then passes on honest reports. Conversely, a check that passes with honest reports proves the
  final claim of the rounds.
* `closing`: the closing reduces honest reports to `output`. It must catch a dishonest report,
  for example with a random child selector or a random coefficient, even when its term is right.

The side condition lets a tick run a layer of one stream while the claim of the other stream
waits. -/
structure Layer.Sound (u : Layer O X) (input output : Set (X × O.Data)) : Prop where
  /-- The lone form is secure from `input` to `output`. -/
  alone : ∀ extra : O.Data → Prop, Secure True u.alone (restrict input extra)
    (restrict output extra) (restrict output extra) u.aloneError
  /-- The opening is secure from `input` to true Sum-check claims. -/
  opening : ∀ extra : O.Data → Prop, Secure True u.opening (restrict input extra)
    (restrict u.claimLanguage extra) (restrict u.claimLanguage extra) u.openError
  /-- Every round has degree at least one. -/
  degrees_pos : ∀ j, 1 ≤ u.degrees j
  /-- The summand respects the degree of every round. -/
  degreeOf_summand_le : ∀ c data j, (u.summand c data).degreeOf j ≤ u.degrees j
  /-- The honest report gives the summand's value. -/
  report_term : ∀ c point data,
    u.term c point (u.report c point data) = MvPolynomial.eval point (u.summand c data)
  /-- The closing is secure from honest reports to `output`. -/
  closing : ∀ extra : O.Data → Prop, Secure True u.closing (restrict u.reportLanguage extra)
    (restrict output extra) (restrict output extra) u.closeError

/-- **A stream of layer sum-checks**: its layers in protocol order and a language before every
layer. `language i` holds before layer `i`, and `language layers.length` after the last layer.
Every layer is sound between its two languages (`Layer.Sound`).
`crates/binary-jolt-verifier/src/chains.rs::Chains` -/
structure LayerStream (O : OracleBundle) (Stmt : Type) where
  /-- The layers in protocol order. -/
  layers : List (Layer O Stmt)
  /-- The language before layer `i`. -/
  language : ℕ → Set (Stmt × O.Data)
  /-- Each layer is sound between the languages before and after it. -/
  sound : ∀ i (h : i < layers.length), layers[i].Sound (language i) (language (i + 1))

/-! ### A stream alone -/

/-- The messages and challenges of the lone forms of a list of layers, given in reverse protocol
order: the head of the list is the last layer. -/
def aloneSpecRev : List (Layer O X) → OracleProtocolSpec
  | [] => OracleProtocolSpec.done
  | u :: us => FreeM.append (aloneSpecRev us) fun _ => u.aloneSpec

/-- The lone forms of a list of layers have uniform challenges. -/
instance aloneSpecRev.uniform : (us : List (Layer O X)) →
    Choreo.HasUniformChallenges (aloneSpecRev us)
  | [] => Choreo.HasUniformChallenges.done
  | u :: us =>
    have := aloneSpecRev.uniform us
    Choreo.HasUniformChallenges.append (aloneSpecRev us) fun _ => u.aloneSpec

/-- **The lone forms of a list of layers run in sequence.** The list is in reverse protocol
order, so `u :: us` runs the layers of `us` first and `u` last. -/
def aloneRev : (us : List (Layer O X)) → Step O X X (aloneSpecRev us)
  | [] => fun x => Choreo.done x (OracleMap.id O)
  | u :: us => fun x => (aloneRev us x).bind u.alone

/-- The round-by-round error of `aloneRev`: each challenge is charged the error of its layer. -/
def aloneErrorRev :
    (us : List (Layer O X)) → ChallengeNode oracleRoles (aloneSpecRev us) → ℝ≥0∞
  | [] => fun _ => 0
  | u :: us => combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (aloneSpecRev us)
      (fun _ => u.aloneSpec) (aloneErrorRev us) fun _ => u.aloneError

/-- **A stream run alone**: the lone form of every layer, in protocol order.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_isolated_forest` -/
def LayerStream.alone (a : LayerStream O X) : Step O X X (aloneSpecRev a.layers.reverse) :=
  aloneRev a.layers.reverse

/-! ### Carrying the other stream's statement -/

/-- **Run a step on the first statement of a pair** and carry the second statement unchanged. -/
def frameFirst {X' : Type} {p : OracleProtocolSpec} (s : Step O X X' p) :
    Step O (X × Y) (X' × Y) p :=
  fun x => (s x.1).mapStmt fun x' => (x', x.2)

/-- **Run a step on the second statement of a pair** and carry the first statement unchanged. -/
def frameSecond {Y' : Type} {p : OracleProtocolSpec} (s : Step O Y Y' p) :
    Step O (X × Y) (X × Y') p :=
  fun x => (s x.2).mapStmt fun y' => (x.1, y')

/-- The pairs of statements whose first entry lies in `L` and whose second entry lies in `M`,
with the same oracle data. -/
def pairLanguage (L : Set (X × O.Data)) (M : Set (Y × O.Data)) : Set ((X × Y) × O.Data) :=
  {z | (z.1.1, z.2) ∈ L ∧ (z.1.2, z.2) ∈ M}

end BinaryJoltQed.Piop.Chains
