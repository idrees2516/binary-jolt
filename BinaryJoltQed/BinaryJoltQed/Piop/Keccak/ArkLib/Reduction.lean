import BinaryJoltQed.Piop.Keccak.ArkLib.ProtocolSpec
import BinaryJoltQed.Piop.Keccak.Proofs.HonestProver

/-!
# The Keccak GKR as an ArkLib oracle reduction

The prover has committed the boundary table and the output table. The reduction turns a claim
about the output lanes into openings of these two tables, in the message and challenge order of
`crates/binary-jolt-keccak-gkr/src/verify.rs:255` (`verify`):
1. the verifier draws the head point, and the prover sends the committed scalar for more than one
   segment;
2. each of the `depth` layers checks the product coefficients, draws `s`, runs the pack, segment
   and position rounds, checks the terminal values and draws `β`;
3. the tail runs the middle slot rounds and checks the middle word, runs the low and input slot
   rounds, checks the slices and draws `ρ`.

The verifier makes the same checks as `verifyReduction` and outputs the same openings. The honest
prover sends the messages of `honestReductionProver`. Its head and chain are explicit terms.

## Main definitions

* `KeccakTables`, `tablesInterface`, `keccakTables`: the committed tables as an oracle.
* `drawChallenge`, `sendValues`, `sumcheckRound`, `sumcheckRounds`: the shared building blocks.
* `honestProver`: the prover whose messages the honest party sends.
* `openLayer`, `closeLayer`, `keccakLayerWith`, `keccakLayer`: one layer.
* `sendMiddleWord`, `closeTail`, `keccakTail`: the tail.
* `keccakGkr`: the whole reduction.
* `inputLanguage`, `outputLanguage`: the true output claims and the true openings.

## Implementation notes

The verifier never queries the tables: its output claims are openings that later protocols
discharge against the same tables.

-- NOTE: Rust draws the product point `s` again while it lies in a proper subfield, and fails after
-- four draws (`crates/binary-jolt-keccak-gkr/src/transcript.rs:130`, `product_point`). Here `s` is
-- uniform on `productPoints`, as in `layerSpace`.
-/

namespace BinaryJoltQed.Piop.Keccak

open scoped BigOperators Interactive.Choreo.ProtocolNotation
open Interactive Interaction OracleComp

/-! ### The committed tables -/

/-- The tables that the prover has committed before the reduction. `start inst m` is the state
of instance `inst` at the start of segment `m`, and `outputs inst` its final state.
`crates/binary-jolt-keccak-gkr/src/claims.rs:29`, `Claims` -/
structure KeccakTables where
  /-- The state of each instance at the start of each segment. -/
  start : States
  /-- The output state of each instance. -/
  outputs : ℕ → BitState

variable {F : Type} [Field F]

/-- The multilinear extension of a bit table in `vars` variables at `point`. An opening `o` of
`table` holds exactly when `o.value = tableValue o.point table`. -/
def tableValue {vars : ℕ} (point : Fin vars → F) (table : ℕ → ZMod 2) : F :=
  ∑ b : Fin (2 ^ vars), eqAt point b.val * bitValue (table b)

/-- Oracle access to the committed tables. A query is a point of the boundary table (`inl`) or of
the output table (`inr`). The answer is the multilinear extension of that table at the point. -/
@[reducible]
def tablesInterface (shape : Shape) (F : Type) [Field F] : OracleInterface KeccakTables where
  Query := (Fin (shape.nLog + shape.slotLog + 6) → F) ⊕ (Fin (shape.nLog + 5 + 6) → F)
  spec := ((Fin (shape.nLog + shape.slotLog + 6) → F) ⊕ (Fin (shape.nLog + 5 + 6) → F)) →ₒ F
  answer tables := Sum.elim (fun point => tableValue point (boundaryTable shape tables.start))
    (fun point => tableValue point (outputTable shape.nLog tables.outputs))

/-- The committed tables as an oracle, with the interface `tablesInterface`. -/
@[reducible]
def keccakTables (shape : Shape) (F : Type) [Field F] : OracleBundle :=
  OracleBundle.of KeccakTables (tablesInterface shape F)

/-! ### Building blocks -/

section Blocks

variable {S : Type} (B : OracleBundle)

/-- The verifier draws a challenge of type `C` and outputs it. The input statement is ignored.
`crates/binary-jolt-keccak-gkr/src/verify.rs:317`, `start` -/
def drawChallenge (C : Type) : Choreo.OracleScript S B C B (drawProtocolSpec C) :=
  protocol
    input _, oracles tables
    verifier sends challenge c : C
    output c, oracles tables

/-- The prover sends `honest` read on the tables, a vector of `count` field elements. A vector of
length zero makes no move. The input statement is ignored.
`crates/binary-jolt-keccak-gkr/src/verify.rs:317`, `start` -/
def sendValues (F : Type) : (count : ℕ) → (B.Data → Fin count → F) →
    Choreo.OracleScript S B (Fin count → F) B (valuesProtocolSpec F count)
  | 0, _ =>
    protocol
      input _, oracles tables
      output Fin.elim0, oracles tables
  | count + 1, honest =>
    protocol
      input _, oracles tables
      prover sends values : Fin (count + 1) → F := honest tables
      output values, oracles tables

variable {M : Type} {n : ℕ}

/-- **Sum-check round `i`.** The statement is the point so far and the running value. The prover
sends the coefficients `honest tables i point`. The verifier draws `x` and sets coordinate `i` of
the point to `x`. It updates the value to `step i coefficients x value`. The honest prover reads
the point so far, whose coordinates from `i` on are still zero.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:249`, `Transcript::sumcheck_round` -/
def sumcheckRound (step : Fin n → M → F → F → F) (honest : B.Data → Fin n → (Fin n → F) → M)
    (i : Fin n) :
    Choreo.OracleScript ((Fin n → F) × F) B ((Fin n → F) × F) B (roundProtocolSpec M F) :=
  protocol
    input state, oracles tables
    prover sends coefficients : M := honest tables i state.1
    verifier sends challenge x : F
    output (Function.update state.1 i x, step i coefficients x state.2), oracles tables

/-- **`n` sum-check rounds** from the claimed value `start`. It outputs the point of the `n`
challenges and the final running value.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:278`, `sumcheck` -/
def sumcheckRounds (n : ℕ) (step : Fin n → M → F → F → F)
    (honest : B.Data → Fin n → (Fin n → F) → M) :
    Choreo.OracleScript F B ((Fin n → F) × F) B (roundsProtocolSpec M F n) :=
  protocol
    input start
    repeat i < n from ((0 : Fin n → F), start), statement ((Fin n → F) × F), oracles B,
        protocol (roundProtocolSpec M F)
      run sumcheckRound B step honest i
    input final, oracles tables
    output final, oracles tables

end Blocks

/-! ### The honest prover -/

/-- **The honest prover.** It is `honestReductionProver` on the segment starts of `tables`. Its
messages make `verifyReduction` accept with true openings of `tables` for every choice of
challenges, when the output claim holds (`honestReductionProver_complete`).
`crates/binary-jolt-keccak-gkr/src/backend.rs:243`, `GkrSchedule::prove_head` -/
noncomputable def honestProver [DecidableEq F] (params : Params F) {shape : Shape}
    (output : OutputClaim shape F) (tables : KeccakTables) :
    ReductionProver shape F params.rmfe.productBits :=
  honestReductionProver params output tables.start

/-- The honest prover of layer `k`. It reads the challenges of the layers before `k` only.
`crates/binary-jolt-keccak-gkr/src/backend.rs:404`, `ProvingClaim::prove_layer` -/
noncomputable def layerProver [DecidableEq F] (params : Params F) {shape : Shape}
    (output : OutputClaim shape F) (head : HeadChallenges shape F) (tables : KeccakTables)
    (layers : Fin shape.depth → LayerChallenges shape F) (k : Fin shape.depth) :
    LayerProver shape F params.rmfe.productBits :=
  (honestProver params output tables).chain head k (layersBefore layers k.val)

/-- The honest prover of the tail, which reads the challenges of every layer.
`crates/binary-jolt-keccak-gkr/src/backend.rs:559`, `ProvingClaim::prove_tail` -/
noncomputable def tailProver [DecidableEq F] (params : Params F) {shape : Shape}
    (output : OutputClaim shape F) (head : HeadChallenges shape F) (tables : KeccakTables)
    (layers : Fin shape.depth → LayerChallenges shape F) : TailProver shape F :=
  (honestProver params output tables).tail head layers

/-! ### One layer -/

/-- The statement between layers: the challenges of the layers so far, zero for later layers,
and the current layer claim. -/
structure LayerState (shape : Shape) (F : Type) where
  /-- The challenges of each layer so far. -/
  layers : Fin shape.depth → LayerChallenges shape F
  /-- The claim about the states before the layers so far. -/
  claim : Claim shape F

variable [DecidableEq F]

/-- **The opening of layer `k`.** The prover sends the product coefficients, the verifier checks
their projection against `claim` and draws `s` from `productPoints`.

Rust draws `s` up to four times and rejects when all four draws lie in the subfield of order
`2 ^ 64`. Here `s` is drawn uniformly from `productPoints`, the field minus that subfield. This
is Rust's draw given that it succeeds (`fourDraw_uniform_productPoints`). Rust rejects at each
product point with the extra probability `fourDraw_fail` gives, `(2 ^ 64 / 2 ^ 128) ^ 4`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:122`, `layer_prologue` -/
def openLayer {S : Type} (params : Params F) {shape : Shape} (k : Fin shape.depth)
    (claim : Claim shape F)
    (honest : (keccakTables shape F).Data → Fin params.rmfe.productBits → F) :
    Choreo.OracleScript S (keccakTables shape F)
      ((Fin params.rmfe.productBits → F) × params.productPoints) (keccakTables shape F)
      (openLayerProtocolSpec params) :=
  protocol
    input _, oracles tables
    prover sends product : Fin params.rmfe.productBits → F := honest tables
    verifier checks "product" : checkProduct params.rmfe k claim product
    verifier sends challenge s : params.productPoints
    output (product, s), oracles tables

/-- **The close of layer `k`.** The prover sends the three terminal values. The verifier checks
the terminal expression against the value `value` after the rounds, draws `β` and forms the next
claim. It records the challenges `(s, pack, local, β)` of layer `k`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
def closeLayer {S : Type} (params : Params F) {shape : Shape} (state : LayerState shape F)
    (k : Fin shape.depth) (s : F) (pack : Fin shape.yVars → F) (localPoint : Fin localVars → F)
    (value : F) (honest : (keccakTables shape F).Data → Fin 3 → F) :
    Choreo.OracleScript S (keccakTables shape F) (LayerState shape F) (keccakTables shape F)
      (closeLayerProtocolSpec F) :=
  protocol
    input _, oracles tables
    prover sends terminals : Fin 3 → F := honest tables
    verifier checks "terminal" : layerTerm state.claim.weights
      (∑ i, instanceWeights params.rmfe s i) terminals localPoint = value
    verifier sends challenge beta : F
    output ⟨Function.update state.layers k (s, pack, localPoint, beta),
        nextClaim (instanceWeights params.rmfe s) pack localPoint beta terminals⟩,
      oracles tables

/-- **Layer `k` of the Keccak GKR, for a given honest prover.** It runs the opening, then the
`yVars` pack and segment rounds from the product polynomial at `s`. The eleven position rounds
and the close follow.

The argument `honest state tables` is the layer prover whose messages the honest party sends on
the layer state `state` and the tables. Only the honest messages read it. The verifier's checks
and challenges do not, so every choice of `honest` has the same verifier
(`oracleVerifier_keccakLayerWith`).
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
def keccakLayerWith (params : Params F) {shape : Shape} (k : Fin shape.depth)
    (honest : LayerState shape F → KeccakTables → LayerProver shape F params.rmfe.productBits) :
    Choreo.OracleScript (LayerState shape F) (keccakTables shape F) (LayerState shape F)
      (keccakTables shape F) (layerProtocolSpec params shape) :=
  protocol
    input state
    run opened ← openLayer params k state.claim fun tables => (honest state tables).product
    run pack ← fun _ => sumcheckRounds (keccakTables shape F) shape.yVars
      (fun j coefficients x value => eqRound (state.claim.point j) coefficients x value)
      (fun tables j point => (honest state tables).packRound opened.2 j point)
      (polyEval opened.1 opened.2)
    run positions ← fun _ => sumcheckRounds (keccakTables shape F) localVars
      (fun _ coefficients x value => cubicRound coefficients x value)
      (fun tables j point => (honest state tables).positionRound opened.2 pack.1 j point)
      pack.2
    run closeLayer params state k opened.2 pack.1 positions.1 positions.2 fun tables =>
      (honest state tables).terminals opened.2 pack.1 positions.1

/-- **Layer `k` of the Keccak GKR.** It is `keccakLayerWith` with the honest messages of
`layerProver`, which read the challenges of the layers before `k`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
noncomputable def keccakLayer (params : Params F) {shape : Shape} (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (k : Fin shape.depth) :
    Choreo.OracleScript (LayerState shape F) (keccakTables shape F) (LayerState shape F)
      (keccakTables shape F) (layerProtocolSpec params shape) :=
  keccakLayerWith params k fun state tables => layerProver params output head tables state.layers k

/-! ### The tail -/

/-- The slot point of the middle sum-check. It is the middle point for more than one segment.
For one segment the middle point is empty and this is zero.
`crates/binary-jolt-keccak-gkr/src/verify.rs:235`, `slot_sumcheck` -/
def middleSlotPoint {shape : Shape} (middleSlot : Fin shape.middleRoundCount → F) :
    Fin shape.slotLog → F :=
  fun i => if h : 1 < shape.segments then
    middleSlot ⟨i.val, by simp [Shape.middleRoundCount, h]⟩ else 0

/-- The value that the middle check compares with the middle sum-check. For more than one
segment it is the segment and lane factor times the middle word. For one segment it is zero.
`crates/binary-jolt-keccak-gkr/src/verify.rs:465-473`, `verify_tail_inner` -/
def middleExpected {shape : Shape} (head : HeadChallenges shape F)
    (middleSlot : Fin shape.middleRoundCount → F) (words : Fin shape.middleCount → F) : F :=
  if 1 < shape.segments then
    slotSegment head.1 (middleSlotPoint middleSlot) 1 (shape.segments - 1) *
        (∑ lane : Fin 25,
          eqAt (slotLane (middleSlotPoint middleSlot)) lane.val * eqAt head.2 lane.val) *
      committedScalar shape words
  else 0

/-- The middle opening. For more than one segment it is the word claim at the instance point and
the middle slot point. For one segment there is none.
`crates/binary-jolt-keccak-gkr/src/claims.rs:67`, `word_claim` -/
def middleOpening (params : Params F) {shape : Shape} (output : OutputClaim shape F)
    (middleSlot : Fin shape.middleRoundCount → F) (words : Fin shape.middleCount → F) :
    Option (Opening F (shape.nLog + shape.slotLog + 6)) :=
  if 1 < shape.segments then
    some (wordClaim params.wordBasis (Fin.append output.point (middleSlotPoint middleSlot))
      (committedScalar shape words))
  else none

/-- **The middle word.** For more than one segment the prover sends the middle word. The
verifier checks it against the value `value` after the middle rounds. For one segment nothing is
sent and the check compares zero with zero.
`crates/binary-jolt-keccak-gkr/src/verify.rs:465-473`, `verify_tail_inner` -/
def sendMiddleWord {S : Type} {shape : Shape} (head : HeadChallenges shape F)
    (middleSlot : Fin shape.middleRoundCount → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin shape.middleCount → F) :
    Choreo.OracleScript S (keccakTables shape F) (Fin shape.middleCount → F)
      (keccakTables shape F) (middleWordProtocolSpec shape F) :=
  protocol
    input _
    run words, oracles tables ← sendValues (keccakTables shape F) F shape.middleCount honest
    verifier checks "middle" : middleExpected head middleSlot words = value
    output words, oracles tables

/-- **The close of the tail.** The prover sends the 64 bit slices. The verifier checks them
against the value `value` after the input slot rounds, draws `ρ` and outputs the openings.
`crates/binary-jolt-keccak-gkr/src/verify.rs:486`, `verify_tail_inner` -/
def closeTail {S : Type} (params : Params F) {shape : Shape} (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (claim : Claim shape F)
    (middle : Option (Opening F (shape.nLog + shape.slotLog + 6))) (low : Fin 4 → F)
    (slot : Fin shape.slotLog → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin 64 → F) :
    Choreo.OracleScript S (keccakTables shape F) (Claims shape F) (keccakTables shape F)
      (closeTailProtocolSpec F) :=
  protocol
    input _, oracles tables
    prover sends slices : Fin 64 → F := honest tables
    verifier checks "input" : muAt claim.mu low *
        slotSegment (segmentPoint claim.point) slot 0 shape.segments *
        atSlices claim.weights (slotLane slot) slices = value
    verifier sends challenge rho : Fin 6 → F
    output
      { middle := middle
        inputs :=
          { point := Fin.append (Fin.append (joinInstance low (packPoint claim.point)) slot) rho
            value := ∑ z : Fin 64, eqAt rho z.val * slices z }
        output :=
          wordClaim params.wordBasis (Fin.append output.point head.2)
            (∑ lane : Fin 25, eqAt head.2 lane.val * output.lanes lane) },
      oracles tables

/-- **The tail of the Keccak GKR.** It runs the middle slot rounds from the committed scalar, then
the middle word. The four low instance rounds from the last claim follow, then the input slot
rounds and the close. The honest messages are those of `tailProver`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
noncomputable def keccakTail (params : Params F) {shape : Shape} (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (committed : F) :
    Choreo.OracleScript (LayerState shape F) (keccakTables shape F) (Claims shape F)
      (keccakTables shape F) (tailProtocolSpec shape F) :=
  protocol
    input state
    run middle ← fun _ => sumcheckRounds (keccakTables shape F) shape.middleRoundCount
      (fun _ coefficients x value => quadRound coefficients x value)
      (fun tables j point =>
        (tailProver params output head tables state.layers).middleRound j point)
      committed
    run words ← sendMiddleWord head middle.1 middle.2 fun tables =>
      (tailProver params output head tables state.layers).middleWord middle.1
    run low ← fun _ => sumcheckRounds (keccakTables shape F) 4
      (fun _ coefficients x value => quadRound coefficients x value)
      (fun tables j point =>
        (tailProver params output head tables state.layers).lowRound middle.1 j point)
      state.claim.value
    run slot ← fun _ => sumcheckRounds (keccakTables shape F) shape.slotLog
      (fun _ coefficients x value => quadRound coefficients x value)
      (fun tables j point =>
        (tailProver params output head tables state.layers).slotRound middle.1 low.1 j point)
      low.2
    run closeTail params output head state.claim (middleOpening params output middle.1 words)
      low.1 slot.1 slot.2 fun tables =>
        (tailProver params output head tables state.layers).slices middle.1 low.1 slot.1

/-! ### The whole reduction -/

/-- **The Keccak GKR as an oracle reduction.** The verifier draws the head point and the prover
sends the committed scalar. Then `depth` layers run from `firstClaim`, and the tail turns the last
claim into the openings. Read `repeat k < n from x₀` as a loop over `k` from the state `x₀`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
noncomputable def keccakGkr (params : Params F) (shape : Shape) :
    Choreo.OracleScript (OutputClaim shape F) (keccakTables shape F) (Claims shape F)
      (keccakTables shape F) (keccakGkrProtocolSpec params shape) :=
  protocol
    input output
    run head ← drawChallenge (keccakTables shape F) (HeadChallenges shape F)
    run committed ← sendValues (keccakTables shape F) F shape.middleCount fun tables =>
      (honestProver params output tables).committed head
    repeat k < shape.depth from
        (⟨0, firstClaim params output (committedScalar shape committed) head⟩ :
          LayerState shape F),
        statement (LayerState shape F), oracles (keccakTables shape F),
        protocol (layerProtocolSpec params shape)
      run keccakLayer params output head k
    input final
    run keccakTail params output head (committedScalar shape committed)

/-! ### Languages -/

/-- **The input language**: output claims that hold on the committed tables. -/
def inputLanguage (params : Params F) (shape : Shape) :
    Set (OutputClaim shape F × (keccakTables shape F).Data) :=
  {input | input.1.Holds params input.2.start input.2.outputs}

/-- **The output language**: openings that all hold on the committed tables. -/
def outputLanguage (shape : Shape) (F : Type) [Field F] :
    Set (Claims shape F × (keccakTables shape F).Data) :=
  {output | output.1.Holds output.2.start output.2.outputs}

end BinaryJoltQed.Piop.Keccak
