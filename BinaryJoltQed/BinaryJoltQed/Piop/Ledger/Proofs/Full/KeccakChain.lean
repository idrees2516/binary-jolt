import BinaryJoltQed.Piop.Ledger.Proofs.Full.KeccakTicks
import BinaryJoltQed.Piop.Keccak.Link.Routing
import BinaryJoltQed.Piop.Integer.Exponent.Chains.Joint
import BinaryJoltQed.Piop.Integer.Exponent.Chains.Tagged
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Widen
import BinaryJoltQed.Piop.Keccak.Concrete.Rmfe
import BinaryJoltQed.Piop.Keccak.Concrete.ProductSampler
import BinaryJoltQed.Piop.Ledger.Defs.Full.KeccakStream

/-!
# The Keccak chain's error as the ledger's sum

The BitZ forest and the Keccak GKR run as one chain of ticks. This file bounds the chain's
error along every execution by the ledger's error of its tick schedule.

1. `keccakPaired_pathError_le_tickSchedule` bounds the chain by `eventsError (tickSchedule ..)`.
   Both streams read one bundle `J`; the Keccak stream reads its tables through a map `route`.
   Its BitZ premises are bounds for each layer position, since BitZ layers differ in rounds.
2. The ledger prices a lone BitZ layer at `bitzLoneBound` (`eventsError_loneLayer`). The BitZ
   layer's own protocol has that error (`exponentLayer_pathError_le`). The ledger prices the
   BitZ child draw of a shared tick at `bitzSelectorBound` (`eventsError_tickPartner`).
3. `BitzChainCosts` names what the chain needs from its BitZ layers. The BitZ stream
   `Integer.bitzStream` meets it (`bitzChainCosts_bitzStream`).
4. The full configuration runs the Keccak stream at `gkrShape` with Rust's parameters, on the
   joint oracles `Integer.jointOracles` (`fullKeccakStream`). Its rounds and depth are the
   ledger's (`gkrShape_layerRounds`, `gkrShape_depth`). `keccakChain_pathError_le_tickSchedule`
   combines everything for the BitZ stream `Integer.taggedBitzStream` on the same oracles.

## Main statements

* `alignedPositionBound_eq_sum_alignedLayer`: the chain's position sum is the ledger's tick sum.
* `keccakPaired_pathError_le_tickSchedule`: the chain's error against the ledger's ticks.
* `eventsError_tickPartner`, `eventsError_loneLayer`, `exponentLayer_pathError_le`.
* `BitzChainCosts`, `bitzChainCosts_bitzStream`.
* `keccakChain_pathError_le_tickSchedule`, for `fullKeccakStream` of
  `Piop/Ledger/Defs/Full/KeccakStream.lean`.

The tick is `Tick::verify` at `crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Ledger.Full

open scoped ENNReal NNReal
open Interactive Interaction PFunctor FreeM Choreo
open BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Chains (Layer LayerStream chainsSpec chainsError)
open BinaryJoltQed.Piop.Keccak (Params keccakTables widenedKeccakStream
  widenedKeccakStream_layers widenedKeccakStream_length chainLayer widenedTick_pathError_le_rounds
  layer_pathError_le layerError_ghash_le keccakLayerBound alignedPositionBound
  alignedErrorRev_pathError_le_sum mem_of_mem_zipIdx pairedTickRoundsBound draw_pathError)
open BinaryJoltQed.Piop.Keccak.Concrete (ghashParams packing_correct)
open BinaryJoltQed.Piop.Keccak.Link (gkrShape)

/-! ### The chain's positions are the ledger's ticks -/

/-- **The chain's position sum is the ledger's tick sum.** The chains have `m` and `n` layers
and end together. Summing a bound over the chain's positions (`alignedPositionBound`) is summing
it over the ledger's `max m n` ticks, each with its aligned layers (`alignedLayer`).
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks` -/
theorem alignedPositionBound_eq_sum_alignedLayer (m n : ℕ)
    (bound : Option ℕ → Option ℕ → ℝ≥0∞) :
    alignedPositionBound m n (fun i => bound (some i) none) (fun j => bound none (some j))
        (fun i j => bound (some i) (some j)) =
      ∑ index ∈ Finset.range (max m n),
        bound (alignedLayer (max m n) m index) (alignedLayer (max m n) n index) := by
  rcases le_total m n with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + m := ⟨n - m, (Nat.sub_add_cancel h).symm⟩
    rw [alignedPositionBound, max_eq_right h, min_eq_left h, Finset.sum_range_add]
    simp only [Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel, Nat.sub_self, Finset.range_zero,
      Finset.sum_empty, zero_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx => ?_)
      (Finset.sum_congr rfl fun x _ => ?_)
    · have hx : ¬ d ≤ x := Nat.not_le.mpr (Finset.mem_range.mp hx)
      simp [alignedLayer, hx]
    · simp [alignedLayer]
  · obtain ⟨d, rfl⟩ : ∃ d, m = d + n := ⟨m - n, (Nat.sub_add_cancel h).symm⟩
    rw [alignedPositionBound, max_eq_left h, min_eq_right h, Finset.sum_range_add]
    simp only [Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel, Nat.sub_self, Finset.range_zero,
      Finset.sum_empty, add_zero, zero_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx => ?_)
      (Finset.sum_congr rfl fun x _ => ?_)
    · have hx : ¬ d ≤ x := Nat.not_le.mpr (Finset.mem_range.mp hx)
      simp [alignedLayer, hx]
    · simp [alignedLayer]

/-! ### The chain against the ledger's tick schedule -/

/-- **The Keccak chain's error is at most the ledger's error of its tick schedule.** The chain
runs a BitZ stream `first` beside the Keccak stream, with Rust's parameters. Both run on one
bundle `J`, and the Keccak stream reads its tables through `route` (`widenedKeccakStream`). Along
every execution the chain's errors sum to at most `eventsError (tickSchedule schedule keccak)`.

Premises on the shapes:
* the chain's Keccak layers have the ledger's rounds, and the chain has the ledger's depth;
* the BitZ stream has the ledger's `layerCount` layers.

Premises on the BitZ layer at position `i`, in protocol order:
* run alone it costs at most `alone i`, and in a tick its opening and closing cost at most
  `opening i` and `closing i`;
* it has at most `parentVars i` rounds, each of degree at most `D ≤ 5`, Rust's `ARITY + 1`;
* the ledger charges at least `alone i` for it alone, and `opening i + closing i` for its draw
  in a shared tick.

The last premise is discharged by `keccakChain_pathError_le_tickSchedule` from BitZ facts.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
theorem keccakPaired_pathError_le_tickSchedule {bits : ℕ}
    (schedule : Integer.ExponentSchedule bits) (keccak : KeccakShape)
    {shape : BinaryJoltQed.Piop.Keccak.Shape} (params : Params F128)
    [SampleableType params.productPoints] (hcorrect : params.rmfe.Correct)
    (hparams : params = ghashParams) (hrounds : shape.layerRounds = keccak.layerRounds)
    (hdepth : shape.depth = keccakDepth) {J : OracleBundle}
    (route : OracleMap J (keccakTables shape F128)) {X : Type} (first : LayerStream J X)
    (hcount : first.layers.length = schedule.layerCount)
    {alone opening closing : ℕ → ℝ≥0∞} {D : ℕ} (hD : D ≤ 5)
    (halone : ∀ u i, (u, i) ∈ first.layers.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path, u.aloneError node ≤ alone i)
    (hopen : ∀ u i, (u, i) ∈ first.layers.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path, u.openError node ≤ opening i)
    (hclose : ∀ u i, (u, i) ∈ first.layers.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path, u.closeError node ≤ closing i)
    (hbitzRounds : ∀ u i, (u, i) ∈ first.layers.zipIdx → u.rounds ≤ schedule.parentVars i)
    (hdegrees : ∀ u ∈ first.layers, ∀ j, u.degrees j ≤ D)
    (hloneLedger : ∀ bitz, alone bitz ≤ eventsError (loneLayerEvents schedule bitz))
    (hpartner : ∀ bitz, opening bitz + closing bitz ≤ eventsError (tickPartnerEvents bitz))
    (path : Path (chainsSpec (some first) (some (widenedKeccakStream params hcorrect route)))) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (chainsSpec (some first) (some (widenedKeccakStream params hcorrect route))) path,
      chainsError (some first) (some (widenedKeccakStream params hcorrect route)) node ≤
        eventsError (tickSchedule schedule keccak) := by
  have hkeccak : ∀ {v j}, (v, j) ∈
      (widenedKeccakStream params hcorrect route).layers.reverse.reverse.zipIdx →
      ∃ k, (chainLayer params k).widen route = v := by
    intro v j hv
    have hv' := mem_of_mem_zipIdx hv
    rw [List.reverse_reverse, widenedKeccakStream_layers] at hv'
    exact List.mem_ofFn.mp hv'
  refine (alignedErrorRev_pathError_le_sum
    (fun i => chainTickBound schedule keccak shape alone opening closing D (some i) none)
    (fun j => chainTickBound schedule keccak shape alone opening closing D none (some j))
    (fun i j => chainTickBound schedule keccak shape alone opening closing D (some i) (some j))
    first.layers.reverse (widenedKeccakStream params hcorrect route).layers.reverse
    (fun u i h => halone u i (by rwa [List.reverse_reverse] at h))
    (fun v j h path => by
      obtain ⟨k, rfl⟩ := hkeccak h
      show _ ≤ keccakLayerBound shape
      exact (layer_pathError_le params shape path).trans (hparams ▸ layerError_ghash_le shape))
    (fun u i hu v j hv path => by
      rw [List.reverse_reverse] at hu
      obtain ⟨k, rfl⟩ := hkeccak hv
      calc _ ≤ _ := widenedTick_pathError_le_rounds params route hparams u (hopen u i hu)
            (hclose u i hu) (hbitzRounds u i hu) (hdegrees u (mem_of_mem_zipIdx hu)) k path
        _ = pairedTickRoundsBound keccak.layerRounds (opening i) (closing i)
            (schedule.parentVars i) D := by rw [hrounds]) path).trans ?_
  rw [List.length_reverse, List.length_reverse, hcount, widenedKeccakStream_length, hdepth,
    alignedPositionBound_eq_sum_alignedLayer schedule.layerCount keccakDepth
      (chainTickBound schedule keccak shape alone opening closing D)]
  exact tickSchedule_error_le schedule keccak shape hrounds alone opening closing hD hloneLedger
    hpartner

/-! ### The BitZ costs in the ledger -/

/-- **The ledger's price of a BitZ child draw**: `2 / 2 ^ 128`. The selector has two
coordinates, so a wrong child combination survives with probability at most `2 / 2 ^ 128`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::LayerVerifier::draw_child` -/
def bitzSelectorBound : ℝ≥0∞ := ((2 : ℕ) : ℝ≥0∞) / fieldSize

/-- **The ledger's price of a lone BitZ layer**: `4 / 2 ^ 128` for each of its `parentVars`
rounds of degree four, and `2 / 2 ^ 128` for its child draw.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_layer` -/
def bitzLoneBound {bits : ℕ} (schedule : Integer.ExponentSchedule bits) (layer : ℕ) : ℝ≥0∞ :=
  ((schedule.parentVars layer * 4 : ℕ) : ℝ≥0∞) / fieldSize + bitzSelectorBound

/-- The ledger's BitZ child draw costs `bitzSelectorBound`. -/
theorem eventsError_tickPartner (bitz : ℕ) :
    eventsError (tickPartnerEvents bitz) = bitzSelectorBound := by
  have hloss : phaseLoss [⟨.point 2, [0]⟩] = 2 := by decide
  simp [eventsError, tickPartnerEvents, bitzSelectorBound, lift, Epoch1.draw, Epoch1.fieldDraw,
    group, GroupKind.len, Epoch1.coordinates, Event.nodes, Epoch1.Event.nodes,
    Epoch1.Squeeze.nodes, Epoch1.Guard.priced, Node.ofBase, Charge.error, Price.error,
    Price.idealError, nodeError, Epoch1.Field.price, hloss]

/-- An epoch-1 batch without members has `rounds` rounds of degree `degree`. -/
theorem hostedDegrees_nil (rounds degree : ℕ) :
    hostedDegrees rounds degree [] = List.replicate rounds degree := by
  simp [hostedDegrees, Hosted.paddedDegree, List.ofFn_const]

/-- **An epoch-1 batch without members costs its rounds times its degree over the field
size.** Each round is one ledger node priced at the degree. -/
theorem eventsError_epoch1Sumcheck (stage : Epoch1.Stage) (rounds degree : ℕ) :
    eventsError (lift (Epoch1.sumcheck ⟨stage, .binary, rounds, degree, [], [], []⟩)) =
      ((rounds * degree : ℕ) : ℝ≥0∞) / fieldSize := by
  have hdeg : Epoch1.Window.degrees ⟨stage, .binary, rounds, degree, [], [], []⟩ =
      List.replicate rounds degree := by
    simp only [Epoch1.Window.degrees, hostedDegrees_nil, List.getD_nil, Nat.max_zero]
    exact List.zipIdx_map_fst 0 _
  have hnodes : (lift (Epoch1.sumcheck ⟨stage, .binary, rounds, degree, [], [], []⟩)).flatMap
      Event.nodes =
        (Epoch1.Window.nodes ⟨stage, .binary, rounds, degree, [], [], []⟩).map Node.ofBase := by
    unfold Epoch1.sumcheck
    split_ifs with h
    · simp [hostedDegrees_nil] at h
      subst h
      simp [lift, Epoch1.Window.nodes, hdeg]
    · simp [lift, Event.nodes, Epoch1.Event.nodes]
  rw [eventsError, hnodes, List.map_map, Epoch1.Window.nodes, List.map_map, hdeg]
  calc _ = ((List.replicate rounds degree).map fun d : ℕ => (d : ℝ≥0∞) / fieldSize).sum := by
        conv_rhs => rw [← List.zipIdx_map_fst 0 (List.replicate rounds degree), List.map_map]
        rfl
    _ = _ := by rw [sum_map_div_fieldSize, List.sum_replicate, smul_eq_mul]

/-- **The ledger prices a lone BitZ layer at `bitzLoneBound`.** Its rounds cost their degree
four each, its absorb and check nothing, and its child draw `bitzSelectorBound`. -/
theorem eventsError_loneLayer {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (layer : ℕ) : eventsError (loneLayerEvents schedule layer) = bitzLoneBound schedule layer := by
  have hsplit : loneLayerEvents schedule layer =
      lift (Epoch1.sumcheck
        ⟨.exponentLayer layer, .binary, schedule.parentVars layer, 4, [], [], []⟩) ++
      lift [.absorb (.exponentChildren layer), .check (.layerProduct layer)] ++
      tickPartnerEvents layer := by
    unfold loneLayerEvents tickPartnerEvents
    rw [lift_append, lift_append]
  have hchecks : eventsError (lift [Epoch1.Event.absorb (.exponentChildren layer),
      .check (.layerProduct layer)]) = 0 := by
    simp [eventsError, lift, Event.nodes, Epoch1.Event.nodes]
  rw [hsplit, eventsError_append, eventsError_append, eventsError_epoch1Sumcheck, hchecks,
    add_zero, eventsError_tickPartner, bitzLoneBound]

/-- **The BitZ layer's own error is the ledger's price.** Along every execution of a BitZ
layer of the integer protocol, the errors sum to at most `bitzLoneBound`. Each round costs
`4 / 2 ^ 128` and the two-coordinate selector `2 / 2 ^ 128`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_layer` -/
theorem exponentLayer_pathError_le {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (layer : ℕ) (path : Path (Integer.layerProtocolSpec schedule layer)) :
    ∑ node ∈ challengeNodesOn oracleRoles (Integer.layerProtocolSpec schedule layer) path,
      Integer.layerRoundError schedule layer node ≤ bitzLoneBound schedule layer := by
  simp only [Integer.layerRoundError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero,
    zero_add]
  refine (add_le_add
    (Sumcheck.Codec.sum_challengeNodesOn_sumcheckRbrError_le Integer.layerCodec _ _)
    (draw_pathError _ _ _).le).trans_eq ?_
  have card : Fintype.card F128 = 2 ^ 128 := field_card_eq_two_pow_128
  rw [ENNReal.coe_div (by simp), bitzLoneBound, bitzSelectorBound, fieldSize_eq_natCast,
    Integer.fieldAtom]
  simp only [ENNReal.coe_natCast, card, div_eq_mul_inv]
  push_cast
  ring_nf

/-! ### What the chain needs from its BitZ layers -/

/-- **The BitZ facts the chain needs**, for a BitZ stream `first` with exponent schedule
`schedule`. The layer at position `i` in protocol order:
* has at most `parentVars i` rounds, each of degree at most `5`, Rust's `ARITY + 1`;
* run alone, costs at most `bitzLoneBound schedule i` along every execution;
* in a shared tick, costs nothing at its opening and at most `bitzSelectorBound` at its close.

The stream has the ledger's `layerCount` layers.

Each fact is a property of Rust's BitZ layer. Its opening binds the input claim and draws
nothing (`gkr.rs:374` and `gkr.rs:383`). Its close draws the two-coordinate child selector
(`gkr.rs:453`). Run alone it is the integer protocol's layer, whose error is
`exponentLayer_pathError_le`. The BitZ stream `Integer.bitzStream` meets all of them
(`bitzChainCosts_bitzStream`).
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
structure BitzChainCosts {O : OracleBundle} {X : Type} {bits : ℕ}
    (schedule : Integer.ExponentSchedule bits) (first : LayerStream O X) : Prop where
  /-- The stream has the ledger's number of layers. -/
  count : first.layers.length = schedule.layerCount
  /-- The layer at position `i` has at most `parentVars i` rounds. -/
  rounds : ∀ u i, (u, i) ∈ first.layers.zipIdx → u.rounds ≤ schedule.parentVars i
  /-- Every round has degree at most `5`. -/
  degrees : ∀ u ∈ first.layers, ∀ j, u.degrees j ≤ 5
  /-- The layer at position `i`, run alone, costs at most `bitzLoneBound schedule i`. -/
  alone : ∀ u i, (u, i) ∈ first.layers.zipIdx → ∀ path,
    ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path, u.aloneError node ≤
      bitzLoneBound schedule i
  /-- The opening of a layer in a shared tick costs nothing. -/
  opening : ∀ u ∈ first.layers, ∀ path,
    ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path, u.openError node ≤ 0
  /-- The close of a layer in a shared tick costs at most `bitzSelectorBound`. -/
  closing : ∀ u ∈ first.layers, ∀ path,
    ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path, u.closeError node ≤
      bitzSelectorBound

/-- Twice the integer protocol's field atom is the ledger's selector price `2 / 2 ^ 128`. -/
theorem two_mul_fieldAtom : 2 * Integer.fieldAtom = bitzSelectorBound := by
  rw [bitzSelectorBound, fieldSize_eq_natCast, Integer.fieldAtom, div_eq_mul_inv]
  norm_num

/-- **The BitZ stream has the costs the chain needs.** For any steps, claims and soundness
facts, `Integer.bitzStream` meets `BitzChainCosts`. Its layer `i` has `parentVars i` rounds of
degree `5`. Run alone it costs `bitzLoneBound schedule i` (`exponentLayer_pathError_le`). Its
opening draws nothing, and its close draws the selector at `bitzSelectorBound`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
theorem bitzChainCosts_bitzStream {O : OracleBundle} {X : Type} {bits : ℕ}
    (schedule : Integer.ExponentSchedule bits)
    (steps : ∀ layer, Integer.BitzLayerSteps O X schedule layer)
    (language : ℕ → Set (X × O.Data))
    (sound : ∀ i, i < schedule.layerCount →
      (Integer.bitzLayer schedule (steps i)).Sound (language i) (language (i + 1))) :
    BitzChainCosts schedule (Integer.bitzStream schedule steps language sound) where
  count := Integer.bitzStream_length steps language sound
  rounds u i h := by
    obtain rfl := Integer.eq_bitzLayer_of_mem_zipIdx h
    exact le_rfl
  degrees u h j := by
    obtain ⟨i, rfl⟩ := Integer.exists_eq_bitzLayer_of_mem h
    exact le_rfl
  alone u i h path := by
    obtain rfl := Integer.eq_bitzLayer_of_mem_zipIdx h
    exact exponentLayer_pathError_le schedule i path
  opening u h path := by
    obtain ⟨i, rfl⟩ := Integer.exists_eq_bitzLayer_of_mem h
    exact le_of_eq (Finset.sum_eq_zero fun _ _ => rfl)
  closing u h path := by
    obtain ⟨i, rfl⟩ := Integer.exists_eq_bitzLayer_of_mem h
    exact (draw_pathError (Fin 2 → F128) (2 * Integer.fieldAtom) path).trans_le
      two_mul_fieldAtom.le

/-! ### The full configuration's Keccak shape -/

/-- The full configuration's Keccak chain has the ledger's rounds per layer. -/
theorem gkrShape_layerRounds (keccak : KeccakShape) :
    (gkrShape keccak).layerRounds = keccak.layerRounds :=
  layerRounds_eq (gkrShape keccak) keccak rfl rfl

/-- The full configuration's Keccak chain has the ledger's depth. -/
theorem gkrShape_depth (keccak : KeccakShape) : (gkrShape keccak).depth = keccakDepth :=
  rfl

/-- **The Keccak chain's error against the ledger, for any BitZ stream with the needed costs.**
The Keccak stream has shape `gkrShape keccak` and Rust's parameters. The BitZ stream satisfies
`BitzChainCosts`. Both run on one bundle `J`, and the Keccak stream reads its tables through
`route`. Then along every execution the chain's errors sum to at most the ledger's error of its
tick schedule.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::work_shape` -/
theorem keccakChain_pathError_le_tickSchedule_of_costs {bits : ℕ}
    (schedule : Integer.ExponentSchedule bits) (keccak : KeccakShape)
    (params : Params F128) [SampleableType params.productPoints] (hcorrect : params.rmfe.Correct)
    (hparams : params = ghashParams) {J : OracleBundle}
    (route : OracleMap J (keccakTables (gkrShape keccak) F128)) {X : Type}
    (first : LayerStream J X)
    (hbitz : BitzChainCosts schedule first)
    (path : Path (chainsSpec (some first) (some (widenedKeccakStream params hcorrect route)))) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (chainsSpec (some first) (some (widenedKeccakStream params hcorrect route))) path,
      chainsError (some first) (some (widenedKeccakStream params hcorrect route)) node ≤
        eventsError (tickSchedule schedule keccak) :=
  keccakPaired_pathError_le_tickSchedule schedule keccak params hcorrect hparams
    (gkrShape_layerRounds keccak) (gkrShape_depth keccak) route first hbitz.count le_rfl hbitz.alone
    (opening := fun _ => 0) (closing := fun _ => bitzSelectorBound)
    (fun u _ hu => hbitz.opening u (mem_of_mem_zipIdx hu))
    (fun u _ hu => hbitz.closing u (mem_of_mem_zipIdx hu)) hbitz.rounds hbitz.degrees
    (fun bitz => (eventsError_loneLayer schedule bitz).ge)
    (fun bitz => le_of_eq (by simp [eventsError_tickPartner]))
    path

/-- **The full configuration's chain error is at most the ledger's tick schedule.** The chain
runs the BitZ stream `Integer.taggedBitzStream s a p` beside `fullKeccakStream s a keccak`, both
on the joint oracles. Along every execution its errors sum to at most
`eventsError (tickSchedule a keccak)`.

Read the inputs as follows. The sources `s` and the schedule `a` fix the BitZ forest. The point
`p` is the integer protocol's query point, which fixes the claims of the BitZ layers. The shape
`keccak` fixes the Keccak GKR. The bound holds for every choice.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
theorem keccakChain_pathError_le_tickSchedule (s : Integer.LeafSources)
    (a : Integer.ExponentSchedule s.system.logBits) {q : ℕ} (p : Fin s.system.logBits → ZMod q)
    (keccak : KeccakShape)
    (path : Path (chainsSpec
      (some (Integer.taggedBitzStream s a p (Integer.exponentRoute s a (gkrShape keccak))))
      (some (fullKeccakStream s a keccak)))) :
    ∑ node ∈ challengeNodesOn oracleRoles (chainsSpec
        (some (Integer.taggedBitzStream s a p (Integer.exponentRoute s a (gkrShape keccak))))
        (some (fullKeccakStream s a keccak))) path,
      chainsError
        (some (Integer.taggedBitzStream s a p (Integer.exponentRoute s a (gkrShape keccak))))
        (some (fullKeccakStream s a keccak)) node ≤
        eventsError (tickSchedule a keccak) :=
  keccakChain_pathError_le_tickSchedule_of_costs a keccak ghashParams packing_correct rfl
    (Integer.keccakRoute s a (gkrShape keccak)) _
    (bitzChainCosts_bitzStream a _ _ fun l hl => Integer.taggedLayer_sound s a p _ l hl) path

end BinaryJoltQed.Piop.Ledger.Full
