import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PricedJoin
import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.LoneTail

/-!
# The ledger's error of the Xbigint front's tail where the forest runs alone

The library's exponent front charges each challenge a fixed error
(`Integer.exponentFrontRoundError`): the column point $C/2^{128}$, the slot point $s/2^{128}$,
$4/2^{128}$ per layer round, $2/2^{128}$ per selector and $1/2^{128}$ for the combination of the
claim tables. The ledger prices the same draws in the same order
(`Integer.prices_ledger`), from the verifier's grinding sites
(`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::Batch::grind_sites`). This file
shows that where the forest runs alone, the ledger's error of the tail's rows is at least the
library's at every challenge: each part of the forest is charged below its rows
(`ChargedBelow.append`), from the auxiliary payload to the leaf step.

## Main results

* `exponentFront_chargedBelow`: the library's errors are below the ledger's prices of the
  auxiliary commitment and the forest's rows.
* `BigintParts.loneTail_chargedBelow`: where the forest runs alone, the library's errors, moved
  to the tail's protocol along `FrontTail.loneSpec_eq`, are below the ledger's error of the
  tail's rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction PFunctor
open scoped ENNReal NNReal
open Verifier.Transcript (F128)
open Router.Slots (Errors)
open Spec.Full.Epoch1 (Shape)
open Ledger (nodeError group phaseLoss GroupKind)
open Ledger.Epoch1 (FrontShape coordinates)
open Ledger.Full (FullShape lift)
open Integer (ExponentSchedule LeafSources fieldAtom layerCodec)

/-! ### Price bounds of the parts -/

/-- Errors of zero are below every price. -/
theorem chargedBelow_zero (e : List Ledger.Full.Event) (p : OracleProtocolSpec) :
    ChargedBelow e p (fun _ => 0) :=
  fun _ => bot_le

/-- A price bound moves along an equation of protocols. -/
theorem chargedBelow_cast {e : List Ledger.Full.Event} {p q : OracleProtocolSpec} (h : p = q)
    {err : Errors p} (charged : ChargedBelow e p err) :
    ChargedBelow e q (cast (congrArg Errors h) err) := by
  subst h
  exact charged

/-- Rows whose nodes have the same prices in the same order bound the same errors. -/
theorem chargedBelow_of_errors_eq {e e' : List Ledger.Full.Event} {p : OracleProtocolSpec}
    {err : Errors p}
    (same : (ledgerNodes e).map (·.charge.error) = (ledgerNodes e').map (·.charge.error))
    (charged : ChargedBelow e p err) : ChargedBelow e' p err := fun c =>
  (charged c).trans_eq (congrFun (ledgerError_of_errors_eq p same) c)

/-- **Price bounds of the copies bound a repetition.** Copy `i < n` is exactly priced by and
charged below `rows i`, and the protocol that follows by `e`. -/
theorem chargedBelow_repeat (p : ℕ → OracleProtocolSpec) (rows : ℕ → List Ledger.Full.Event)
    (f : (i : ℕ) → Errors (p i)) :
    ∀ n : ℕ,
      (∀ i < n, ExactlyPricedBy (rows i) (p i) ∧ ChargedBelow (rows i) (p i) (f i)) →
      ∀ {e : List Ledger.Full.Event} {q : OracleProtocolSpec} {g : Errors q},
        ExactlyPricedBy e q → ChargedBelow e q g →
        ChargedBelow ((List.range n).flatMap rows ++ e) (Choreo.repeatProtocolSpec p n q)
          (Choreo.repeatNodes (M := fun _ => ℝ≥0∞) (roles := oracleRoles) (p := p) n q
            (fun i => f i) g)
  | 0, _, _, _, _, _, charged => by
    rw [List.range_zero, List.flatMap_nil, List.nil_append]
    exact charged
  | n + 1, each, _, _, _, exact, charged => by
    have step := chargedBelow_repeat p rows f n (fun i lt => each i (by omega))
      (ExactlyPricedBy.append (each n (by omega)).1 fun _ => exact)
      (ChargedBelow.append (each n (by omega)).1 (each n (by omega)).2 fun _ => charged)
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    exact step

/-- A loss of `n` is `n` field atoms $n/2^{128}$. -/
theorem nodeError_eq_fieldAtom (n : ℕ) : nodeError n = (n : ℝ≥0∞) * fieldAtom := by
  have card : Fintype.card F128 = 2 ^ 128 := field_card_eq_two_pow_128
  simp only [Ledger.nodeError, Ledger.fieldSize, fieldAtom, card, div_eq_mul_inv, Nat.cast_pow,
    Nat.cast_ofNat]

/-- A single group entering relation 0 costs the loss of its kind. -/
theorem phaseLoss_group (kind : GroupKind) (pos : kind.len ≠ 0) :
    phaseLoss (group kind 0) = kind.loss := by
  simp [phaseLoss, group, pos, Ledger.relationBit]

/-- A priced draw that draws a coordinate has one node, at the loss of its groups. -/
theorem ledgerNodes_phaseDraw (site : Ledger.Epoch1.Site) (groups : List Ledger.ChallengeGroup)
    (pos : coordinates groups ≠ 0) :
    ledgerNodes (lift (Ledger.Epoch1.draw site (.phase 1) [groups])) =
      [⟨.base (.draw site 0), .base (.binary (phaseLoss groups))⟩] := by
  simp [Ledger.Epoch1.draw, Ledger.Epoch1.fieldDraw, pos, lift, ledgerNodes,
    Ledger.Full.Event.nodes, Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Squeeze.nodes,
    Ledger.Epoch1.Guard.priced, Ledger.Full.Node.ofBase, Ledger.Epoch1.Field.price]

/-- **A point of `n` coordinates is charged below its draw row.** Its error is at most the row's
loss `n`; in dimension zero neither draws.
`crates/binary-jolt-verifier/src/bitz/exponent/mod.rs::draw_point` -/
theorem pointDraw_charged (site : Ledger.Epoch1.Site) (n : ℕ) (ε : ℝ≥0∞)
    (le : ε ≤ nodeError n) :
    ExactlyPricedBy (lift (Ledger.Epoch1.draw site (.phase 1) [group (.point n) 0]))
        (Integer.pointProtocolSpec n) ∧
      ChargedBelow (lift (Ledger.Epoch1.draw site (.phase 1) [group (.point n) 0]))
        (Integer.pointProtocolSpec n) (fun _ => ε) := by
  refine ⟨nodeCount_point n _ (by
    rw [length_ledgerNodes_lift, Ledger.Epoch1.draw,
      length_nodes_fieldDraw _ _ (show (Ledger.Epoch1.Guard.phase 1).priced = true from rfl),
      coordinates_group]
    rfl), ?_⟩
  cases n with
  | zero =>
    show ChargedBelow _ OracleProtocolSpec.done _
    exact fun c => (show PEmpty from c.1).elim
  | succ n =>
    have pos : coordinates (group (.point (n + 1)) 0) ≠ 0 := by
      rw [coordinates_group]
      exact Nat.succ_ne_zero n
    exact ChargedBelow.challenge ⟨fun c => (show PEmpty from c.1).elim⟩
      (fun _ => ⟨_, by rw [ledgerNodes_phaseDraw _ _ pos]; rfl, by
        rw [phaseLoss_group (.point (n + 1)) (Nat.succ_ne_zero n)]
        exact le⟩)
      (fun single => absurd ((subsingleton_vector_iff F128 _).1 single) (Nat.succ_ne_zero n))

/-! ### The layers -/

/-- One layer round at degree four, as a ledger row. -/
def layerRoundRow (layer : ℕ) : List Ledger.Full.Event :=
  lift [.rounds ⟨.exponentLayer layer, .binary, 1, 4, [], [], []⟩]

/-- `n` layer rounds at degree four, one row each. -/
def layerRoundRows (layer n : ℕ) : List Ledger.Full.Event :=
  (List.replicate n (layerRoundRow layer)).flatten

/-- The rounds of one layer are priced exactly by one row each, at $4/2^{128}$. -/
theorem layerRounds_charged (layer : ℕ) : ∀ n : ℕ,
    ExactlyPricedBy (layerRoundRows layer n) (layerCodec.sumcheckProtocolSpec n) ∧
      ChargedBelow (layerRoundRows layer n) (layerCodec.sumcheckProtocolSpec n)
        (layerCodec.sumcheckRbrError n)
  | 0 => ⟨exactlyPricedBy_done, fun c => (show PEmpty from c.1).elim⟩
  | n + 1 => by
    have exact : ExactlyPricedBy (layerRoundRow layer) layerCodec.roundProtocolSpec :=
      PricedByNodeCount.message (fun _ => PricedByNodeCount.challenge (not_subsingleton F128)
        PricedByNodeCount.done) _ rfl
    have charged : ChargedBelow (layerRoundRow layer) layerCodec.roundProtocolSpec
        (fun _ => (((4 : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)) :=
      ChargedBelow.message fun _ =>
        ChargedBelow.challenge ⟨fun c => (show PEmpty from c.1).elim⟩
        (fun _ => ⟨⟨.base (.round (.exponentLayer layer) 0), .base (.binary 4)⟩, rfl,
          (codecError_eq 4).le⟩)
        (fun single => absurd single (not_subsingleton F128))
    exact ⟨ExactlyPricedBy.append exact fun _ => (layerRounds_charged layer n).1,
      ChargedBelow.append exact charged fun _ => (layerRounds_charged layer n).2⟩

/-- The round rows of a layer charge $4/2^{128}$ each. -/
theorem layerRoundRows_errors (layer : ℕ) : ∀ n : ℕ,
    (ledgerNodes (layerRoundRows layer n)).map (·.charge.error) =
      List.replicate n (nodeError 4)
  | 0 => rfl
  | n + 1 => by
    change (ledgerNodes (layerRoundRow layer ++ layerRoundRows layer n)).map _ = _
    rw [ledgerNodes_append, List.map_append, layerRoundRows_errors layer n, List.replicate_succ]
    rfl

/-- The ledger's Sum-check window of a layer charges $4/2^{128}$ per round. -/
theorem layerWindow_errors (layer n : ℕ) :
    (ledgerNodes (lift (Ledger.Epoch1.sumcheck
        ⟨.exponentLayer layer, .binary, n, 4, [], [], []⟩))).map (·.charge.error) =
      List.replicate n (nodeError 4) := by
  have degrees : Ledger.hostedDegrees n 4 [] = List.replicate n 4 := by
    simp [Ledger.hostedDegrees, Hosted.paddedDegree, List.ofFn_const]
  have window : (⟨.exponentLayer layer, .binary, n, 4, [], [], []⟩ :
      Ledger.Epoch1.Window).degrees = List.replicate n 4 := by
    simp only [Ledger.Epoch1.Window.degrees, degrees, List.getD_nil, Nat.max_zero]
    exact List.zipIdx_map_fst 0 _
  unfold Ledger.Epoch1.sumcheck
  split_ifs with empty
  · simp only [degrees, List.isEmpty_iff, List.replicate_eq_nil_iff] at empty
    simp [empty, lift, ledgerNodes]
  · simp only [lift, ledgerNodes, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Ledger.Full.Event.nodes, Ledger.Epoch1.Event.nodes,
      Ledger.Epoch1.Window.nodes, List.map_map, window]
    calc _ = ((List.replicate n 4).zipIdx.map Prod.fst).map nodeError := by
          rw [List.map_map]
          rfl
      _ = _ := by rw [List.zipIdx_map_fst, List.map_replicate]

/-- The ledger rows of one forest layer: its rounds, the children and the child point.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_layer` -/
abbrev forestLayerRows {bits : ℕ} (schedule : ExponentSchedule bits) (layer : ℕ) :
    List Ledger.Full.Event :=
  lift (Ledger.Epoch1.sumcheck
      ⟨.exponentLayer layer, .binary, schedule.parentVars layer, 4, [], [], []⟩) ++
    (lift [.absorb (.exponentChildren layer), .check (.layerProduct layer)] ++
      lift (Ledger.Epoch1.draw (.exponentChild layer) (.phase 1) [group (.point 2) 0]))

/-- **One forest layer is priced exactly by its rows and charged below them**: $4/2^{128}$ per
round and $2/2^{128}$ for the selector. -/
theorem forestLayer_charged {bits : ℕ} (schedule : ExponentSchedule bits) (layer : ℕ) :
    ExactlyPricedBy (forestLayerRows schedule layer)
        (Integer.layerProtocolSpec schedule layer) ∧
      ChargedBelow (forestLayerRows schedule layer) (Integer.layerProtocolSpec schedule layer)
        (Integer.layerRoundError schedule layer) := by
  have same := (layerRoundRows_errors layer (schedule.parentVars layer)).trans
    (layerWindow_errors layer (schedule.parentVars layer)).symm
  have rounds := layerRounds_charged layer (schedule.parentVars layer)
  have roundsExact : ExactlyPricedBy (lift (Ledger.Epoch1.sumcheck
      ⟨.exponentLayer layer, .binary, schedule.parentVars layer, 4, [], [], []⟩))
      (layerCodec.sumcheckProtocolSpec (schedule.parentVars layer)) :=
    rounds.1.of_length_eq (by rw [← List.length_map (f := (·.charge.error)), same,
      List.length_map])
  have children : ExactlyPricedBy
      (lift [.absorb (.exponentChildren layer), .check (.layerProduct layer)])
      Integer.layerChildrenProtocolSpec :=
    PricedByNodeCount.message (fun _ => PricedByNodeCount.done) _ rfl
  have selector := pointDraw_charged (.exponentChild layer) 2 (2 * fieldAtom)
    (by rw [nodeError_eq_fieldAtom, Nat.cast_ofNat])
  exact ⟨roundsExact.append fun _ => children.append fun _ => selector.1,
    ChargedBelow.append roundsExact (chargedBelow_of_errors_eq same rounds.2) fun _ =>
      ChargedBelow.append children (chargedBelow_zero _ _) fun _ => selector.2⟩

/-! ### The leaf step -/

/-- The ledger rows of the leaf step: the leaf values and their checks, the combination of the
claim tables, the splits and their check.
`crates/binary-jolt-verifier/src/bitz/leaves.rs::draw_combination` -/
abbrev forestLeafRows {bits : ℕ} (schedule : ExponentSchedule bits) : List Ledger.Full.Event :=
  lift [.absorb .leaves, .check .leafClaim, .check .combinationGrind] ++
    (lift (Ledger.Epoch1.draw .combination (.phase 1)
        [group (.linear (3 * schedule.nonterminalCount + 2)) 0]) ++
      lift [.absorb .splits, .check .splitSum])

/-- **The leaf step is priced exactly by its rows and charged below them**: $1/2^{128}$ for the
combination, which draws at least two coefficients. -/
theorem forestLeaf_charged {bits : ℕ} (schedule : ExponentSchedule bits)
    (sources : LeafSources) :
    ExactlyPricedBy (forestLeafRows schedule) (Integer.leafProtocolSpec schedule sources) ∧
      ChargedBelow (forestLeafRows schedule) (Integer.leafProtocolSpec schedule sources)
        (Integer.leafRoundError schedule sources) := by
  have values : ExactlyPricedBy (lift [.absorb .leaves, .check .leafClaim,
      .check .combinationGrind]) (Integer.leafValuesProtocolSpec schedule) :=
    PricedByNodeCount.message (fun _ => PricedByNodeCount.done) _ rfl
  have pos : coordinates (group (.linear (3 * schedule.nonterminalCount + 2)) 0) ≠ 0 := by
    rw [coordinates_group]
    exact Nat.succ_ne_zero _
  have nodes := ledgerNodes_phaseDraw .combination _ pos
  have many : ¬ Subsingleton (Fin schedule.equationCount → F128) := fun single =>
    Nat.succ_ne_zero _ ((subsingleton_vector_iff F128 _).1 single)
  have combination : ExactlyPricedBy (lift (Ledger.Epoch1.draw .combination (.phase 1)
      [group (.linear (3 * schedule.nonterminalCount + 2)) 0]))
      (Integer.combinationProtocolSpec schedule) :=
    PricedByNodeCount.challenge many PricedByNodeCount.done _ (by rw [nodes]; rfl)
  have charged : ChargedBelow (lift (Ledger.Epoch1.draw .combination (.phase 1)
      [group (.linear (3 * schedule.nonterminalCount + 2)) 0]))
      (Integer.combinationProtocolSpec schedule) (fun _ => fieldAtom) :=
    ChargedBelow.challenge ⟨fun c => (show PEmpty from c.1).elim⟩
      (fun _ => ⟨_, by rw [nodes]; rfl, by
        rw [phaseLoss_group (.linear (3 * schedule.nonterminalCount + 2)) (Nat.succ_ne_zero _)]
        show fieldAtom ≤ nodeError 1
        rw [nodeError_eq_fieldAtom, Nat.cast_one, one_mul]⟩)
      (fun single => absurd single many)
  have splits : ExactlyPricedBy (lift [.absorb .splits, .check .splitSum])
      (Integer.splitValuesProtocolSpec schedule sources) :=
    ((nodeCount_fieldValues _).append fun _ => PricedByNodeCount.done) _ rfl
  exact ⟨values.append fun _ => combination.append fun _ => splits,
    ChargedBelow.append values (chargedBelow_zero _ _) fun _ =>
      ChargedBelow.append combination charged fun _ => chargedBelow_zero _ _⟩

/-! ### The forest -/

/-- **The lone forest's rows, part by part**: the partials, the column point, the asserted roots,
the slot point, the layers and the leaf step.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_forest` -/
theorem exponentEvents_eq (front : FrontShape) (schedule : ExponentSchedule front.plan.logBits)
    (forest : front.plan.toExponentSchedule = some schedule) :
    lift front.exponentEvents =
      lift [.check .exponentTarget, .absorb .exponentPartials] ++
        (lift (Ledger.Epoch1.draw .exponentColumn (.phase 1)
            [group (.point schedule.maxColumnLog) 0]) ++
          (lift (if 0 < schedule.nonterminalCount then [.absorb .exponentRoots] else []) ++
            (lift (Ledger.Epoch1.draw .exponentSlot (.phase 1)
                [group (.point schedule.slotLog) 0]) ++
              ((List.range schedule.layerCount).flatMap (forestLayerRows schedule) ++
                forestLeafRows schedule)))) := by
  simp only [FrontShape.exponentEvents, forest, Option.toList_some, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, lift, List.map_append, List.map_flatMap,
    List.append_assoc]
  rfl

/-- **The library's errors are below the ledger's prices of the lone forest.** At every
challenge of the library's exponent front, `Integer.exponentFrontRoundError` is at most the
ledger's error of the auxiliary commitment and the forest's rows. The two agree on every row
(`Integer.prices_ledger`). -/
theorem exponentFront_chargedBelow (front : FrontShape)
    (schedule : ExponentSchedule front.plan.logBits)
    (forest : front.plan.toExponentSchedule = some schedule) (sources : LeafSources) :
    ChargedBelow (lift front.auxiliaryCommitEvents ++ lift front.exponentEvents)
      (Integer.exponentFrontProtocolSpec schedule sources)
      (Integer.exponentFrontRoundError schedule sources) := by
  have partials : ExactlyPricedBy (lift [.check .exponentTarget, .absorb .exponentPartials])
      (Integer.terminalPartialsProtocolSpec schedule) :=
    PricedByNodeCount.message (fun _ => PricedByNodeCount.done) _ rfl
  have roots : ExactlyPricedBy
      (lift (if 0 < schedule.nonterminalCount then [.absorb .exponentRoots] else []))
      (Integer.assertedRootsProtocolSpec schedule) :=
    nodeCount_fieldValues _ _ (by split_ifs <;> rfl)
  have column := pointDraw_charged .exponentColumn schedule.maxColumnLog _
    (nodeError_eq_fieldAtom _).ge
  have slot := pointDraw_charged .exponentSlot schedule.slotLog _ (nodeError_eq_fieldAtom _).ge
  have leaf := forestLeaf_charged schedule sources
  rw [exponentEvents_eq front schedule forest]
  exact ChargedBelow.append (auxiliaryCommit_exactlyPricedBy front schedule _)
    (chargedBelow_zero _ _) fun _ =>
    ChargedBelow.append partials (chargedBelow_zero _ _) fun _ =>
    ChargedBelow.append column.1 column.2 fun _ =>
    ChargedBelow.append roots (chargedBelow_zero _ _) fun _ =>
    ChargedBelow.append slot.1 slot.2 fun _ =>
    chargedBelow_repeat _ _ _ schedule.layerCount
      (fun i _ => forestLayer_charged schedule i) leaf.1 leaf.2

/-- At an equal bit width, the library's errors are below the same prices. -/
theorem exponentFront_chargedBelow_cast (front : FrontShape)
    (schedule : ExponentSchedule front.plan.logBits)
    (forest : front.plan.toExponentSchedule = some schedule) (sources : LeafSources) {b : ℕ}
    (bits : front.plan.logBits = b) :
    ChargedBelow (lift front.auxiliaryCommitEvents ++ lift front.exponentEvents)
      (Integer.exponentFrontProtocolSpec (bits ▸ schedule) sources)
      (Integer.exponentFrontRoundError (bits ▸ schedule) sources) := by
  subst bits
  exact exponentFront_chargedBelow front schedule forest sources

/-! ### The tail -/

namespace BigintParts

variable {H : HostObjects} (C : BigintParts H)

/-- **Where the forest runs alone, the library's errors are below the ledger's error of the
tail's rows.** At a shape with an Xbigint front whose forest shares no tick with the Keccak GKR,
`Integer.exponentFrontRoundError` at the tail's schedule and leaf sources, moved to the tail's
protocol along `FrontTail.loneSpec_eq`, is at most `ledgerError (C.tailEvents s) (C.tailSpec s)`
at every challenge. The tail's rows are the auxiliary commitment and the forest's
(`crates/binary-jolt-verifier/src/bitz/front.rs:463` and `:391`). -/
theorem loneTail_chargedBelow {s : Shape} (runs : frontRuns s = true)
    (lone : (C.tailParts s).Lone)
    (bits : (xbigintArithmeticFront s).front.plan.logBits =
      (C.tailParts s).sources.system.logBits) :
    ChargedBelow (C.tailEvents s) (C.tailSpec s)
      (cast (congrArg Errors (FrontTail.loneSpec_eq lone bits))
        (Integer.exponentFrontRoundError ((C.tailParts s).loneSchedule bits)
          (C.tailParts s).sources)) := by
  have forest := C.forest s runs
  have rows : FullShape.frontForestRows (C.ledger s) (xbigintArithmeticFront s).front =
      lift (xbigintArithmeticFront s).front.exponentEvents := by
    unfold FullShape.frontForestRows
    rcases lone with none | flat
    · rw [none]
    · have layers : Ledger.Full.forestLayers (xbigintArithmeticFront s).front = 0 := by
        simp [Ledger.Full.forestLayers, forest, flat]
      split
      · simp [layers]
      · rfl
  refine chargedBelow_cast (FrontTail.loneSpec_eq lone bits) ?_
  change ChargedBelow (lift _ ++ FullShape.frontForestRows _ _) _ _
  rw [rows]
  exact exponentFront_chargedBelow_cast _ _ forest _ bits

end BigintParts

end BinaryJoltQed.Piop.Composition.Full.Spine
