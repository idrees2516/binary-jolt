import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.StageRows
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.SharedTickDraws
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.BytecodePorts
import BinaryJoltQed.Piop.Memory.Bytecode.Defs.ProtocolSpec

/-!
# Exact pricing of the host's bytecode stages

The bytecode section of the ledger has three host stages (`FullShape.stageRows`): the native
challenges, the port parameters and the bytecode batch. This file prices each exactly by the
protocol that Lean gives that step.

* The native challenges are one vector of `bytecodeChallenges` coefficients,
  `Memory.Bytecode.configuredCoefficientProtocolSpec`. The public halt check before them draws
  nothing.
* The port parameters are the parameter phase of the port reduction,
  `Reduce.Ports.General.drawSpec`.
* The bytecode batch is the host batch `Hosted.hostProtocolSpec`: the batching coefficients, the
  rounds over the bytecode address and the terminal messages.

## Two differences from the ledger's split

The scheduled port batch (`Schedule.portBatchSpec`) runs at the stage `memory.bytecode`, and it
draws the port parameters itself before the host batch. The ledger puts that draw at the stage
`port.parameters`. Rust draws the parameters inside `prepare_ports_stream`, which
`memory::stream::verify` calls for the batch, and right before the host batch
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:205`, `draw_parameters`,
then `run` at line 230). The two orders agree, since no row lies between the two stages. So
the port batch is priced by the rows of both stages together (`portBatch_exactlyPricedBy`), and
not by the rows of `memory.bytecode` alone when the ports draw (`portBatch_not_exactlyPricedBy`).
`PortSegments.lean` gives the segments of the two stages in that form.

For a committed program the ledger's batch rows end with the static column point. Rust draws it
after the host batch (`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1116-1118`,
`static_columns`). The Lean host batch and the port batch stop at the terminal messages. So
exact pricing holds exactly for public programs (`memoryBytecode_exactlyPricedBy_iff`). Rust
agrees with the ledger here: the Lean batch lacks that draw. `BytecodeColumns.lean` appends the
draw and prices the batch exactly for both kinds of program, and the scheduled port batch ends
with it (`Schedule.scheduledPortBatchSpec`).

## Main definitions

* `PortBatchHasShape`: the port batch has the ledger's port draws, native claim and members.

## Main results

* `bytecodeChallenges_exactlyPricedBy`: the native challenges are exactly priced by their rows.
* `portParameters_exactlyPricedBy`: the port parameter phase is exactly priced by its rows.
* `memoryBytecode_exactlyPricedBy`: the host batch is exactly priced by the batch rows of a
  public program; `memoryBytecode_exactlyPricedBy_iff`: and only of a public program.
* `portBatch_exactlyPricedBy`: the port batch is exactly priced by the rows of the port
  parameters and the batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Ledger.Full (FullShape lift)
open Ledger.Epoch1 (coordinates)
open Reduce.Ports.General (PortFamilyContract drawCount drawSpec portShapes)
open Ports (PortId)

/-! ### Counting nodes -/

/-- **A vector challenge of `n` field elements takes one node**, none when `n = 0`. -/
theorem pricedByNodeCount_vector (n : ℕ) :
    PricedByNodeCount (if n = 0 then 0 else 1)
      (OracleProtocolSpec.challenge (Fin n → F128) OracleProtocolSpec.done) := by
  intro e count
  refine (exactlyPricedBy_plainLinear (.challenges .bytecode) n exactlyPricedBy_done).of_length_eq
    ?_
  rw [List.append_nil, length_ledgerNodes_plainLinear, count]

/-- **Exact pricing fixes the node count** on a protocol with a path: rows that price it exactly
have as many nodes as each path takes draws. -/
theorem PricedByNodeCount.length_eq {k : ℕ} {p : OracleProtocolSpec}
    (count : PricedByNodeCount k p)
    (path : FreeM.Path p) {e : List Ledger.Full.Event} (h : ExactlyPricedBy e p) :
    (ledgerNodes e).length = k := by
  rw [← h.exact path, (count (unitRows k) (length_ledgerNodes_unitRows k)).exact path,
    length_ledgerNodes_unitRows]

/-- **A lifted draw with one part has one node**, none when it draws no coordinate. -/
theorem length_ledgerNodes_lift_draw (site : Ledger.Epoch1.Site) {guard : Ledger.Epoch1.Guard}
    (groups : List Ledger.ChallengeGroup) (priced : guard.priced = true) :
    (ledgerNodes (lift (Ledger.Epoch1.draw site guard [groups]))).length =
      if coordinates groups = 0 then 0 else 1 := by
  by_cases zero : coordinates groups = 0 <;>
    simp [Ledger.Epoch1.draw, Ledger.Epoch1.fieldDraw, zero, lift, ledgerNodes,
      Ledger.Full.Event.nodes, Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Squeeze.nodes, priced]

/-- **A lifted window has one node per round.** -/
theorem length_ledgerNodes_lift_sumcheck (window : Ledger.Epoch1.Window) :
    (ledgerNodes (lift (Ledger.Epoch1.sumcheck window))).length =
      (Ledger.hostedDegrees window.rounds window.degree window.members).length := by
  unfold Ledger.Epoch1.sumcheck
  split_ifs with empty
  · rw [List.isEmpty_iff.1 empty]
    rfl
  · simp [lift, ledgerNodes, Ledger.Full.Event.nodes, Ledger.Epoch1.Event.nodes,
      Ledger.Epoch1.Window.nodes, Ledger.Epoch1.Window.degrees]

/-- **A host's rounds are the ledger's rounds of its windows**: the longest of the native window
and the member windows. -/
theorem hostRounds_eq_length_hostedDegrees (shape : Hosted.NativeShape)
    (shapes : List Hosted.MemberShape) (degree : ℕ) :
    Hosted.hostRounds shape shapes =
      (Ledger.hostedDegrees shape.rounds degree
        (shapes.map fun m => List.ofFn m.degrees)).length := by
  simp only [Hosted.hostRounds, Ledger.hostedDegrees, List.length_ofFn, List.foldr_map]

/-! ### The protocols' node counts -/

/-- **The host batch takes one node for its batching draw and one per round.** The terminal
messages draw nothing. The batching draw is a vector of one coefficient per claim and member,
so it takes a node when there is a claim. -/
theorem hostProtocolSpec_pricedByNodeCount (shape : Hosted.NativeShape)
    (shapes : List Hosted.MemberShape) (claims : shape.claimCount ≠ 0) :
    PricedByNodeCount (1 + Hosted.hostRounds shape shapes)
      (Hosted.hostProtocolSpec shape shapes) := by
  have many : ¬ Subsingleton (Fin (shape.claimCount + shapes.length) → F128) := fun single =>
    claims (by have := (subsingleton_vector_iff F128 _).1 single; omega)
  have whole : PricedByNodeCount (0 + 1 + (Hosted.hostRounds shape shapes + 0))
      (Hosted.hostProtocolSpec shape shapes) :=
    PricedByNodeCount.append (PricedByNodeCount.challenge many PricedByNodeCount.done) fun _ =>
      PricedByNodeCount.append (scheduledRounds_pricedByNodeCount _ _ _) fun _ =>
        PricedByNodeCount.message fun _ => PricedByNodeCount.message fun _ => PricedByNodeCount.done
  rwa [Nat.zero_add, Nat.add_zero] at whole

/-- **The port parameter phase takes one node**, none when it draws nothing. Without a family it
draws nothing, and the draw count is zero. -/
theorem drawSpec_pricedByNodeCount {O : OracleBundle} {S : Type}
    (contracts : PortId → PortFamilyContract O S) (ids : List PortId) :
    PricedByNodeCount (if drawCount contracts ids = 0 then 0 else 1) (drawSpec contracts ids) := by
  unfold drawSpec
  by_cases empty : ids.isEmpty
  · have zero : drawCount contracts ids = 0 := by
      rw [List.isEmpty_iff.1 empty]
      rfl
    rw [ite_eq_left empty, ite_eq_left zero]
    exact PricedByNodeCount.done
  · rw [ite_eq_right empty]
    exact pricedByNodeCount_vector (drawCount contracts ids)

/-! ### Paths -/

/-- A Sum-check round has a path. -/
theorem nonempty_path_round (bound degree : ℕ) :
    Nonempty (FreeM.Path (Hosted.scheduledCodec bound degree).roundProtocolSpec) :=
  ⟨⟨fun _ => (0 : F128), (), ⟨⟩⟩⟩

/-- Scheduled Sum-check rounds have a path. -/
theorem nonempty_path_rounds (bound : ℕ) (degreeLeft : ℕ → ℕ) :
    ∀ n, Nonempty (FreeM.Path (Hosted.scheduledSumcheckProtocolSpec bound degreeLeft n))
  | 0 => ⟨⟨⟩⟩
  | n + 1 => by
    obtain ⟨round⟩ := nonempty_path_round bound (degreeLeft n)
    obtain ⟨rest⟩ := nonempty_path_rounds bound degreeLeft n
    exact ⟨FreeM.Path.append _ _ round rest⟩

/-- The host batch has a path. -/
theorem nonempty_path_hostProtocolSpec (shape : Hosted.NativeShape)
    (shapes : List Hosted.MemberShape) :
    Nonempty (FreeM.Path (Hosted.hostProtocolSpec shape shapes)) := by
  obtain ⟨rounds⟩ := nonempty_path_rounds (Hosted.hostDegreeBound shape shapes)
    (Hosted.degreeLeftOf (Hosted.degreeSchedule shape shapes)) (Hosted.hostRounds shape shapes)
  exact ⟨FreeM.Path.append _ _ ⟨(), ⟨⟩⟩
    (FreeM.Path.append _ _ rounds ⟨fun _ => (0 : F128), fun _ _ => (0 : F128), ⟨⟩⟩)⟩

/-! ### The rows' node counts -/

namespace FullShape

variable (full : FullShape)

/-- The native challenges take one node: the halt check has none, and the batch draws at least
17 coefficients. -/
theorem length_ledgerNodes_bytecodeChallenges :
    (ledgerNodes (stageRows full .bytecodeChallenges)).length = 1 := by
  have pos : full.bytecodeChallenges ≠ 0 := by
    unfold Ledger.Full.FullShape.bytecodeChallenges
    omega
  have plain := length_ledgerNodes_plainLinear (.challenges .bytecode) full.bytecodeChallenges
  rw [ite_eq_right pos] at plain
  cases h : full.base.committed <;>
    simp only [stageRows, bytecodeChallengesRows, h, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, Ledger.Full.lift_append, ledgerNodes_append, List.length_append, plain]
  rfl

/-- The port parameters take one node, none when they draw nothing. -/
theorem length_ledgerNodes_portParameters :
    (ledgerNodes (stageRows full .portParameters)).length =
      if coordinates full.portGroups = 0 then 0 else 1 :=
  length_ledgerNodes_lift_draw .ports full.portGroups rfl

/-- The batch rows take one node for the batching draw, one per round, and one for the static
column point of a committed program. The exit draws nothing. -/
theorem length_ledgerNodes_memoryBytecode :
    (ledgerNodes (stageRows full .memoryBytecode)).length =
      1 + (Ledger.hostedDegrees full.base.logKBytecode 2 full.bytecodeMembers).length +
        if full.base.committed then 1 else 0 := by
  have batching : (ledgerNodes (lift (Ledger.Epoch1.draw (.batching .bytecode)
      (if full.ports.isEmpty && full.base.crossings.isEmpty then .plain else .phase 1)
      [Ledger.group (.linear (1 + full.bytecodeMembers.length)) 0]))).length = 1 := by
    rw [length_ledgerNodes_lift_draw _ _ (by split <;> rfl), coordinates_group]
    simp [Ledger.GroupKind.len]
  have exit : (ledgerNodes (lift (full.base.exit .bytecode))).length = 0 := rfl
  have columns : (ledgerNodes (lift (if full.base.committed then
      Ledger.Epoch1.draw (.staticColumns .bytecode) (.phase 1) [Ledger.group (.columnPoint 8) 0]
      else []))).length = if full.base.committed then 1 else 0 := by
    split
    · rw [length_ledgerNodes_lift_draw _ _ rfl, coordinates_group]
      rfl
    · rfl
  simp only [stageRows, memoryBytecodeRows, Ledger.Full.lift_append, ledgerNodes_append,
    List.length_append, batching, exit, columns, length_ledgerNodes_lift_sumcheck, Nat.add_zero]

end FullShape

/-! ### The stages are exactly priced -/

namespace FullShape

variable (full : FullShape)

/-- **The native challenges of `memory.bytecode` are exactly priced by their rows.** The
verifier checks the public halt, which draws nothing, then draws all `bytecodeChallenges`
coefficients as one vector: the 17 native coefficients and the configured extra ones.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::draw_host_challenges`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem bytecodeChallenges_exactlyPricedBy :
    ExactlyPricedBy (stageRows full .bytecodeChallenges)
      (Memory.Bytecode.configuredCoefficientProtocolSpec (full.bytecodeChallenges - 17)) := by
  have count := pricedByNodeCount_vector (17 + (full.bytecodeChallenges - 17))
  rw [ite_eq_right (by omega)] at count
  exact count _ (length_ledgerNodes_bytecodeChallenges full)

/-- **The port parameter phase is exactly priced by its rows**, when the port families draw as
many parameters as the ledger's port groups (`draws`). Without a family both sides are empty.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:205` (`draw_parameters`) -/
theorem portParameters_exactlyPricedBy {O : OracleBundle} {S : Type}
    (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
    (draws : drawCount contracts ids = coordinates full.portGroups) :
    ExactlyPricedBy (stageRows full .portParameters) (drawSpec contracts ids) := by
  refine drawSpec_pricedByNodeCount contracts ids _ ?_
  rw [length_ledgerNodes_portParameters, draws]

/-- **The bytecode host batch is exactly priced by the batch rows of a public program.** The
native part is the one bytecode claim over the bytecode address (`claims`, `rounds`), and the
members have the ledger's degree lists in host order (`members`). The batching draw, the rounds
and the terminal messages then take the ledger's batching node and one node per round.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify_batch`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` -/
theorem memoryBytecode_exactlyPricedBy (shape : Hosted.NativeShape)
    (shapes : List Hosted.MemberShape) (claims : shape.claimCount = 1)
    (rounds : shape.rounds = full.base.logKBytecode)
    (members : shapes.map (fun m => List.ofFn m.degrees) = full.bytecodeMembers)
    (program : full.base.committed = false) :
    ExactlyPricedBy (stageRows full .memoryBytecode) (Hosted.hostProtocolSpec shape shapes) := by
  refine hostProtocolSpec_pricedByNodeCount shape shapes (by omega) _ ?_
  rw [length_ledgerNodes_memoryBytecode, program, hostRounds_eq_length_hostedDegrees shape shapes 2,
    rounds, members]
  rfl

/-- **Exact pricing of the host batch holds exactly for public programs.** For a committed
program the batch rows end with the static column point, one node that the host batch does not
draw, so no path uses it. Rust draws that point after the host batch.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1116-1118` (`static_columns`) -/
theorem memoryBytecode_exactlyPricedBy_iff (shape : Hosted.NativeShape)
    (shapes : List Hosted.MemberShape) (claims : shape.claimCount = 1)
    (rounds : shape.rounds = full.base.logKBytecode)
    (members : shapes.map (fun m => List.ofFn m.degrees) = full.bytecodeMembers) :
    ExactlyPricedBy (stageRows full .memoryBytecode) (Hosted.hostProtocolSpec shape shapes) ↔
      full.base.committed = false := by
  refine ⟨fun h => ?_, memoryBytecode_exactlyPricedBy full shape shapes claims rounds members⟩
  obtain ⟨path⟩ := nonempty_path_hostProtocolSpec shape shapes
  have count := (hostProtocolSpec_pricedByNodeCount shape shapes (by omega)).length_eq path h
  rw [length_ledgerNodes_memoryBytecode, hostRounds_eq_length_hostedDegrees shape shapes 2,
    rounds, members] at count
  cases committed : full.base.committed
  · rfl
  · rw [committed] at count
    simp at count

end FullShape

/-! ### The port batch at `memory.bytecode` -/

/-- **The port batch has the ledger's shape.** The port families draw as many parameters as the
ledger's port groups (`draws`). The native part is the one bytecode claim over the bytecode
address (`claims`, `rounds`). The batch's members, the add-ons' claims and then the port claims,
have the ledger's bytecode member degree lists in host order (`members`).

These are not proved: no module builds the port batch from the full shape yet. Rust's draws and
members: `crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:205`
(`draw_parameters`), `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the hosted
inputs in order). -/
structure PortBatchHasShape {I : Type} {B : OracleBundle} {σ : Type} (full : FullShape)
    (d : Schedule.PortBatchStage I B σ) : Prop where
  /-- The port families draw the ledger's port parameters. -/
  draws : drawCount d.contracts d.ids = coordinates full.portGroups
  /-- The native part is one claim. -/
  claims : d.shape.claimCount = 1
  /-- The native claim runs over the bytecode address. -/
  rounds : d.shape.rounds = full.base.logKBytecode
  /-- The members have the ledger's degree lists. -/
  members : (d.addons.precedingShapes ++ portShapes d.contracts d.ids).map
    (fun m => List.ofFn m.degrees) = full.bytecodeMembers
  /-- The stage's program is committed exactly when the shape's is. -/
  committed : d.committed = full.base.committed

section PortBatch

variable {I : Type} {B : OracleBundle} {σ : Type} (full : FullShape)
  (d : Schedule.PortBatchStage I B σ)

/-- The port batch takes the parameter node, the batching node and one node per round. -/
theorem portBatchSpec_pricedByNodeCount (h : PortBatchHasShape full d) :
    PricedByNodeCount
      ((if coordinates full.portGroups = 0 then 0 else 1) +
        (1 + (Ledger.hostedDegrees full.base.logKBytecode 2 full.bytecodeMembers).length))
      (Schedule.portBatchSpec d.addons d.contracts d.ids (shape := d.shape)) := by
  have host := hostProtocolSpec_pricedByNodeCount d.shape
    (d.addons.precedingShapes ++ portShapes d.contracts d.ids) (by rw [h.claims]; omega)
  rw [hostRounds_eq_length_hostedDegrees _ _ 2, h.rounds, h.members] at host
  have whole : PricedByNodeCount
      ((if drawCount d.contracts d.ids = 0 then 0 else 1) +
        (1 + (Ledger.hostedDegrees full.base.logKBytecode 2 full.bytecodeMembers).length + 0) + 0)
      (Schedule.portBatchSpec d.addons d.contracts d.ids (shape := d.shape)) :=
    PricedByNodeCount.append
      (PricedByNodeCount.append (drawSpec_pricedByNodeCount d.contracts d.ids) fun _ =>
        PricedByNodeCount.append host fun _ => PricedByNodeCount.done) fun _ =>
      PricedByNodeCount.done
  rwa [h.draws, Nat.add_zero, Nat.add_zero] at whole

/-- **The port batch is exactly priced by the rows of the port parameters and the batch**, for a
public program. The batch draws the port parameters, then runs the host batch, as Rust does
inside `prepare_ports_stream`; the ledger gives the parameter draw its own stage just before.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:205` (`draw_parameters`),
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:230` (`run`) -/
theorem portBatch_exactlyPricedBy (h : PortBatchHasShape full d)
    (program : full.base.committed = false) :
    ExactlyPricedBy (FullShape.stageRows full .portParameters ++
        FullShape.stageRows full .memoryBytecode)
      (Schedule.portBatchSpec d.addons d.contracts d.ids (shape := d.shape)) := by
  refine portBatchSpec_pricedByNodeCount full d h _ ?_
  rw [ledgerNodes_append, List.length_append, FullShape.length_ledgerNodes_portParameters,
    FullShape.length_ledgerNodes_memoryBytecode, program]
  rfl

/-- **The batch rows alone do not price the port batch when the ports draw.** The port batch
draws the port parameters itself, while the ledger lists that draw at the stage before. So a
path of the port batch takes one draw more than the rows of `memory.bytecode` have nodes.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:205` (`draw_parameters`) -/
theorem portBatch_not_exactlyPricedBy (h : PortBatchHasShape full d)
    (program : full.base.committed = false) (drawn : coordinates full.portGroups ≠ 0) :
    ¬ ExactlyPricedBy (FullShape.stageRows full .memoryBytecode)
      (Schedule.portBatchSpec d.addons d.contracts d.ids (shape := d.shape)) := by
  intro priced
  have ids : d.ids.isEmpty = false := by
    cases empty : d.ids.isEmpty
    · rfl
    · have zero : drawCount d.contracts d.ids = 0 := by
        rw [List.isEmpty_iff.1 empty]
        rfl
      exact absurd (h.draws ▸ zero) drawn
  obtain ⟨host⟩ := nonempty_path_hostProtocolSpec d.shape
    (d.addons.precedingShapes ++ portShapes d.contracts d.ids)
  have draw : FreeM.Path (drawSpec d.contracts d.ids) := by
    unfold drawSpec
    rw [ite_eq_right (by rw [ids]; exact Bool.false_ne_true)]
    exact ⟨(), ⟨⟩⟩
  have path : FreeM.Path (Schedule.portBatchSpec d.addons d.contracts d.ids (shape := d.shape)) :=
    FreeM.Path.append _ _ (FreeM.Path.append _ _ draw (FreeM.Path.append _ _ host ⟨⟩)) ⟨⟩
  have count := (portBatchSpec_pricedByNodeCount full d h).length_eq path priced
  rw [FullShape.length_ledgerNodes_memoryBytecode, program, ite_eq_right drawn] at count
  simp at count

end PortBatch

end BinaryJoltQed.Piop.Composition.Full
