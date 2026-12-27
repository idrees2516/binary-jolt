import BinaryJoltQed.Piop.Keccak.Link.Proofs.Batch
import BinaryJoltQed.Piop.Keccak.Link.Proofs.InputStates
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# The coefficient draw of the Keccak RAM gathers is checked

After the GKR, Rust draws one coefficient per Keccak RAM endpoint and registers the two RAM
gathers. The router later checks that all gathers sum to zero. This module gives that draw a
round-by-round certificate (`Router.Slots.Checked`) with error `1/q`, where `q` is the field size.

The certificate's state is that every endpoint closes. If one endpoint does not close, the
router's sum closes on at most a `1/q` share of the coefficients (`ramMergedGathers_batch`).
A closed input endpoint fixes segment 0 of the GKR's starts (`baseInputs_eq_ramInputs`). So the
same draw certifies the statement about segment 0, with no premise that the endpoint closes.

## Main definitions

* `RamGathersClose`: the router's sum closes at the drawn coefficients.

## Main statements

* `ramGathers_checked`: the draw is checked from "every endpoint closes" to `RamGathersClose`.
* `baseInputs_checked`: the same draw is checked from the segment 0 equation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Interactive Interaction OracleComp
open scoped ENNReal
open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)
open Router.Slots (Checked Errors)
open Router.Slots.Virtual (RamSources)
open Piop.Keccak (States boundaryTable)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

variable {entries : RecordEntries} {bundle M : OracleBundle} {A : Type}
  {tail : OracleProtocolSpec} [Choreo.HasUniformChallenges tail]

/-- **The router's sum closes at the drawn coefficients.** The two merged Keccak RAM gathers,
built with coefficients `c`, have residuals that sum with `other` to zero.

Read `other` as the residual of the rest of the router. It is fixed before the draw.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:177`, `register_port_gathers` -/
def RamGathersClose (logT : ℕ) (sources : RamSources bundle) (data : bundle.Data)
    (endpoints : List Endpoint) (other : F128) (c : Fin endpoints.length → F128) : Prop :=
  ((mergedGathers sources endpoints c).map fun g => g.residual logT data).sum + other = 0

/-- **The draw of the RAM gather coefficients is checked.** The verifier draws one uniform
coefficient per Keccak RAM endpoint, then runs the rest `k`. Suppose each continuation is
checked from `RamGathersClose` at its coefficients. Then the whole is checked from the state
that every endpoint closes. The error at the draw is `1/q`.

How to read it: if some endpoint does not close, the router's sum closes with probability at
most `1/q` (`ramMergedGathers_batch`). The premise `price` names that error at the draw.
`children` is the certificate of the rest, which must test the router's sum.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::register_ram`;
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:185`, `register_port_gathers_with` -/
theorem ramGathers_checked (logT : ℕ) (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) (sources : RamSources bundle)
    (data : bundle.Data) (other : F128)
    {k : (Fin (ramEndpoints keccak tables low outputs r).length → F128) →
      Choreo .oracle (.base bundle) M Unit Unit A tail}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge
      (Fin (ramEndpoints keccak tables low outputs r).length → F128) tail)}
    (price : err ⟨.inl ⟨⟩, rfl⟩ = (Fintype.card F128 : ℝ≥0∞)⁻¹)
    (children : ∀ c, Checked (k c) data
      (RamGathersClose logT sources data (ramEndpoints keccak tables low outputs r) other c)
      post (errChild oracleRoles err c)) :
    Checked (.challenge _ k) data
      (∀ e ∈ ramEndpoints keccak tables low outputs r, e.residual sources data = 0) post err := by
  refine Router.Slots.Checked.draw _ (fun bad => ?_) children
  rw [price]
  push Not at bad
  exact ramMergedGathers_batch logT keccak tables low outputs r sources data other bad

/-- **Segment 0 of `base` is the RAM's input words, except for one bad draw.** The draw of the
RAM gather coefficients is checked from the equation of `baseInputs_eq_ramInputs`. Suppose
segment 0 of `base` differs from the input port words minus the constants. Then the router's sum
closes with probability at most `1/q`.

How to read it: the input endpoint is the second entry of `ramEndpoints`. `point` and `target`
say its opening point and target are those of the GKR's input claim. Its flags are the short
flags on a short corner and zero elsewhere, as Rust sets them. The other premises are those of
`baseInputs_eq_ramInputs`. They are facts about the history before the draw. `price` and
`children` are as in `ramGathers_checked`.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:433-459`, `Routing::finish` -/
theorem baseInputs_checked {keccak : KeccakShape}
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (g : CornerRecords keccak entries) (base : States) (nonempty : keccak.partitions ≠ [])
    (middle : CheckpointClaimsHold g (boundaryPoint split.middle) split.targets.middle)
    (inputs : CheckpointClaimsHold g (boundaryPoint claims.inputs) split.targets.inputs)
    (holds : claims.inputs.Holds (boundaryTable (gkrShape keccak) (g.checkpointStates base)))
    (selector : openingSelector keccak (boundaryPoint claims.inputs) ≠ 1)
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak g.tables g.records ramAt sources data)
    (logT : ℕ) (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak)
    (r : RamOpenings keccak) (point : r.inputs = openingPointOf keccak (boundaryPoint claims.inputs))
    (target : r.inputTarget = split.targets.inputs.input) (other : F128)
    {k : (Fin (ramEndpoints keccak g.tables low outputs r).length → F128) →
      Choreo .oracle (.base bundle) M Unit Unit A tail}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge
      (Fin (ramEndpoints keccak g.tables low outputs r).length → F128) tail)}
    (price : err ⟨.inl ⟨⟩, rfl⟩ = (Fintype.card F128 : ℝ≥0∞)⁻¹)
    (children : ∀ c, Checked (k c) data
      (RamGathersClose logT sources data (ramEndpoints keccak g.tables low outputs r) other c)
      post (errChild oracleRoles err c)) :
    Checked (.challenge _ k) data
      (segmentValue keccak base (boundaryPoint claims.inputs) 0 =
        inputValue keccak g.tables g.records ramAt
            (openingPointOf keccak (boundaryPoint claims.inputs)) -
          ∑ c, inputConstants keccak (openingPointOf keccak (boundaryPoint claims.inputs))
            (fun c => if cornerPartition keccak c = .short then r.shortFlags else 0) c)
      post err := by
  refine (ramGathers_checked logT keccak g.tables low outputs r sources data other price
    children).weaken (fun closed => ?_) fun _ _ h => h
  have input := closed _ (List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_singleton_self _)))
  rw [point, target] at input
  exact baseInputs_eq_ramInputs split g base nonempty middle inputs holds selector ramAt sources
    data named _ input

end BinaryJoltQed.Piop.Keccak.Link
