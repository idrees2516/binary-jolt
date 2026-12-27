import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PortBatchStep
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.RouteFree

/-!
# The scheduled port batch ignores the route

The scheduled verifier takes the law that its stages ignore the route (`Step.RouteFree`). This
file proves that law for a stage that runs a script, when the script does not read the route
(`Step.routeFree_ofScript`). The scheduled port batch is such a stage when its statement does
not read the route (`runsPortBatch_routeFree`).

This gives the law for the `memory.bytecode` stage only. The host's start value, its other
stages and its closing script are abstract fields of `HostBatches`, so their law stays a
premise.

## Main statements

* `Step.routeFree_ofScript`: a script stage that does not read the route is route-free.
* `runsPortBatch_routeFree`: a `memory.bytecode` stage that runs the port batch is route-free.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost)
open BinaryJoltQed.Piop.Hosted (NativeShape NativePart)
open BinaryJoltQed.Piop.Reduce.Ports.General (PortFamilyContract)
open BinaryJoltQed.Piop.Ports (PortId)

/-- **A script stage that does not read the route is route-free.** The script at `(r, j)` is the
script `body` at `j`. The merge does not read the route. So the stage at two routes runs the same
script before rests with the same public part. -/
theorem Step.routeFree_ofScript {R J Y : Type} {B : OracleBundle} {σ : Type}
    (p : OracleProtocolSpec) [Choreo.HasUniformChallenges p]
    (body : J → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ) :
    (Step.ofScript p (fun rj x => body rj.2 x) merge : Step (R × J) B σ).RouteFree := by
  intro r r' j x q k k' h
  change ((body j x).bind fun y => k (merge x y)).toPublic =
    ((body j x).bind fun y => k' (merge x y)).toPublic
  rw [Choreo.toPublic_bind, Choreo.toPublic_bind]
  simp only [h]

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool}
  {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}
  (A : AddonClaims (O := O) cfg (BytecodeStatement host))
  (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId)
  {shape : NativeShape} (native : BytecodeStatement host → NativePart O shape)
  (nativeTargets : BytecodeStatement host → Fin shape.claimCount → F128)

/-- **A `memory.bytecode` stage that runs the port batch is route-free.** Let the schedule's
`memory.bytecode` stage run the port batch at the statement `stmtOf (r, j) v`. If that statement
does not read the route `r`, the stage is route-free. The stage is the host's `memory.bytecode`
stage (`HostBatches.hostStep`), which the schedule runs there.

Why each premise is there:
* `runs`: the stage is the port batch (`RunsPortBatch`).
* `ignores`: the batch's statement depends on the instance and the earlier values only. The
  route steers only the honest prover.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`prepare_ports_stream`) -/
theorem runsPortBatch_routeFree (committed : Bool) {R J σ : Type}
    (hb : HostBatches (R × J) O σ) (stmtOf : R × J → σ → BytecodeStatement host)
    (merge : σ → ScheduledPortBatchOutput A contracts ids committed (shape := shape) → σ)
    (runs : RunsPortBatch A contracts ids native nativeTargets committed hb stmtOf merge)
    (ignores : ∀ (r r' : R) (j : J) (v : σ), stmtOf (r, j) v = stmtOf (r', j) v) :
    (hb.hostStep .memoryBytecode).RouteFree := by
  rw [runs]
  intro r r' j x q k k' h
  have same : (fun rj v =>
        scheduledPortBatchScript A contracts ids committed native nativeTargets (stmtOf rj v)) =
      fun (rj : R × J) v =>
        scheduledPortBatchScript A contracts ids committed native nativeTargets
          (stmtOf (r, rj.2) v) := by
    funext rj v
    rw [ignores rj.1 r rj.2 v]
  rw [same]
  exact Step.routeFree_ofScript _
    (fun j v => scheduledPortBatchScript A contracts ids committed native nativeTargets
      (stmtOf (r, j) v)) merge
    r r' j x q k k' h

end BinaryJoltQed.Piop.Composition.Full.Schedule
