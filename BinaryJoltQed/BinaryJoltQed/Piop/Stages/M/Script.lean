import BinaryJoltQed.Piop.Stages.M.Front.Cert
import BinaryJoltQed.Piop.Stages.M.Outer.Script
import BinaryJoltQed.Piop.Stages.M.Bridge.Seam
import BinaryJoltQed.Piop.Stages.M.Bridge.Cycles
import BinaryJoltQed.Piop.Stages.M.Bridge.Coverage.Bridge
import BinaryJoltQed.Piop.Stages.Configured.Cycle.Routers

/-!
# The RV64IM verifier from the integer front to the M checks, as one block

With reserved M ranks the verifier runs, after the trace commitment, the integer front, then
`spartan.outer` with its sparse prologue, M registration, `router.slots` in prefix mode,
`router.cycles` with the M gather member, and the M checks
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:140-149` for the front,
lines 185-200 for `spartan.outer`, 203-205 for registration and 258-273 for `router.slots`;
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`, lines 592-686,
for `router.cycles` and `RouterSession::read_cycles`, lines 768-776, for the M checks). This file
writes that slice of the protocol as the block `Rv64imContext.frontThroughMChecks`, one `run` line
per stage in transcript order:

```
protocol
  input x
  run query ← fun _ => ctx.bitzPrefixOStage.script x
  run sent ← fun _ => ctx.auxSendOStage.script query
  run f ← fun _ => ctx.exponentOStage.script sent
  run sparse ← fun _ => (ctx.sparsePrologue inputOf).script f
  run drawn ← fun _ => (ctx.outerAuxDraw inputOf).script sparse
  run u ← fun _ => (ctx.outerHostedStage inputOf view.trace view.bytecode routes).script
    (hostedOuterInputOf _ _ drawn)
  run g ← fun _ => (registerIntegerStage (.ofBridge view)
    (RegisterView.ofBridge view).fixedClaims).script (endpointsOf f u)
  run s ← fun _ => (prefixRouterSlotsStage N (slotsGathers view)).script
    ⟨u.lane.ρ₁, u.lane.r₁, u.lane.values, g.coverage⟩
  run w ← fun _ => (rv64imRouterCyclesStage B S T native fun c => slice c.x 0 6).script
    (⟨s.input.r₁, s.x, s.folds.get⟩, ⟨s.input.gathers, rv64imPending s⟩)
  run m, oracles o ← fun _ => (mChecksStage (bridgeRecordView view certificate T advice)).script w
  output m, oracles o
```

1. `query`, `sent`, `f`: the integer front (`integerFrontBlock`). The verifier fixes the prime `q`
   and runs the PIOP over `𝔽_q` to the pending query `(q, r, u)`; the prover commits the
   auxiliary payload; the verifier runs the exponent checks, which end in the carried claims
   beside the leaf split `f`.
2. `sparse`, `drawn`, `u`: `spartan.outer` (`spartanOuterBlock`). The verifier draws the sparse
   challenges of every reserved M block, then the auxiliary coefficients `γ`, then `τ`, and runs
   the batch of the native zero-check with the comparison, decoder and auxiliary members, which
   ends in the native claims `(ρ₁, r₁, az, bz, cz)`, the sparse endpoint values and the auxiliary
   partials `u`.
3. `g`: M registration. It registers the endpoint values `endpointsOf f u` at the bridge's own
   weights, draws the membership point `τ` and the gather coefficients `c`, and outputs one
   gather value per source.
4. `s`: `router.slots` in prefix mode, on the outer point and values of `u` and the gathers of
   `g`, whose summed claim is the cube sum of the bridge's gather polynomials. It ends in the slot
   point `x`, the five folds, the coefficient `α` and the residual.
5. `w`: `router.cycles`, the native routers on `r₁`, `x` and the folds, hosted with the M gather
   member on the pending cycle claim `(x_{0:6}, α, residual)` of the prefix (`rv64imPending`). It
   ends in the cycle point `r₃`, the native cells, the pushed weights and the column reads.
6. `m`: the M checks on the output of `router.cycles`, read through the bridge's record view: the
   coverage check, the draws of `(c, β)`, `τ` and `μ`, and the read plan, which end in the record
   claim and the folded column claim.

## Which links are parameters

The block takes eight parameters that fix what some of its lines do:

* `inputOf`, the decoder pieces that each sparse decoder draw reads from the front's split. The
  front's output gives the claims before these draws only at the input builder `decoderInput`,
  which reads the pieces from the split (`decoderInput_holds`); at any other `inputOf` those
  claims are an obligation on the input (`spartanOuterBlockStage`).
* `endpointsOf`, the endpoint values that registration reads from the front's output and the
  outer stage's output: the front's native endpoints, then the zero claims of the sign extensions
  and the sparse endpoint values (`stream.rs:330-385`, `register_integer`).
* `N`, the native data of the prefix `router.slots`.
* `B`, `S`, `T`, `native` and `advice`, the data of `router.cycles`: the cycle batch, its side
  family, the sources, the cell reader and the advice cell. For RV64IM these are the concrete
  routers with the `Advice(r₃)` cell, the mirrors and the bridge's sources.

The later pull request defines `endpointsOf` as the hosted endpoints of the hosted seam, `N` and
the `router.cycles` data with the concrete `router.cycles` of RV64IM. `decoderInput` is defined
here (`Rv64imContext.decoderInput`), but the block does not fix `inputOf` to it.

Registration differs from Rust in the weights, and supplying the parameters does not remove the
difference. Line `g` registers `RegisterView.fixedClaims (endpointsOf f u)`: each endpoint value
at the weight fixed in the bridge view (`Registration.endpointWeight`). Rust registers each
endpoint at the weight of the claim it registers, `endpoint.claim.omega`
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:86-127`). This is the fixed-weight
difference of `registerThenSlots`, which this block has too.

Every other line reads its input from earlier outputs as written above. The block has no
certificate here: its links between the stages' claims are those of the later pull request.

## Main definitions

* `Rv64imContext.frontThroughMChecksSpec`: the messages and challenges of the ten `run` lines.
* `Rv64imContext.frontThroughMChecks`: the block.

## Main statements

* `Rv64imContext.frontThroughMChecks_eq_bind`: the block is its ten stage scripts bound in order,
  by `rfl`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (slice)
open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Piop.Integer.Records (Block)
open BinaryJoltQed.Piop.Integer.Bridge (BridgeView CoverageOutput PointerCertificateView)
open BinaryJoltQed.Verifier.Transcript (F128)
open M
open scoped Interactive.Choreo.ProtocolNotation

/-- **The gathers of the prefix `router.slots` on a bridge view**: the sum of the registered
gather values, against the cube sum of the bridge's gather polynomials (`bridgeGather`). -/
abbrev M.slotsGathers {O : OracleBundle} (view : BridgeView O) :
    SlotsGathers O (CoverageOutput view.logRecords view.sourceCount
      view.registration.endpointCount) :=
  rv64imSlotsGathers (bridgeGather view) (bridgeGather_le view)

namespace Rv64imContext

variable (ctx : Rv64imContext) (inputOf : Block → ctx.front.Split → DecoderInput)
  (view : BridgeView ctx.front.extended) (certificate : PointerCertificateView view)
  (routes : Protocol.Routes.Context) (N : SlotsNative ctx.front.extended view.logT)
  (endpointsOf : ctx.FrontOutput →
    HostedOuterOutput (ctx.sparseSteps inputOf) ctx.front.levels view.admitted →
    Fin view.registration.endpointCount → F128)
  {NOut : Type} (B : Batch ctx.front.extended (CycleRoutersInput view.logT) NOut)
  {ι : Type} (S : B.Side ι)
  (T : CycleSources ctx.front.extended
    (CoverageOutput view.logRecords view.sourceCount view.registration.endpointCount)
    view.logT view.sourceCount)
  (native : B.SentOut → T.Cell → F128) (advice : NOut → F128)

/-- **The messages and challenges from the integer front to the M checks**: those of the ten
`run` lines, in transcript order, then the `output` line. -/
abbrev frontThroughMChecksSpec : OracleProtocolSpec :=
  ctx.bitzPrefixOStage.spec.append fun _ =>
  ctx.auxSendOStage.spec.append fun _ =>
  ctx.exponentOStage.spec.append fun _ =>
  (ctx.sparsePrologue inputOf).spec.append fun _ =>
  (ctx.outerAuxDraw inputOf).spec.append fun _ =>
  (ctx.outerHostedStage inputOf view.trace view.bytecode routes).spec.append fun _ =>
  (registerIntegerStage (.ofBridge view) (RegisterView.ofBridge view).fixedClaims).spec.append
    fun _ =>
  (prefixRouterSlotsStage N (slotsGathers view)).spec.append fun _ =>
  (rv64imRouterCyclesStage B S T native fun c => slice c.x 0 6).spec.append fun _ =>
  (mChecksStage (bridgeRecordView view certificate T advice)).specThenOutput

/-- **The RV64IM verifier from the integer front to the M checks, as a block**: the ten stages in
transcript order, each on the input built from the earlier outputs (module docstring).

Eight parameters fix what some lines do: the decoder pieces `inputOf`, the endpoint values
`endpointsOf` of registration, the native data `N` of `router.slots`, and the data `B`, `S`, `T`,
`native`, `advice` of `router.cycles`. A later pull request defines `endpointsOf`, `N` and the
`router.cycles` data; the front gives the claims before the decoder draws only at
`inputOf = decoderInput` (`decoderInput_holds`). Registration registers
`RegisterView.fixedClaims (endpointsOf f u)`, the endpoint values at the weights fixed in the
bridge view, while Rust registers each endpoint at the weight of its claim
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:86-127`): the block has the
fixed-weight difference of `registerThenSlots`, and supplying the parameters does not remove it.
-/
def frontThroughMChecks :
    Choreo.OracleScript ctx.front.Stage ctx.Bundle
      (bridgeRecordView view certificate T advice).Output ctx.front.extended
      (ctx.frontThroughMChecksSpec inputOf view certificate routes N B S T native advice)
      Unit Unit :=
  protocol
    input x
    run query ← fun _ => ctx.bitzPrefixOStage.script x
    run sent ← fun _ => ctx.auxSendOStage.script query
    run f ← fun _ => ctx.exponentOStage.script sent
    run sparse ← fun _ => (ctx.sparsePrologue inputOf).script f
    run drawn ← fun _ => (ctx.outerAuxDraw inputOf).script sparse
    run u ← fun _ => (ctx.outerHostedStage inputOf view.trace view.bytecode routes).script
      (hostedOuterInputOf _ _ drawn)
    run g ← fun _ => (registerIntegerStage (.ofBridge view)
      (RegisterView.ofBridge view).fixedClaims).script (endpointsOf f u)
    run s ← fun _ => (prefixRouterSlotsStage N (slotsGathers view)).script
      ⟨u.lane.ρ₁, u.lane.r₁, u.lane.values, g.coverage⟩
    run w ← fun _ => (rv64imRouterCyclesStage B S T native fun c => slice c.x 0 6).script
      (⟨s.input.r₁, s.x, s.folds.get⟩, ⟨s.input.gathers, rv64imPending s⟩)
    run m, oracles o ← fun _ =>
      (mChecksStage (bridgeRecordView view certificate T advice)).script w
    output m, oracles o

/-- **The block is ten `run` lines and the `output` line**, by definition: each stage's script
followed by the rest of the block at its output. -/
theorem frontThroughMChecks_eq_bind (x : ctx.front.Stage) :
    ctx.frontThroughMChecks inputOf view certificate routes N endpointsOf B S T native advice x =
      (ctx.bitzPrefixOStage.script x).bind fun query =>
      (ctx.auxSendOStage.script query).bind fun sent =>
      (ctx.exponentOStage.script sent).bind fun f =>
      ((ctx.sparsePrologue inputOf).script f).bind fun sparse =>
      ((ctx.outerAuxDraw inputOf).script sparse).bind fun drawn =>
      ((ctx.outerHostedStage inputOf view.trace view.bytecode routes).script
        (hostedOuterInputOf _ _ drawn)).bind fun u =>
      ((registerIntegerStage (.ofBridge view) (RegisterView.ofBridge view).fixedClaims).script
        (endpointsOf f u)).bind fun g =>
      ((prefixRouterSlotsStage N (slotsGathers view)).script
        ⟨u.lane.ρ₁, u.lane.r₁, u.lane.values, g.coverage⟩).bind fun s =>
      ((rv64imRouterCyclesStage B S T native fun c => slice c.x 0 6).script
        (⟨s.input.r₁, s.x, s.folds.get⟩, ⟨s.input.gathers, rv64imPending s⟩)).bind fun w =>
      ((mChecksStage (bridgeRecordView view certificate T advice)).script w).bind fun m =>
      outputLine m :=
  rfl

end Rv64imContext

end BinaryJoltQed.Piop.Stages
