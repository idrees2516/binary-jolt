import BinaryJoltQed.Piop.Binary.Defs.Certificate
import BinaryJoltQed.Piop.Binary.Defs.Gather
import BinaryJoltQed.Piop.Binary.Defs.Records
import BinaryJoltQed.Piop.Binary.Defs.Sound
import BinaryJoltQed.Piop.Router.Cycles.Defs.Configured

/-!
# The composed binary component: its segment of the verifier

One binary product runs in four phases of the host verifier, in this order.

1. The verifier draws the zero-check point $\tau$. The host's outer batch then runs the product
   member (`productMember`) with the other members of that batch. It ends at the product endpoint
   $\rho$ with four reported values $a, b, v, h$.
2. The verifier draws the membership point $\sigma$ and the five claim coefficients $\lambda$
   (`PhaseSite::BinaryGather`).
3. The host's router registers one gather per source and joins them with the other providers.
   Then the cycle join runs. It ends at the cycle point $r_3$, with one pushed weight per source
   and the advice count.
4. The verifier draws the record vector (`RecordReduction.reduce`).
5. The host's `memory.bytecode` batch runs the record member with its other members.

## Claims and sources

There are five registered claims: the product claims $A$, $B$, $V$, then `Advice` and `Imm`
membership. Each claim has one coefficient $\lambda_c$. The gathers are not the claims. There
is one gather per source of the kind: five sources for Zbc, nine for Xgf128. The weight of a
source sums $\lambda_c$ times the claim's weight on it over the five claims (`gatherWeight`).

## Where the record member's points come from

The record member reads three points and the reduced claims. They have different origins.
* The word-bit point $r_{\mathrm{bit}}$ is a prefix of the router's slot point.
* The cycle point $r_3$, the pushed weights and the advice count come from the cycle join.
* The write point $r_5$ and the Xgf128 high increment come from `memory.value`, not from the
  cycle join. `memory.value` runs before the record draw.
The segment takes all of them from the join's output (`BinaryHost.writePoint`,
`BinaryHost.recordInput`). So the host must route the `memory.value` outputs into that output.

The segment below is this sequence. The host's steps are parameters (`BinaryHost`), so the
segment does not fix a verifier: the outer batch, the router steps and the bytecode batch are
whatever scripts the host runs there. The binary draws are fixed.

## Main definitions

* `BinaryView.records`: the record reduction of a view, with the gather weights of one draw.
* `BinaryView.Relation`: the relation the component proves.
* `BinaryView.ZeroCheckClaim`, `EndpointClaim`, `PackedClaim`, `GatherClaims`,
  `gatherResidual`: the claims between the phases.
* `BinaryHost`: the host's steps around the component.
* `CycleStage`, `BinaryHost.CycleJoin`: the configured cycle join, and the fact that the host's
  router steps run it.
* `drawStep`, `segmentSpec`, `recordPhase`, `gatherPhase`, `segment`: the segment as a script.
* `binaryComponentError`: the error of the binary draws and the record member's rounds.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped Interactive.Choreo.ProtocolNotation
open Interactive Interaction PFunctor Verifier.Transcript Piop.Hosted
open Integer.Bridge (wordBits)
open VirtualOperands (SourceId)

variable {O : OracleBundle}

namespace BinaryView

variable (view : BinaryView O)

/-- **The record reduction of a view**, for the committed digits `digits` and the gather draw
$(\rho, \sigma, \lambda)$.

How to read it: the records, the live count and the committed words are the view's. The sources
are the kind's, and the weight of a source is its gather weight at $(\rho, \sigma, \lambda)$.
`writes` adds the Xgf128 write term; Zbc has none. Only the languages read the weights, so the
draw script and the draw count do not depend on $(\rho, \sigma, \lambda)$.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction` -/
def records (digits : DigitPointer O view.logT) (writes : Bool)
    (rho sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128) : RecordReduction O where
  logT := view.logT
  logRecords := view.logRecords
  live := view.live
  live_le := view.live_le
  pointer := digits
  word := view.committed
  sources := view.kind.sources
  weight := view.gatherWeight rho sigma lambdas
  writes := writes

/-- **The relation of the binary component** on committed data: every record satisfies its
product equation, every live record names an advice row of its class, and the committed digits
encode the view's pointers, with cycle zero on every dead record.

How to read it: the digits are the committed form of the pointers. `Encodes` also puts every
pointer inside the trace. -/
def Relation (digits : DigitPointer O view.logT) (data : O.Data) : Prop :=
  view.RolesHold data ∧ view.MembershipHolds data ∧
    digits.Encodes data view.logRecords (view.pointer data) ∧
    ∀ record, view.live ≤ record → view.pointer data record = 0

/-- **The product member's input claim is true**: at the zero-check point $\tau$ the product
summand sums to zero over the record cube. -/
def ZeroCheckClaim (tau : Fin view.logRecords → F128) (data : O.Data) : Prop :=
  cubeSum (productPolynomial view tau data) = 0

/-- **The product endpoint is true**: the four values reported at $\rho$ are the extensions of
$A$, $B$, $V$ and $H$ at $\rho$. -/
def EndpointClaim (rho : Fin view.logRecords → F128) (values : Fin 4 → F128) (data : O.Data) :
    Prop :=
  values = productOutputs view data rho

/-- **The packed claim is true**: the fourth reported value is $\tilde H(\rho)$. The gather does
not read it; the opening of the committed part does. -/
def PackedClaim (rho : Fin view.logRecords → F128) (values : Fin 4 → F128) (data : O.Data) :
    Prop :=
  values 3 = productOutputs view data rho 3

/-- The three gathered values $a, b, v$ of the four reported values. -/
def gatheredValues (values : Fin 4 → F128) : Fin 3 → F128 :=
  fun k => values (Fin.castLE (by decide) k)

/-- **The five registered claims are true** at $(\rho, \sigma)$: each claim's value is its true
total, with the weights pushed to the cycles through the view's pointers. These are the claims
$A$, $B$, $V$, `Advice` and `Imm`, not the per-source gathers. -/
def GatherClaims (rho sigma : Fin view.logRecords → F128) (values : Fin 4 → F128)
    (data : O.Data) : Prop :=
  ∀ claim, view.claimTrace rho sigma (view.pointer data) data claim =
    view.claimValue sigma (gatheredValues values) claim

/-- **The binary share of the join's input residual**: for each source's gather, the pairing of
its trace product minus its value. It is zero when the five claims are true. The join's input
claim adds it to the shares of the other providers.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
def gatherResidual (rho sigma : Fin view.logRecords → F128) (values : Fin 4 → F128)
    (lambdas : Fin 5 → F128) (data : O.Data) : F128 :=
  ((view.binaryGathers rho sigma (gatheredValues values) lambdas (view.pointer data)).map
    fun g => (g.products.map fun p => p.pairing view.logT data).sum - g.value).sum

end BinaryView

/-- **The host's steps around a binary component**, with the projections the component reads.

How to read the fields:
* `outer x τ` is the outer batch from the host statement `x`, with the product member at the
  zero-check point `τ`. `endpoint` and `values` read $\rho$ and $a, b, v, h$ from its output.
* `prior y σ data` is the rest of the join's input residual: the shares of the other providers.
  It is fixed before $\lambda$ is drawn.
* `join y σ λ` is the router's gather and cycle join with the binary gathers registered, up to
  the record draw. `bitPoint`, `cyclePoint`, `writePoint` and `recordInput` read
  $r_{\mathrm{bit}}$, $r_3$, $r_5$ and the reduced claims from its output. In Rust $r_5$ and the
  high increment come from `memory.value`, so the host's `join` must include that stage's output.
  The pushed weights and the advice count come from the cycle join.
* `bytecode y σ λ z draws` is the `memory.bytecode` batch with the record member of the
  record draw `draws`. Rust builds that member from the gathers it registered at
  $(\rho, \sigma, \lambda)$, with $\rho$ the endpoint of `y`, and from the join's output `z`.
  So the batch receives the gather draw, and its member's weights are those of this draw.
* `outer_keeps` and `join_keeps` say that the outer batch and the router steps return the
  oracle data they start from. The component's claims are about that data, so the next phase
  must start from it.

The protocol specs are parameters, so the segment's spec is fixed before any draw.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the `prepare` call),
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::Output::r_5` -/
structure BinaryHost (view : BinaryView O) (drawCount : ℕ)
    (outerSpec joinSpec bytecodeSpec : OracleProtocolSpec) : Type 1 where
  /-- The host statement at the start of the segment. -/
  Input : Type
  /-- The output of the outer batch. -/
  Outer : Type
  /-- The output of the router steps. -/
  Joined : Type
  /-- The output of the bytecode batch. -/
  Output : Type
  /-- The outer batch with the product member at the zero-check point. -/
  outer : Input → (Fin view.logRecords → F128) →
    Choreo .oracle (.base O) O Unit Unit Outer outerSpec
  /-- The product endpoint $\rho$. -/
  endpoint : Outer → Fin view.logRecords → F128
  /-- The reported values $a, b, v, h$. -/
  values : Outer → Fin 4 → F128
  /-- The shares of the other providers in the join's input residual. -/
  prior : Outer → (Fin view.logRecords → F128) → O.Data → F128
  /-- The router's gather and cycle join with the binary gathers of $(\sigma, \lambda)$. -/
  join : Outer → (Fin view.logRecords → F128) → (Fin 5 → F128) →
    Choreo .oracle (.base O) O Unit Unit Joined joinSpec
  /-- The word-bit point $r_{\mathrm{bit}}$. -/
  bitPoint : Joined → Fin wordBits → F128
  /-- The cycle point $r_3$. -/
  cyclePoint : Joined → Fin view.logT → F128
  /-- The write point $r_5$, which `memory.value` draws. -/
  writePoint : Joined → Fin view.logT → F128
  /-- The reduced claims: the pushed weights and the advice count from the cycle join, and the
  high increment from `memory.value`. -/
  recordInput : Joined → RecordInput view.kind.sources.length
  /-- The bytecode batch with the record member of one record draw. The member is built from
  the outer output, the gather draw $(\sigma, \lambda)$ and the join's output. -/
  bytecode : Outer → (Fin view.logRecords → F128) → (Fin 5 → F128) → Joined →
    (Fin drawCount → F128) → Choreo .oracle (.base O) O Unit Unit Output bytecodeSpec
  /-- The outer batch returns the oracle data it starts from, on every transcript. -/
  outer_keeps : ∀ x tau (data : O.Data) tr, ((outer x tau).eval data tr).2.2 = data
  /-- The router steps return the oracle data they start from, on every transcript. -/
  join_keeps : ∀ y sigma lambdas (data : O.Data) tr,
    ((join y sigma lambdas).eval data tr).2.2 = data

/-- **The configured cycle join on the component's oracles.** It names the admitted
configuration, the trace table inside the oracle data, and the native and hosted members. The
binary gathers are among the hosted members.

How to read it: the oracles of the join are `O` itself, with the trace table `trace`. So the
join reads the same committed data as the component.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` (the binary
gathers), `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
structure CycleStage (O : OracleBundle) : Type 1 where
  /-- The admitted configuration. -/
  admitted : Verifier.Admitted
  /-- The trace table inside the oracle data. -/
  trace : O.Data → BitTable admitted
  /-- The statement of the join. -/
  Stmt : Type
  /-- The link phase, if any. -/
  phase : Option Router.Cycles.LinkPhase
  /-- The native members and their occupancy. -/
  native : Router.Cycles.NativeConfiguration admitted ⟨O, trace⟩ Stmt phase
  /-- The hosted members, the binary gathers among them. -/
  hosted : Option native.batch.Hosted

namespace CycleStage

variable (stage : CycleStage O)

/-- The members of the join: the native members, then the hosted ones. -/
abbrev batch : Router.Cycles.MemberBatch stage.admitted O
    (Router.Cycles.LinkedStatement stage.Stmt stage.phase) :=
  stage.native.batch.withHosted stage.admitted stage.hosted

/-- The messages and challenges of the join. -/
abbrev spec : OracleProtocolSpec :=
  Router.Cycles.configuredProtocolSpec stage.admitted.logT stage.phase stage.batch.count
    stage.batch.Opening

/-- **The join as a script**: `configuredProtocol` at the stage's configuration. -/
def join : Choreo.OracleScript stage.Stmt O stage.batch.Out O stage.spec Unit Unit :=
  Router.Cycles.configuredProtocol stage.admitted stage.phase stage.native stage.hosted

/-- The cycle point $r_3$ of an output of the join. -/
def cyclePoint (out : stage.batch.Out) : Fin stage.admitted.logT → F128 :=
  Router.Cycles.configuredCyclePoint stage.native stage.hosted out

/-- **The join's output claims are true**: the openings are true and the pending link claims
hold (`configuredOutputLanguage`). -/
def OutputHolds (out : stage.batch.Out) (data : O.Data) : Prop :=
  (out, data) ∈ Router.Cycles.configuredOutputLanguage stage.native stage.hosted

/-- **The join's input claims are true** (`configuredInputLanguage`). -/
def InputHolds (statement : stage.Stmt) (data : O.Data) : Prop :=
  (statement, data) ∈ Router.Cycles.configuredInputLanguage stage.phase stage.native stage.hosted

/-- **The router steps around the join**: a step before it, the join, then a step after it. -/
abbrev joinSpec (preSpec afterSpec : OracleProtocolSpec) : OracleProtocolSpec :=
  FreeM.append preSpec fun _ => FreeM.append stage.spec fun _ => afterSpec

end CycleStage

/-- **The host's router steps run the configured cycle join.** The steps are three: a step
`pre` before the join (the gather registration and the slot batch), the join at the statement
`statement u`, and a step `after` (the `memory.value` stage). The cycle point that the
component reads is the join's $r_3$.

Why each field is there.
* `join_eq` says what the router steps are. It is the link that lets the join's own soundness
  (`configured_certifies_pointer`) certify the digits.
* `pre_keeps` and `after_keeps` say that the steps around the join keep the oracle data.
* `cycleOutput` and `after_output` let the component read the join's output after `after`.
* `logT_eq` and `cyclePoint_eq` say that the component's $r_3$ is the join's.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`
(the binary gathers are sources of the joined gather, `lanes.rs::Gather`),
`crates/binary-jolt-verifier/src/verifier/lanes.rs::read_cycles` (`r_3`) -/
structure BinaryHost.CycleJoin {view : BinaryView O} {drawCount : ℕ}
    {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec} (stage : CycleStage O)
    (host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec)
      bytecodeSpec) : Type 1 where
  /-- The output of the step before the join. -/
  Pre : Type
  /-- The step before the join. -/
  pre : host.Outer → (Fin view.logRecords → F128) → (Fin 5 → F128) →
    Choreo .oracle (.base O) O Unit Unit Pre preSpec
  /-- The join's statement after the step before it. -/
  statement : Pre → stage.Stmt
  /-- The step after the join. -/
  after : Pre → stage.batch.Out → Choreo .oracle (.base O) O Unit Unit host.Joined afterSpec
  /-- The join's output, read back from the router steps' output. -/
  cycleOutput : host.Joined → stage.batch.Out
  /-- The router steps are the three steps in order. -/
  join_eq : ∀ y sigma lambdas, host.join y sigma lambdas =
    (pre y sigma lambdas).bind fun u =>
      (stage.join (statement u)).bind fun out => after u out
  /-- The step before the join keeps the oracle data. -/
  pre_keeps : ∀ y sigma lambdas (data : O.Data) tr,
    ((pre y sigma lambdas).eval data tr).2.2 = data
  /-- The step after the join keeps the oracle data. -/
  after_keeps : ∀ u out (data : O.Data) tr, ((after u out).eval data tr).2.2 = data
  /-- The step after the join reports the join's output. -/
  after_output : ∀ u out (data : O.Data) tr, cycleOutput ((after u out).eval data tr).2.1 = out
  /-- The join and the component use the same trace exponent. -/
  logT_eq : stage.admitted.logT = view.logT
  /-- The component's cycle point is the join's $r_3$. -/
  cyclePoint_eq : ∀ z i,
    host.cyclePoint z i = stage.cyclePoint (cycleOutput z) (Fin.cast logT_eq.symm i)

/-- **One public draw** of a value of type `C`, as a script that outputs it. -/
def drawStep (C : Type) :
    Choreo.OracleScript Unit O C O (OracleProtocolSpec.challenge C OracleProtocolSpec.done) :=
  protocol
    input _input, oracles data
    verifier sends challenge c : C
    output c, oracles data

/-- **The messages and challenges of the segment**: the zero-check point, the outer batch, the
membership point, the gather coefficients, the router steps, the record draw and the bytecode
batch. -/
abbrev segmentSpec (logRecords drawCount : ℕ)
    (outerSpec joinSpec bytecodeSpec : OracleProtocolSpec) : OracleProtocolSpec :=
  FreeM.append (OracleProtocolSpec.challenge (Fin logRecords → F128) OracleProtocolSpec.done)
    fun _ => FreeM.append outerSpec fun _ =>
    FreeM.append (OracleProtocolSpec.challenge (Fin logRecords → F128) OracleProtocolSpec.done)
    fun _ => FreeM.append (OracleProtocolSpec.challenge (Fin 5 → F128) OracleProtocolSpec.done)
    fun _ => FreeM.append joinSpec fun _ =>
    FreeM.append (OracleProtocolSpec.challenge (Fin drawCount → F128) OracleProtocolSpec.done)
    fun _ => bytecodeSpec

section Segment

variable {view : BinaryView O} (digits : DigitPointer O view.logT) (writes : Bool)
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}

/-- The length of the record draw of a view. It does not depend on the gather draw. -/
abbrev BinaryView.recordDrawCount : ℕ :=
  view.kind.sources.length +
    (1 + ((if writes then 1 else 0) + (view.logRecords + digits.layout.mirrorDrawCount)))

/-- **The record phase** after the outer output `y`, the gather draw $(\sigma, \lambda)$ and
the join `z`: draw the record vector from the join's reduced claims, then run the bytecode batch
with the record member of that draw. The draw itself does not read the gather draw; the record
member and the languages do, through the weights at $(\rho, \sigma, \lambda)$ with $\rho$ the
endpoint of `y`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def recordPhase
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec)
    (y : host.Outer) (sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128)
    (z : host.Joined) :
    Choreo .oracle (.base O) O Unit Unit host.Output
      (FreeM.append (OracleProtocolSpec.challenge (Fin (view.recordDrawCount digits writes) → F128)
        OracleProtocolSpec.done) fun _ => bytecodeSpec) :=
  ((view.records digits writes (host.endpoint y) sigma lambdas).reduce
    (host.recordInput z)).bind fun out => host.bytecode y sigma lambdas z out.2

/-- **The gather phase** after the outer batch's output `y`: draw the membership point
$\sigma$, then the gather coefficients $\lambda$, then run the router's gather and cycle join,
then the record phase.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
def gatherPhase
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec)
    (y : host.Outer) :
    Choreo .oracle (.base O) O Unit Unit host.Output
      (FreeM.append (OracleProtocolSpec.challenge (Fin view.logRecords → F128)
        OracleProtocolSpec.done) fun _ =>
      FreeM.append (OracleProtocolSpec.challenge (Fin 5 → F128) OracleProtocolSpec.done) fun _ =>
      FreeM.append joinSpec fun _ =>
      FreeM.append (OracleProtocolSpec.challenge (Fin (view.recordDrawCount digits writes) → F128)
        OracleProtocolSpec.done) fun _ => bytecodeSpec) :=
  (drawStep (O := O) (Fin view.logRecords → F128) ()).bind fun sigma =>
    (drawStep (O := O) (Fin 5 → F128) ()).bind fun lambdas =>
      (host.join y sigma lambdas).bind fun z =>
        recordPhase digits writes host y sigma lambdas z

/-- **The binary component's segment of the verifier**, from the host statement `x`:
1. draw the zero-check point $\tau$, then run the outer batch;
2. draw the membership point $\sigma$, then the gather coefficients $\lambda$, then run the
   router's gather and cycle join (`gatherPhase`);
3. draw the record vector from the join's reduced claims (`recordPhase`);
4. run the bytecode batch with the record member of that draw.

The checks are the host's: the binary draws add none.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def segment
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec)
    (x : host.Input) :
    Choreo .oracle (.base O) O Unit Unit host.Output
      (segmentSpec view.logRecords (view.recordDrawCount digits writes)
        outerSpec joinSpec bytecodeSpec) :=
  (drawStep (O := O) (Fin view.logRecords → F128) ()).bind fun tau =>
    (host.outer x tau).bind fun y => gatherPhase digits writes host y

/-- **The host with a forwarding bytecode step.** It keeps the outer batch and the router steps
of `host`. Its bytecode step makes no check and reports what it was given: the outer output,
the gather draw, the join's output and the record draw. A later step can then read the record
member's claim from that report (`forwardedClaim`).

This is the zero-round case of an honest bytecode batch. A real batch reduces the same claim
by sumcheck rounds; it reads the same weights, those of the gather draw it receives. -/
def BinaryHost.forwarding
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec) :
    BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec
      OracleProtocolSpec.done where
  Input := host.Input
  Outer := host.Outer
  Joined := host.Joined
  Output := host.Outer × (Fin view.logRecords → F128) × (Fin 5 → F128) × host.Joined ×
    (Fin (view.recordDrawCount digits writes) → F128)
  outer := host.outer
  endpoint := host.endpoint
  values := host.values
  prior := host.prior
  join := host.join
  bitPoint := host.bitPoint
  cyclePoint := host.cyclePoint
  writePoint := host.writePoint
  recordInput := host.recordInput
  bytecode y sigma lambdas z draws := Choreo.done (y, sigma, lambdas, z, draws) (OracleMap.id _)
  outer_keeps := host.outer_keeps
  join_keeps := host.join_keeps

/-- **The record member's claim in a forwarded report**: the claim of the record reduction at
the reported gather draw, from the reported join output and record draw, is its cube sum. The
carried claims `carried` about the reported outer output and join output hold as well. -/
def BinaryHost.forwardedClaim
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec)
    (carried : host.Outer → host.Joined → O.Data → Prop) :
    (host.forwarding digits writes).Output → O.Data → Prop
  | (y, sigma, lambdas, z, draws), data =>
    (view.records digits writes (host.endpoint y) sigma lambdas).inputClaim draws
        (host.recordInput z) =
      cubeSum ((view.records digits writes (host.endpoint y) sigma lambdas).summand
        (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) draws data) ∧ carried y z data

end Segment

/-- **The soundness error of the binary component**: `binaryError` for the five binary draws,
and $m \max(d + 1, 3)/q$ for the $m$ rounds of the record member with $d$ pointer digits.

The last term is charged inside the bytecode batch. The certificate at the cycle point adds
nothing: the cycle join's own round error covers it (`configured_certifies_pointer`).
`crates/binary-jolt-verifier/src/bitz/bridge/records.rs::RecordRelation::masked_degree` -/
def binaryComponentError (logRecords digitCount : ℕ) : ℚ :=
  binaryError logRecords +
    (logRecords * max (digitCount + 1) 3 : ℚ) / Fintype.card F128

end BinaryJoltQed.Piop.Binary
