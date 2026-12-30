import BinaryJoltQed.Piop.Stages.Configured.SlotsCert
import BinaryJoltQed.Piop.Stages.M.Bridge.Slots

/-!
# The certificate of `router.slots` in prefix mode for RV64IM

The RV64IM instance of the prefix `router.slots` (`M/Bridge/Slots.lean`) is certified by the
generic certificate `prefixRouterSlotsStage_cert` (`Configured/SlotsCert.lean`), with the error
`36 / |F|`, under the route algebra of RV64IM (`M.Rv64imSlotsRoutes`): the slot-routing identity
at the RV64IM lane routes and the multilinearity of the fold. The route weight of the RV64IM
routes is multilinear by `routeSlotWeight_mle`.

## Main definitions

* `M.rv64imSlotsTranscript`: a transcript of the stage, in transcript order.

## Main statements

* `M.Rv64imSlotsRoutes.facts`: the route algebra of RV64IM gives the facts of its native data.
* `M.rv64imPrefixRouterSlotsStage_cert`: the RV64IM stage.
* `M.eval_rv64imPrefixRouterSlots`: the verifier's checks of the stage, as formulas.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {O : OracleBundle} {logT : ℕ}

/-! ## RV64IM -/

namespace M

open Integer.Bridge (CoverageOutput)

/-- **The route algebra of RV64IM** at the layout context `ctx`, the fold and the true lane
values of the committed RV64IM table: the slot-routing identity at the RV64IM lane routes and
the multilinearity of the fold. Unproved here: it is the RV64IM form of RV64I's
`slotRoutingIdentity` and `slotFoldMultilinear`, and needs the RV64IM routed witness of the
committed table. `crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::RouterShortLane`
(lines 18-29) -/
def Rv64imSlotsRoutes (ctx : Routes.Context)
    (fold : O.Data → (Fin logT → F128) → (Fin 17 → F128) → LaneRouter → F128)
    (trueValues : O.Data → (Fin 6 → F128) → (Fin logT → F128) → SpartanOuterValues) : Prop :=
  (∀ d ρ₁ r₁ c, (rv64imSlotsNative ctx fold trueValues).SumcheckClaim ρ₁ r₁ (trueValues d ρ₁ r₁)
      c d) ∧
    ∀ d r₁ x ρ, mleAt x (fun k => fold d r₁ (bits k) ρ) = fold d r₁ x ρ

/-- **The route algebra of RV64IM gives the facts of its native data**: the route weight of the
RV64IM routes is multilinear by `routeSlotWeight_mle`. -/
theorem Rv64imSlotsRoutes.facts {ctx : Routes.Context}
    {fold : O.Data → (Fin logT → F128) → (Fin 17 → F128) → LaneRouter → F128}
    {trueValues : O.Data → (Fin 6 → F128) → (Fin logT → F128) → SpartanOuterValues}
    (h : Rv64imSlotsRoutes ctx fold trueValues) : (rv64imSlotsNative ctx fold trueValues).Facts :=
  ⟨h.1, routeSlotWeight_mle _, h.2⟩

variable {logRecords sourceCount endpointCount : ℕ}

/-- **The RV64IM `router.slots` in prefix mode is certified**, with the error `36 / |F|`, under
the route algebra of RV64IM (`Rv64imSlotsRoutes`). Its exit is `c_native` alone, and a true
output claim is the pending cycle claim `ρ = ∑_j α G_j(r_bit)` (`rv64imSlotsGathers_post_iff`).
-/
theorem rv64imPrefixRouterSlotsStage_cert (ctx : Routes.Context)
    (fold : O.Data → (Fin logT → F128) → (Fin 17 → F128) → LaneRouter → F128)
    (trueValues : O.Data → (Fin 6 → F128) → (Fin logT → F128) → SpartanOuterValues)
    (routes : Rv64imSlotsRoutes ctx fold trueValues)
    (gather : CoverageOutput logRecords sourceCount endpointCount → Fin sourceCount → O.Data →
      MvPolynomial (Fin 6) F128)
    (gather_le : ∀ g j d i, (gather g j d).degreeOf i ≤ 2) :
    (prefixRouterSlotsStage (rv64imSlotsNative ctx fold trueValues)
      (rv64imSlotsGathers gather gather_le)).Cert :=
  prefixRouterSlotsStage_cert _ routes.facts _

/-- A draw followed by a stage evaluates as that stage on the drawn value: the draw sends
nothing and checks nothing. -/
private theorem eval_drawStage_seq {In Mid Out C : Type} [SampleableType C]
    {Pre : In → O.Data → Prop} {Post : WithValue In C → O.Data → Prop} {ε : ENNReal}
    (s : Stage O Mid Out) (input : WithValue In C → Mid) (x : In) (d : O.Data) (c : C)
    (tr : OracleTranscript s.spec) :
    (((drawStage C Pre Post ε).seq s input).script x).eval d
        ((drawStage C Pre Post ε).seqTranscript s ⟨c, ⟨⟩⟩ tr) =
      (s.script (input ⟨x, c⟩)).eval d tr := by
  erw [Stage.eval_seq]
  erw [show ((drawStage C Pre Post ε).script x).eval d ⟨c, ⟨⟩⟩ = ([], ⟨x, c⟩, d) from rfl]
  exact Prod.ext (List.nil_append _) rfl

variable (N : SlotsNative O logT)
  (gather : CoverageOutput logRecords sourceCount endpointCount → Fin sourceCount → O.Data →
    MvPolynomial (Fin 6) F128)
  (gather_le : ∀ g j d i, (gather g j d).degreeOf i ≤ 2)

/-- **A transcript of the prefix `router.slots` with the M gathers**, in transcript order: the
lane pair $c$, the coefficients $(\beta, \alpha)$, the head rounds, the exit message
$c_{\mathrm{native}}$, the tail rounds and the sent folds. -/
def rv64imSlotsTranscript (c coeffs : Fin 2 → F128)
    (head : OracleTranscript
      (slotsPrefixBatch N (rv64imSlotsGathers gather gather_le)).headSpec)
    (ex : F128 × Unit)
    (tail : OracleTranscript
      (slotsPrefixBatch N (rv64imSlotsGathers gather gather_le)).tailSpec)
    (folds : RouterSlotsFolds) :
    OracleTranscript (prefixRouterSlotsStage N (rv64imSlotsGathers gather gather_le)).spec :=
  (slotsPrefixDraw N
      fun y d => (rv64imSlotsGathers gather gather_le).Holds y.gathers d).seqTranscript
    (input := id) (slotsPrefixBatch N (rv64imSlotsGathers gather gather_le)).stage
    ⟨c, ⟨⟩⟩ ((slotsPrefixBatch _ _).transcript coeffs head ex tail folds)

/-- **The verifier's checks of `router.slots` in prefix mode with the M gathers**, in transcript
order. On the lane pair $c$, the coefficients $(\beta, \alpha)$, the head rounds, the exit message
$c_{\mathrm{native}}$, the tail rounds and the sent folds $f_\rho$, the verifier makes the round
checks of the six head rounds decoded from
$\beta\,(c_A\,az + c_B\,bz + cz + \theta^4\,\mathrm{eq}(\rho_1, 1)) + \alpha \sum_j g_j$,
with $g_j$ the registered gather values, which give the head point $r_h$ and value
$v_{\mathrm{head}}$; then those of the eleven tail rounds decoded from $c_{\mathrm{native}}$,
which give $r_t$ and $v'$; then the terminal check $v' = \beta \sum_\rho W_\rho(x)\,f_\rho$ at
the slot point $x = (r_h, r_t)$, with $W$ the route weight of the native data `N` (for RV64IM,
of `rv64imSlotsNative`). The exit message adds no check.
It outputs the input claims, $x$, the folds, $\alpha$ and the residual
$v_{\mathrm{head}} - c_{\mathrm{native}}$.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` (lines 192-223)
and `crates/binary-jolt-verifier/src/sumcheck/stream.rs:93-120` -/
theorem eval_rv64imPrefixRouterSlots
    (y : SlotsPrefixInput logT (CoverageOutput logRecords sourceCount endpointCount))
    (d : O.Data) (c coeffs : Fin 2 → F128)
    (head : OracleTranscript
      (slotsPrefixBatch N (rv64imSlotsGathers gather gather_le)).headSpec)
    (ex : F128 × Unit)
    (tail : OracleTranscript
      (slotsPrefixBatch N (rv64imSlotsGathers gather gather_le)).tailSpec)
    (folds : RouterSlotsFolds) :
    ((prefixRouterSlotsStage N (rv64imSlotsGathers gather gather_le)).script y).eval d
        (rv64imSlotsTranscript N gather gather_le c coeffs head ex tail folds) =
      let B := slotsPrefixBatch N
        (rv64imSlotsGathers gather gather_le)
      let claim := coeffs 0 * (c 0 * y.values.az + c 1 * y.values.bz + y.values.cz +
        Encoding.theta ^ 4 * eq y.ρ₁ (bits (1 : Fin (2 ^ 6)))) +
          coeffs 1 * ∑ j, y.gathers.gatherValues j
      let hr := decodeRounds (Finset.univ.sup B.headDeg) (degreeLeft B.headDeg) B.exit claim head
      let rh := Sumcheck.sumcheckChallenges F128 (Finset.univ.sup B.headDeg) B.exit hr
      let vHead := Sumcheck.sumcheckTarget F128 (Finset.univ.sup B.headDeg) B.exit claim hr
      let tr := decodeRounds (Finset.univ.sup B.tailDeg) (degreeLeft B.tailDeg) B.tail ex.1 tail
      let rt := Sumcheck.sumcheckChallenges F128 (Finset.univ.sup B.tailDeg) B.tail tr
      let v' := Sumcheck.sumcheckTarget F128 (Finset.univ.sup B.tailDeg) B.tail ex.1 tr
      (roundChecks (Finset.univ.sup B.headDeg) B.exit claim hr ++
          (roundChecks (Finset.univ.sup B.tailDeg) B.tail ex.1 tr ++
            [⟨"terminal", decide (v' = coeffs 0 * ∑ ρ,
              N.weight y.ρ₁ c (Fin.append rh rt) ρ * folds.get ρ)⟩]),
        ⟨y, Fin.append rh rt, folds, coeffs 1, ex.2, vHead - ex.1⟩, d) := by
  refine (eval_drawStage_seq (slotsPrefixBatch _ _).stage id y d c
    ((slotsPrefixBatch _ _).transcript coeffs head ex tail folds)).trans ?_
  exact PrefixBatch.eval_prefixBatch (slotsPrefixBatch _ _) ⟨y, c⟩ d coeffs head ex tail folds

end M

end BinaryJoltQed.Piop.Stages
