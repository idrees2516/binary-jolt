import BinaryJoltQed.Piop.Stages.M.Bridge.RegisterCert
import BinaryJoltQed.Piop.Stages.M.Bridge.SlotsCert

/-!
# M registration, then `router.slots` in prefix mode

With reserved M ranks the verifier registers the integer claims after `spartan.outer` and then
runs `router.slots` in prefix mode on the outer claims and the registered gathers
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:320-375`, `register_integer`;
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`, lines 192-223).
The prefix adds every gather under one coefficient `α`
(`crates/binary-jolt-verifier/src/stages/engine/prefix.rs:107-110`), so it checks only the sum of
the gathers, and registration outputs exactly that summed claim (`RegisterView.GatherSumHolds`).

The two stages meet at the gather polynomials: the slots stage reads the summed claim as the cube
sum of the sum of the prefix gather polynomials `G_j`, and registration states it with the
weighted claims on the virtual sources. They agree when each `G_j` sums over the word-bit cube to
its gather's weighted claim (`RegisterView.GathersSum`). For the bridge's gather polynomials
(`bridgeGather`) this holds for all committed data, because the bridge defines each virtual
source from the trace and each gather weight vanishes off the live records.

The outer claims `(ρ₁, r₁, az, bz, cz)` of `spartan.outer` pass through registration as its
arithmetic claims and enter the slots stage beside the gathers. The front's arithmetic claims do
not: the slots stage has no input claim that it passes on unchanged, so they need a stage that
keeps them beside this one.

## Main definitions

* `RegisterView.GathersSum`: each gather polynomial sums to its gather's weighted claim.
* `bridgeGather`: the bridge's prefix gather polynomials at the registered gather weights.
* `registerThenSlots`: registration, then the prefix `router.slots`.

## Main statements

* `RegisterView.gatherSumHolds_iff_holds`: the two forms of the summed gather claim agree.
* `rv64imSlotsGathers_holds`: true registered gathers give the summed claim of the prefix stage.
* `gathersSum_bridgeGather`: the bridge's gather polynomials sum to their weighted claims.
* `registerThenSlots_cert`, `registerThenSlots_errBound`: on a bridge view, the sequence is
  certified with error $m/q + 1/q + 36/q$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.M

open Interactive
open Verifier.Transcript (F128)
open Integer.Bridge (virtualClaim gatherWeight CoverageOutput BridgeView)
open scoped ENNReal

variable {O : OracleBundle} {logT : ℕ} (view : RegisterView O)

/-- **Each prefix gather polynomial sums to its gather's weighted claim**: for every registration
output `g`, committed data `d` and source `j`, the cube sum over the six word bits of
`gather g j d` is the weighted claim of the gather weight of `j` on the virtual source `j`.
`crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::GATHER_DEGREES` (line 37, the gather
polynomial over the word bits) -/
def RegisterView.GathersSum
    (gather : CoverageOutput view.logRecords view.sourceCount view.endpointCount →
      Fin view.sourceCount → O.Data → MvPolynomial (Fin 6) F128) : Prop :=
  ∀ g d j, Hosted.cubeSum (gather g j d) =
    virtualClaim (gatherWeight view.registration view.live g.membershipPoint g.coefficients j)
      (view.virtualSource j d)

/-- **The summed gather claim of registration is the gather claim of the prefix stage** at an
output and committed data where each gather polynomial sums to its gather's weighted claim. -/
theorem RegisterView.gatherSumHolds_iff_holds
    (gather : CoverageOutput view.logRecords view.sourceCount view.endpointCount →
      Fin view.sourceCount → O.Data → MvPolynomial (Fin 6) F128)
    (gather_le : ∀ g j d i, (gather g j d).degreeOf i ≤ 2)
    (g : CoverageOutput view.logRecords view.sourceCount view.endpointCount) (d : O.Data)
    (sums : ∀ j, Hosted.cubeSum (gather g j d) =
      virtualClaim (gatherWeight view.registration view.live g.membershipPoint g.coefficients j)
        (view.virtualSource j d)) :
    view.GatherSumHolds g d ↔ (rv64imSlotsGathers gather gather_le).Holds g d := by
  have total : Hosted.cubeSum (∑ j, gather g j d) = ∑ j, Hosted.cubeSum (gather g j d) := by
    simp only [Hosted.cubeSum, map_sum]
    exact Finset.sum_comm
  change _ = _ ↔ ∑ j, g.gatherValues j = Hosted.cubeSum (∑ j, gather g j d)
  rw [total]
  simp only [sums]

/-- **True registered gathers give the summed claim of the prefix stage**: when each gather
value is its weighted claim on its virtual source (`RegisterView.GathersHold`) and each such
claim is the cube sum of the source's prefix gather polynomial, the sum of the gather values is
the cube sum of the gathers' polynomial. The converse fails: with two sources, adding the same
nonzero error to both gather values keeps the sum in characteristic two. -/
theorem rv64imSlotsGathers_holds
    (gather : CoverageOutput view.logRecords view.sourceCount view.endpointCount →
      Fin view.sourceCount → O.Data → MvPolynomial (Fin 6) F128)
    (gather_le : ∀ g j d i, (gather g j d).degreeOf i ≤ 2)
    (g : CoverageOutput view.logRecords view.sourceCount view.endpointCount) (d : O.Data)
    (gathers : view.GathersHold g d)
    (pushed : ∀ j, virtualClaim
      (gatherWeight view.registration view.live g.membershipPoint g.coefficients j)
      (view.virtualSource j d) = Hosted.cubeSum (gather g j d)) :
    (rv64imSlotsGathers gather gather_le).Holds g d :=
  (view.gatherSumHolds_iff_holds gather gather_le g d fun j => (pushed j).symm).mp
    (view.gatherSumHolds_of_gathersHold d g gathers)

/-- **The bridge's prefix gather polynomials** at the gather weights of a registration output:
source `j` gets `Integer.Bridge.prefixGatherSummand` at the weights
`gatherWeight τ c` of the output's membership point `τ` and coefficients `c`.
`crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::GATHER_DEGREES`,
`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs::combine_gathers` -/
def bridgeGather (bridge : BridgeView O)
    (g : CoverageOutput bridge.logRecords bridge.sourceCount bridge.registration.endpointCount)
    (j : Fin bridge.sourceCount) (d : O.Data) : MvPolynomial (Fin 6) F128 :=
  Integer.Bridge.prefixGatherSummand bridge
    (gatherWeight bridge.registration bridge.live g.membershipPoint g.coefficients) j d

/-- Each bridge gather polynomial has degree at most two in each word bit. -/
theorem bridgeGather_le (bridge : BridgeView O) :
    ∀ g j d i, (bridgeGather bridge g j d).degreeOf i ≤ 2 :=
  fun _ j d i => Integer.Bridge.prefixGatherSummand_degreeOf_le bridge _ j d i

/-- **The bridge's gather polynomials sum to their weighted claims** for all committed data:
the bridge reads each virtual source as the pointer-weighted sum of the trace over the cycles
(`Integer.Bridge.BridgeView.virtualSource`), which is the trace at the record's cycle when the
pointer digits select one cycle, and every gather weight vanishes off the live records. -/
theorem gathersSum_bridgeGather (bridge : BridgeView O) :
    (RegisterView.ofBridge bridge).GathersSum (bridgeGather bridge) :=
  fun g d j => Integer.Bridge.cubeSum_prefixGatherSummand bridge _ j d
    (Integer.Bridge.gatherWeight_onLive bridge g.membershipPoint g.coefficients j)

/-- **M registration, then `router.slots` in prefix mode**, on a bridge view: registration reads
the endpoint values and the outer claims of `spartan.outer` (its arithmetic claims, true when the
outer values are the true lane values `N.trueValues`); the prefix stage reads the outer claims
and the registered gathers, whose summed claim is the cube sum of the bridge's gather
polynomials (`bridgeGather`). -/
def registerThenSlots (bridge : BridgeView O) (N : SlotsNative O logT) :
    Stage O (RegisterInput bridge.registration.endpointCount (SlotsPrefixInput logT Unit))
      (SlotsPrefixOutput logT
        (CoverageOutput bridge.logRecords bridge.sourceCount bridge.registration.endpointCount)
        Unit) :=
  (registerIntegerStage (.ofBridge bridge) fun a d => a.values = N.trueValues d a.ρ₁ a.r₁).seq
    (prefixRouterSlotsStage N (rv64imSlotsGathers (bridgeGather bridge) (bridgeGather_le bridge)))
    fun z => ⟨z.arithmetic.ρ₁, z.arithmetic.r₁, z.arithmetic.values, z.coverage⟩

/-- **M registration, then `router.slots` in prefix mode, is certified** on a bridge view under
the route algebra of the native data (`SlotsNative.Facts`). From true endpoints, class membership
and true outer values, every honest run accepts with true folds and the pending cycle claim; from
false input claims an accepting run ends with true output claims only through a bad challenge of
one of the two stages. -/
theorem registerThenSlots_cert (bridge : BridgeView O) (N : SlotsNative O logT) (h : N.Facts) :
    (registerThenSlots bridge N).Cert :=
  Stage.Cert.seq (registerIntegerStage_cert _ _) (prefixRouterSlotsStage_cert N h _)
    fun z d => by
      change (RegisterView.ofBridge bridge).GatherSumHolds z.coverage d ∧
          z.arithmetic.values = N.trueValues d z.arithmetic.ρ₁ z.arithmetic.r₁ ↔
        z.arithmetic.values = N.trueValues d z.arithmetic.ρ₁ z.arithmetic.r₁ ∧
          (rv64imSlotsGathers (bridgeGather bridge) (bridgeGather_le bridge)).Holds z.coverage d
      rw [(RegisterView.ofBridge bridge).gatherSumHolds_iff_holds _ (bridgeGather_le bridge)
        z.coverage d (gathersSum_bridgeGather bridge z.coverage d)]
      exact and_comm

/-- **The error of M registration, then `router.slots` in prefix mode**, is the sum of the two:
$m/q + 1/q$ for registration and $36/q$ for the prefix stage. -/
theorem registerThenSlots_errBound (bridge : BridgeView O) (N : SlotsNative O logT) :
    (registerThenSlots bridge N).errBound =
      (bridge.logRecords : ℝ≥0∞) / Fintype.card F128 + (Fintype.card F128 : ℝ≥0∞)⁻¹ +
        (36 : ℝ≥0∞) / Fintype.card F128 := by
  change (registerIntegerStage _ _).errBound + (prefixRouterSlotsStage _ _).errBound = _
  rw [registerIntegerStage_errBound, prefixRouterSlotsStage_errBound]
  rfl

end BinaryJoltQed.Piop.Stages.M
