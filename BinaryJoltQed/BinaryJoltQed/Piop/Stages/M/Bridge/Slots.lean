import BinaryJoltQed.Piop.Integer.Bridge.Defs.Gather
import BinaryJoltQed.Piop.Stages.Configured.Slots
import BinaryJoltQed.Piop.Stages.M.Bridge.Register

/-!
# `router.slots` in prefix mode for RV64IM

When the bridge has registered gathers, Rust runs `router.slots` in prefix mode
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::mode`, lines 90-98), the
stage `prefixRouterSlotsStage` of `Configured/Slots.lean`. This file gives its RV64IM instance
(`rv64imSlotsNative`, `rv64imSlotsGathers`): the lane route tensor of the RV64IM configuration
(`rv64imRouteTensors`), whose Variant router has `ADVICE` at selector 44 and `SUCCESS` at 45, and
the M gathers: one per source of the registration, with `ExitShape { memory := false,
increments := 0 }`, so the exit is the one field `c_native`
(`crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::SlotsShape::exit`, lines 107-114, and
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::ExitShape::width`, lines 20-26).
Its output gives `router.cycles` the pending cycle claim `(r_bit, α, ρ)` (`rv64imPending`).

## Main definitions

* `rv64imConfiguration`, `rv64imRouteTensors`: the RV64IM configuration and its lane routes.
* `rv64imSlotsNative`, `rv64imSlotsGathers`, `rv64imPending`: the RV64IM instance.

## Main statements

* `rv64imConfiguration_advice`, `rv64imConfiguration_success`: `ADVICE` is variant 44 and
  `SUCCESS` variant 45 of RV64IM.
* `M.rv64imSlotsGathers_post_iff`: the output claim on the residual is the pending cycle claim.

## Implementation notes

* **No reserved M rank.** With an empty M table there is no gather, Rust runs the ordinary batch
  (`Mode::Ordinary`, `crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs:91-92`), and
  the prefix stage does not run.
* **The gathers are one summed claim.** M registration outputs exactly the summed claim that the
  prefix stage checks (`RegisterView.GatherSumHolds`), which true gathers
  (`RegisterView.GathersHold`) give but which does not give them back.
* **The residual.** For RV64IM the trace share of the residual is the residual itself
  (`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`, lines
  127-141, with no memory field and no increment), and the pending claim carries `α` once per
  source (`crates/binary-jolt-verifier/src/verifier/lanes.rs:86-92`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.Tables (LaneRouter RouteTensor)
open BinaryJoltQed.Verifier.Transcript (F128)

/-- **The RV64IM configuration**: RV64I with M and no other extension (mask 1). -/
def rv64imConfiguration : Bytecode.Configuration :=
  { Bytecode.Configuration.rv64i with m := true }

/-- **`ADVICE` is variant 44 of RV64IM**, the selector of its Variant router. -/
theorem rv64imConfiguration_advice : rv64imConfiguration.variants[44]? = some .ADVICE := by
  decide

/-- **`SUCCESS` is variant 45 of RV64IM**, one above its place 44 in RV64I. -/
theorem rv64imConfiguration_success : rv64imConfiguration.variants[45]? = some .SUCCESS := by
  decide

/-- **The RV64IM lane route tensor** at the layout context `ctx`.
`crates/binary-jolt-verifier/src/preprocessing.rs::route_tensors` (lines 371-378) -/
abbrev rv64imRouteTensors (ctx : Routes.Context) : RouteTensor :=
  configuredRoute rv64imConfiguration ctx

variable {O : OracleBundle} {logT : ℕ}

/-! ## The RV64IM instance -/

namespace M

open Integer.Bridge (CoverageOutput PendingCycleClaim)

/-- **The native data of RV64IM** at the layout context `ctx`: the RV64IM lane routes, with the
fold and the true lane values of the committed RV64IM table. -/
def rv64imSlotsNative (ctx : Routes.Context)
    (fold : O.Data → (Fin logT → F128) → (Fin 17 → F128) → LaneRouter → F128)
    (trueValues : O.Data → (Fin 6 → F128) → (Fin logT → F128) → SpartanOuterValues) :
    SlotsNative O logT :=
  ⟨routeSlotWeight (rv64imRouteTensors ctx), fold, trueValues⟩

variable {logRecords sourceCount endpointCount : ℕ}

/-- **The M gathers**: one per registered source, with the gather values of the registration
(`Registered.coverage`), the prefix gather polynomials `G_j` (for the bridge,
`Integer.Bridge.prefixGatherSummand` at the gather weights of the registration), and no exit
field after `c_native`. The output claim is the pending cycle claim: the residual is
`∑_j α G_j(r_bit)`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:206-208` (the gathers of the
registration), `crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::SlotsShape::exit`
(lines 107-114) -/
def rv64imSlotsGathers
    (gather : CoverageOutput logRecords sourceCount endpointCount → Fin sourceCount → O.Data →
      MvPolynomial (Fin 6) F128)
    (gather_le : ∀ g j d i, (gather g j d).degreeOf i ≤ 2) :
    SlotsGathers O (CoverageOutput logRecords sourceCount endpointCount) where
  claim g := ∑ j, g.gatherValues j
  poly g d := ∑ j, gather g j d
  degree_le g d i := (MvPolynomial.degreeOf_sum_le i _ _).trans
    (Finset.sup_le fun j _ => gather_le g j d i)
  Extra := Unit
  honestExtra _ _ _ _ := ()
  Post g rh α _ ρ d := ρ = α * MvPolynomial.eval rh (∑ j, gather g j d)
  post_honest _ _ _ _ _ := rfl
  residual_of_post _ _ _ _ _ _ h := h

/-- **The pending cycle claim** that the prefix leaves for `router.cycles`: the word-bit point,
the coefficient `α` for every source and the residual.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::new` (lines 80-106) -/
def rv64imPending {Γ : Type} (y : SlotsPrefixOutput logT Γ Unit) : PendingCycleClaim sourceCount :=
  ⟨y.bitPoint, fun _ => y.alpha, y.residual⟩

/-- **The RV64IM output claim on the residual is the pending cycle claim**: the residual is
`∑_j α_j G_j(r_bit)` at the pending claim's point and coefficients. -/
theorem rv64imSlotsGathers_post_iff
    (gather : CoverageOutput logRecords sourceCount endpointCount → Fin sourceCount → O.Data →
      MvPolynomial (Fin 6) F128)
    (gather_le : ∀ g j d i, (gather g j d).degreeOf i ≤ 2)
    (y : SlotsPrefixOutput logT (CoverageOutput logRecords sourceCount endpointCount) Unit)
    (d : O.Data) :
    (rv64imSlotsGathers gather gather_le).Post y.input.gathers y.bitPoint y.alpha y.extra
        y.residual d ↔
      let p := rv64imPending (sourceCount := sourceCount) y
      p.residual = ∑ j, p.alphas j * MvPolynomial.eval p.bitPoint (gather y.input.gathers j d) := by
  simp only [rv64imSlotsGathers, rv64imPending, map_sum, Finset.mul_sum]

end M

end BinaryJoltQed.Piop.Stages