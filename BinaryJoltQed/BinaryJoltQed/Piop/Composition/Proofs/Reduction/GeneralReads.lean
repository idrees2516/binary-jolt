import BinaryJoltQed.Piop.Memory.Read.Proofs.General
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.ReadSupport
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.EpochReadChecked

/-!
# Security of the memory read batch over named port families

The epoch-1 memory read batch reads only the two bits of each plan entry. Its completeness and
soundness proofs already hold for every plan. So the batch at `portReadPlan reads ids` is
complete and sound for any families, with the same proofs. For the Zicclsm families the plan is
today's plan `Composition.Epoch1.readPlan`.

## Main statements

* `zicclsm_readPlan`, `portReadPlan_zicclsm`: the Zicclsm plan is today's plan.
* `portRead_honest`, `portRead_checked`: completeness and soundness at any plan.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read.General

open Interactive Interaction OracleComp
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Ports (PortId)
open BinaryJoltQed.Piop.Reduce.Ports (PortGeometry)
open BinaryJoltQed.Piop.Memory.Read.Epoch1 (ReadFamily crossingFamily targetPresent)
open Router.Slots (Checked)

/-- **The plan of the Zicclsm families is today's plan**, for any read bits that agree with
today's on the straddle families.

Read `reads` as the bits each family gives the batch. The premise fixes them on the two
straddle families only. -/
theorem portReadPlan_zicclsm (geometry : PortGeometry) (reads : PortId → ReadFamily)
    (straddle : ∀ family, reads (PortId.ofStraddle family) = crossingFamily (family == .store)) :
    portReadPlan reads (zicclsmIds geometry) = Composition.Epoch1.readPlan geometry := by
  unfold portReadPlan zicclsmIds Composition.Epoch1.readPlan
  rw [List.map_map]
  exact List.map_congr_left fun family _ => straddle family

/-- **The plan of `zicclsmReads` on the Zicclsm families is today's plan.**

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle` -/
theorem zicclsm_readPlan (geometry : PortGeometry) :
    portReadPlan zicclsmReads (zicclsmIds geometry) = Composition.Epoch1.readPlan geometry := by
  exact portReadPlan_zicclsm geometry zicclsmReads fun family => by cases family <;> rfl

variable (config : ReadConfig) (oracle : OracleBundle) (bitsOf : oracle.Data → ReadBits config)
  (reads : PortId → ReadFamily) (ids : List PortId)
  (hooks : PortHooks config oracle (portReadPlan reads ids).toPortPlan)
  (input : ReadInput config) (target : Option F128) (data : oracle.Data)

/-- **Completeness of the memory read batch at the plan of any families.** On a true configured
input with the bridge target present exactly when needed, every honest run accepts. It keeps the
oracle data and the bit point `p`, and its output is true. The rounds bind the new cycle point
`r₄`.

The premise `present` is the presence check on $c_{\rm mem}$. The premise `valid` is the
configured input relation with $c_{\rm mem}$ as the memory claim.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory` -/
theorem portRead_honest
    (present : targetPresent (portReadPlan reads ids).toPortPlan target = true)
    (valid : ConfiguredInputHolds config bitsOf hooks input (fun _ => target.getD 0) data) :
    ∀ o ∈ support
        ((portReadProtocol config oracle bitsOf reads ids hooks (input, target)).jointRunAux
          () data true),
      o.2.2 = some o.2.1.1 ∧ o.2.1.1.2 = data ∧
      (ConfiguredOutput.native (portReadPlan reads ids).toPortPlan o.2.1.1.1).p = input.p ∧
      (o.2.1.1.1, data) ∈
        configuredOutputLanguage config oracle bitsOf
          (portReadPlan reads ids).toPortPlan hooks := by
  exact Composition.Epoch1.ReadSupport.read_honest config oracle bitsOf (portReadPlan reads ids)
    hooks input target data present valid

/-- **Soundness of the memory read batch at the plan of any families**, with the round errors
of the configured batch at that plan.

Read `Checked s d state post err` as: if `state` fails at data `d`, the verifier accepts `s`
with output satisfying `post` with error at most `err` at each challenge. The predicate `P`
is any property of the cycle point that the rounds carry, as `carry` states.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory` -/
theorem portRead_checked {P : List F128 → Prop} (carry : CarriesThroughRounds P) :
    Checked (portReadProtocol config oracle bitsOf reads ids hooks (input, target)) data
      (((Composition.Epoch1.EpochReadChecked.configuredClaims config input target
          (portReadPlan reads ids).toPortPlan, data) ∈
        configuredInputLanguage config oracle bitsOf (portReadPlan reads ids).toPortPlan hooks) ∧
        P [])
      (fun u e => e = data ∧
        (u, data) ∈
          configuredOutputLanguage config oracle bitsOf (portReadPlan reads ids).toPortPlan hooks ∧
        P (List.ofFn (Fin.append
          (ConfiguredOutput.native (portReadPlan reads ids).toPortPlan u).aRam
          (ConfiguredOutput.native (portReadPlan reads ids).toPortPlan u).r₄)))
      (configuredRoundError (portReadPlan reads ids).toPortPlan config.logKRam config.logT) := by
  exact Composition.Epoch1.EpochReadChecked.checked_read config oracle bitsOf
    (portReadPlan reads ids) hooks input target data carry

end BinaryJoltQed.Piop.Memory.Read.General
