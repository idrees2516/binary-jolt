import BinaryJoltQed.Piop.Memory.Read.Proofs.Pair.Terminal
import BinaryJoltQed.Piop.Memory.Read.Proofs.Report

/-!
# The opening report of the pair batch

After the last round the prover of the pair batch sends eleven values and the port endpoint
values. The verifier checks one final equation. The output language requires every reported
value to be honest, so the check adds no soundness error. The report is that of the batch
without pair reads, with four more values: the tag and the three reflected selectors.

## Main definitions

* `pairReport`: the steps of the pair batch after the last Sum-check round.

## Main statements

* `values_with_registersVal_iff`: a value record with a replaced register value, field by
  field.
* `configuredOutputOf_mem_iff`: the configured output claims are `PortOutputHolds` when the
  protection coefficient is the drawn one.
* `pairReport_certificate`: the report carries the final claim of the rounds to the true output
  claims of the pair batch, with error zero.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open scoped Interactive.Choreo.ProtocolNotation ENNReal
open Interactive Interaction PFunctor FreeM Sumcheck
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

attribute [local instance] pairValuesUniformChallenges

/-- **The pair batch after the last Sum-check round.** The prover sends `rs1Ra`, `rs2Ra`, `rdWa`
and `registersVal` over the register state with pair writes, then the tag and the three
reflected selectors (`pairTrueValues`), then `ramRa`, `ramVal`, `ramFinal` and the port endpoint
values. The verifier checks that the claim of the rounds is `terminalClaim` plus $\beta_M$ times
`portRamClaim` plus $\beta_R$ times `pairRegisterClaim`. These are the last steps of
`pairPortProtocol`, word for word.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
def pairReport (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) {plan : PortPlan}
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (claims : ReadInput config) (τ : Fin config.logKRam → F128) (γ : PairCoefficients)
    (draws : PortDraws config.logKRam plan) (β : Fin 3 → F128) :
    Choreo.OracleScript (F128 × (Fin 3 → F128) × RoundPoints config) (MemberTables oracle)
      (PairReadOutput config plan) oracle (pairReadValuesProtocolSpec plan) Unit Unit :=
  protocol
    input result, oracles tables
    prover sends rs1Ra : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) claims.p
      (protectionCoefficient plan draws.2) (pointAddress (result.2.2 0))
      (pointCycle (result.2.2 0))).rs1Ra
    prover sends rs2Ra : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) claims.p
      (protectionCoefficient plan draws.2) (pointAddress (result.2.2 0))
      (pointCycle (result.2.2 0))).rs2Ra
    prover sends rdWa : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) claims.p
      (protectionCoefficient plan draws.2) (pointAddress (result.2.2 0))
      (pointCycle (result.2.2 0))).rdWa
    prover sends registersVal : F128 :=
      stateRegistersValue (pairRegisterState config (bitsOf (tables 0)) (reads.high (tables 0)))
        claims.p (pointAddress (result.2.2 0)) (pointCycle (result.2.2 0))
    prover sends tag : F128 :=
      (pairTrueValues config (bitsOf (tables 0)) (reads.tag (tables 0))
        (pointAddress (result.2.2 0)) (pointCycle (result.2.2 0))).tag
    prover sends rs1Reflected : F128 :=
      (pairTrueValues config (bitsOf (tables 0)) (reads.tag (tables 0))
        (pointAddress (result.2.2 0)) (pointCycle (result.2.2 0))).rs1Reflected
    prover sends rs2Reflected : F128 :=
      (pairTrueValues config (bitsOf (tables 0)) (reads.tag (tables 0))
        (pointAddress (result.2.2 0)) (pointCycle (result.2.2 0))).rs2Reflected
    prover sends rdReflected : F128 :=
      (pairTrueValues config (bitsOf (tables 0)) (reads.tag (tables 0))
        (pointAddress (result.2.2 0)) (pointCycle (result.2.2 0))).rdReflected
    prover sends ramRa : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) claims.p
      (protectionCoefficient plan draws.2) (pointAddress (result.2.2 0))
      (pointCycle (result.2.2 0))).ramRa
    prover sends ramVal : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) claims.p
      (protectionCoefficient plan draws.2) (pointAddress (result.2.2 0))
      (pointCycle (result.2.2 0))).ramVal
    prover sends ramFinal : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) claims.p
      (protectionCoefficient plan draws.2) (pointAddress (result.2.2 0))
      (pointCycle (result.2.2 0))).ramFinal
    run endpoints, oracles final : oracle ← fun _ =>
      sendValues oracle (endpointCount plan) (fun current =>
        portEndpoints config hooks current claims.p draws
          (pointAddress (result.2.2 0)) (pointCycle (result.2.2 0))) ()
      using (OracleMap.component _ 0).comp tables
    verifier checks "memory read" : result.1 =
      terminalClaim config claims.p claims.r₃ τ γ.1 β (pointAddress (result.2.2 0))
          (pointCycle (result.2.2 0)) ⟨rs1Ra, rs2Ra, rdWa, registersVal, ramRa, ramVal, ramFinal⟩ +
        β 1 * portRamClaim config claims.r₃ draws (pointAddress (result.2.2 0))
          (pointCycle (result.2.2 0)) ramVal endpoints +
        β 0 * pairRegisterClaim claims.r₃ γ.2 (pointAddress (result.2.2 0))
          (pointCycle (result.2.2 0)) registersVal
          ⟨tag, rs1Reflected, rs2Reflected, rdReflected⟩
    output ((⟨claims.p, pointAddress (result.2.2 0), pointCycle (result.2.2 0),
        protectionCoefficient plan draws.2,
        ⟨rs1Ra, rs2Ra, rdWa, registersVal, ramRa, ramVal, ramFinal⟩⟩,
        ⟨draws, endpoints⟩,
        ⟨tag, rs1Reflected, rs2Reflected, rdReflected⟩) : PairReadOutput config plan),
      oracles final

/-- The eleven successive message equalities are equality of the two value records. -/
private theorem pairReport_eq (P : Prop)
    (a b c d t x y z e f g a' b' c' d' t' x' y' z' e' f' g' : F128) :
    (((((((((((P ∧ a = a') ∧ b = b') ∧ c = c') ∧ d = d') ∧ t = t') ∧ x = x') ∧ y = y') ∧
      z = z') ∧ e = e') ∧ f = f') ∧ g = g') ↔
    (P ∧ (⟨a, b, c, d, e, f, g⟩ : ReadValues) = ⟨a', b', c', d', e', f', g'⟩) ∧
      (⟨t, x, y, z⟩ : PairReadValues) = ⟨t', x', y', z'⟩ := by
  simp only [Stages.Memory.Read.Values.mk.injEq, PairReadValues.mk.injEq]
  tauto

/-- **A value record equals `v` with its register value replaced by `registersVal` exactly when
two facts hold.** Putting back the register value of `v` gives `v`. The record's own register
value is `registersVal`. -/
theorem values_with_registersVal_iff (actual v : ReadValues) (registersVal : F128) :
    actual = { v with registersVal := registersVal } ↔
      { actual with registersVal := v.registersVal } = v ∧
        actual.registersVal = registersVal := by
  cases actual
  cases v
  simp only [Stages.Memory.Read.Values.mk.injEq]
  tauto

/-- **The configured output claims are `PortOutputHolds`** when the statement's protection
coefficient is the drawn one (premise `protection`). For a nonempty plan the two are the same
by definition. For the empty plan the extra parts of `PortOutputHolds` hold trivially: there
are no port reads, no comparisons and no endpoint values. -/
theorem configuredOutputOf_mem_iff (config : ReadConfig) {oracle : OracleBundle}
    (bitsOf : oracle.Data → ReadBits config) {plan : PortPlan}
    (hooks : PortHooks config oracle plan) (statement : ReadOutput config)
    (port : PortOutput config plan) (data : oracle.Data)
    (protection : statement.γp = protectionCoefficient plan port.draws.2) :
    (configuredOutputOf plan statement port, data) ∈
        configuredOutputLanguage config oracle bitsOf plan hooks ↔
      PortOutputHolds config bitsOf hooks statement port data := by
  cases plan with
  | cons family rest => exact Iff.rfl
  | nil =>
    refine ⟨fun h => ⟨fun _ accessor => accessor.elim0, h, protection, trivial,
      funext fun endpoint => endpoint.elim0⟩, fun h => h.values⟩

/-- **The report of the pair batch carries the final claim of the rounds to the true output
claims, with error zero.** Before the report the claim of the rounds holds at the round point,
the port reads are disjoint and the comparison targets are honest. After it the output claims
hold (`pairOutputLanguage`). The side condition `M` moves from the fixed challenges to the round
point $(a_{\rm ram}, r_4)$, which is the same list.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
theorem pairReport_certificate (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) {plan : PortPlan}
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (claims : ReadInput config) (τ : Fin config.logKRam → F128) (γ : PairCoefficients)
    (draws : PortDraws config.logKRam plan) (β : Fin 3 → F128)
    (result : F128 × (Fin 3 → F128) × RoundPoints config) (data : oracle.Data)
    (M : List F128 → Prop) :
    Certificate (pairReport config oracle bitsOf hooks reads claims τ γ draws β result)
      (fun _ => data) data
      (((result.1, (β, fun _ => result.2.2 0)), fun _ => data) ∈
          (Summand.sumOf (pairMembers config oracle bitsOf hooks reads claims.p claims.r₃ τ γ
            draws)).language ![0, 1] 0 ∧
        (PortReadsDisjoint config hooks (bitsOf data) data ∧
          ComparisonsHonest hooks data claims.p _ draws.1) ∧ M (result.2.2 0).val)
      (fun y => (y, data) ∈ pairOutputLanguage config oracle bitsOf plan hooks reads ∧
        M (List.ofFn (Fin.append y.1.aRam y.1.r₄))) (fun _ => 0) := by
  let _ := messagesUniformChallenges (endpointCount plan)
  let _ : Choreo.HasUniformChallenges
      (FreeM.append (messagesProtocolSpec (endpointCount plan)) fun _ => OracleProtocolSpec.done) :=
    @Choreo.HasUniformChallenges.append _ _ (messagesUniformChallenges (endpointCount plan))
      fun _ => Choreo.HasUniformChallenges.done
  let aRam := pointAddress (config := config) (result.2.2 0)
  let r₄ := pointCycle (config := config) (result.2.2 0)
  let γp := protectionCoefficient plan draws.2
  let values := portTrueValues config hooks (bitsOf data) data claims.p γp aRam r₄
  let pairVal := stateRegistersValue (pairRegisterState config (bitsOf data) (reads.high data))
    claims.p aRam r₄
  let v : ReadValues := { values with registersVal := pairVal }
  let w := pairTrueValues config (bitsOf data) (reads.tag data) aRam r₄
  let ports := fun d => portEndpoints config hooks d claims.p draws aRam r₄
  refine Certificate.send values.rs1Ra rfl fun a => Certificate.send values.rs2Ra rfl fun b =>
    Certificate.send values.rdWa rfl fun c => Certificate.send pairVal rfl fun d =>
    Certificate.send w.tag rfl fun t => Certificate.send w.rs1Reflected rfl fun x =>
    Certificate.send w.rs2Reflected rfl fun x' => Certificate.send w.rdReflected rfl fun x'' =>
    Certificate.send values.ramRa rfl fun e => Certificate.send values.ramVal rfl fun f =>
    Certificate.send values.ramFinal rfl fun g => ?_
  refine Certificate.bind_zero (Certificate.mapped _
    (sendValues_certificate oracle data (endpointCount plan) ports _)) ?_
  intro endpoints
  refine Certificate.finish rfl ?_
  have terminal := pairBatch_terminal_iff config oracle bitsOf hooks reads data claims.p claims.r₃
    τ γ draws β result.1 (result.2.2 0)
  dsimp only at terminal
  rw [pairReport_eq, terminal]
  let actual : ReadValues := ⟨a, b, c, d, e, f, g⟩
  let actualPair : PairReadValues := ⟨t, x, x', x''⟩
  let total := fun (u : ReadValues) (u' : PairReadValues) es =>
    terminalClaim config claims.p claims.r₃ τ γ.1 β aRam r₄ u +
      β 1 * portRamClaim config claims.r₃ draws aRam r₄ u.ramVal es +
      β 0 * pairRegisterClaim claims.r₃ γ.2 aRam r₄ u.registersVal u'
  change ((((total v w (ports data) = result.1 ∧
      (PortReadsDisjoint config hooks (bitsOf data) data ∧
        ComparisonsHonest hooks data claims.p _ draws.1) ∧ M (result.2.2 0).val) ∧
      actual = v) ∧ actualPair = w) ∧ endpoints = ports data) ↔
    (∀ check ∈ [(⟨"memory read", decide (result.1 = total actual actualPair endpoints)⟩ :
        Choreo.VerifierCheck)], check.holds = true) ∧
    ((configuredOutputOf plan ((⟨claims.p, aRam, r₄, γp, actual⟩ : ReadOutput config).withRegistersVal
          (stateRegistersValue (Tables.regVal config.widths (readFieldTable (bitsOf data))
            config.pub) claims.p aRam r₄)) ⟨draws, endpoints⟩, data) ∈
        configuredOutputLanguage config oracle bitsOf plan hooks ∧
      actual.registersVal = pairVal ∧ actualPair = w) ∧ M (List.ofFn (Fin.append aRam r₄))
  rw [readCheck_iff, report_point, configuredOutputOf_mem_iff config bitsOf hooks _ _ data rfl]
  constructor
  · rintro ⟨⟨⟨⟨hs, ⟨ha, ht⟩, hm⟩, hv⟩, hw⟩, he⟩
    have split := (values_with_registersVal_iff actual values pairVal).mp hv
    refine ⟨?_, ⟨⟨ha, split.1, rfl, ht, he⟩, split.2, hw⟩, hm⟩
    rw [hv, hw, he]
    exact hs.symm
  · rintro ⟨hs, ⟨out, hr, hw⟩, hm⟩
    have hv : actual = v := (values_with_registersVal_iff actual values pairVal).mpr ⟨out.values, hr⟩
    have he : endpoints = ports data := out.endpoints
    refine ⟨⟨⟨⟨?_, ⟨out.activeReads, out.targets⟩, hm⟩, hv⟩, hw⟩, he⟩
    rw [hv, hw, he] at hs
    exact hs.symm

end BinaryJoltQed.Piop.Memory.Read
