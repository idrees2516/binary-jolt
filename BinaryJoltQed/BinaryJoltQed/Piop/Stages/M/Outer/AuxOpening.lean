import BinaryJoltQed.Piop.Stages.M.Outer.AuxHost

/-!
# The auxiliary opening

After the trace opening the verifier opens the auxiliary payload on its own WHIR schedule
(`crates/binary-jolt-verifier/src/verifier/openings.rs:276-298`, which calls
`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::open_stream`, lines 273-286). The opening
proves the claim that the auxiliary member of `spartan.outer` left (`AuxOpeningClaim`): at the
member's point `q`, the 128 partials `P_b` are `Ã(b, q_7, …, q_{n-1})`. With a one-level exponent
schedule there is no pending claim and Rust opens nothing (`openings.rs:203`); the stage is then
empty.

As for the trace commitment (`Openings.lean`), an ideal oracle stands for the opening: the
committed payload, read through its interface (`ExponentSchedule.payloadInterface`), whose query
at a full payload point answers the payload's multilinear extension there. The verifier queries
it at the 128 points `(b, q_7, …, q_{n-1})` and checks each answer against `P_b`. WHIR's opening
soundness stays outside this model. In the RV64IM verifier the payload is the second component
of the front's committed data, `ctx.front.extended`, and the access is `OracleMap.snd`.

## Main definitions

* `AuxClaimOracle`: the access to the committed payload inside the committed data.
* `auxQueryPoint`: the query point of partial `b`.
* `AuxOpeningHolds`: the pending claim holds of the committed payload.
* `auxOpeningStage`, `auxOpeningOStage`: the check of the partials against the oracle, skipped
  in the script with one level.
* `Rv64imContext.auxOpeningOStage`: the stage on the front's committed data.

## Main statements

* `auxPartial_eq_answer`: an honest partial is the oracle's answer at its query point.
* `eval_auxOpeningScript`, `eval_auxOpening`: the verifier's one check, made with two levels or
  more.
* `auxOpeningStage_cert`, `auxOpeningOStage_cert`: the opening is certified with error zero.
* `auxOpeningHolds_iff_post`: the opening's input claim is the output claim of the auxiliary
  member.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive OracleComp
open BinaryJoltQed.Piop.Integer
open Verifier.Transcript (F128)
open scoped ENNReal

variable {logBits : ℕ} (levels : ExponentSchedule logBits) {O : OracleBundle}

/-- **The access to the auxiliary payload** inside the committed data `O`: the map that answers
the payload's queries from `O`. For the front's data, the payload beside the trace, it is
`OracleMap.snd`. -/
abbrev AuxClaimOracle (O : OracleBundle) : Type :=
  OracleMap O (OracleBundle.of levels.Payload levels.payloadInterface)

/-- **The query point of partial `b`** at the member's point `q`: the bits of `b` on the low seven
coordinates and `q` above, as a point of the payload's `n` coordinates. -/
def auxQueryPoint (h : levels.nonterminalCount ≠ 0) (q : Fin (auxRounds levels) → F128)
    (b : Fin (2 ^ 7)) : Fin levels.payloadVariables → F128 :=
  fun i => auxPartialPoint q b (Fin.cast (auxRounds_of_ne levels h).symm i)

/-- **An honest partial is the oracle's answer** at its query point. -/
theorem auxPartial_eq_answer (h : levels.nonterminalCount ≠ 0) (payload : levels.Payload)
    (q : Fin (auxRounds levels) → F128) (b : Fin (2 ^ 7)) :
    auxPartial levels payload q b =
      levels.payloadInterface.answer payload (.inr (auxQueryPoint levels h q b)) := by
  unfold auxPartial
  rw [dite_eq_left (auxRounds_of_ne levels h)]
  rfl

/-- **The pending auxiliary claim holds** of the committed payload: the partials of the member
are the honest ones at its point. -/
def AuxOpeningHolds (aux : AuxClaimOracle levels O) (c : AuxOpeningClaim levels) (d : O.Data) :
    Prop :=
  ∀ m, c.partials m = auxPartial levels (aux.f d) c.point

/-- **The verifier's queries and check**, at any number of queries: it runs the queries `f i`,
which check nothing, and checks `P` of their answers. -/
theorem eval_ofFn_bind_check {c : Choreo.OracleScope} (d : c.bundle.Data) (n : ℕ)
    (f : Fin n → Choreo.VerifierComp c F128) (answers : Fin n → F128)
    (hf : ∀ i, (f i).eval d = ([], answers i)) (name : String) (P : (Fin n → F128) → Bool) :
    (Choreo.VerifierComp.ofFn n (β := fun _ => F128) f >>= fun answers =>
        Choreo.VerifierComp.check name (P answers) >>= fun _ => pure ()).eval d =
      ([⟨name, P answers⟩], ()) := by
  have values : (fun i => ((f i).eval d).2) = answers := funext fun i => by rw [hf]
  rw [Choreo.VerifierComp.eval_monadBind,
    Choreo.VerifierComp.eval_ofFn_of_checks_eq_nil d n f fun i => by rw [hf], values]
  simp only [Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_check,
    Choreo.VerifierComp.eval_monadPure, List.nil_append, List.append_nil]

/-- **The verifier's computation of the auxiliary opening**, with two levels or more: it queries
the payload at the 128 query points and checks every answer against the claimed partial. -/
@[irreducible] def auxOpeningComp (aux : AuxClaimOracle levels O) (h : levels.nonterminalCount ≠ 0)
    (c : AuxOpeningClaim levels) : Choreo.VerifierComp (.base O) Unit :=
  Choreo.VerifierComp.ofFn (2 ^ 7) (β := fun _ => F128) (fun b =>
      .queryThen (c := .base O) (o := ⟨levels.Payload, levels.payloadInterface⟩) aux
        (.inr (auxQueryPoint levels h c.point b)) .pure) >>= fun answers =>
    Choreo.VerifierComp.check "auxiliary opening"
      (decide (∀ b, answers b = c.partials ⟨(), h⟩ b)) >>= fun _ => pure ()

/-- The verifier's computation makes one check, that every honest partial is the claimed one. -/
theorem eval_auxOpeningComp (aux : AuxClaimOracle levels O) (h : levels.nonterminalCount ≠ 0)
    (c : AuxOpeningClaim levels) (d : O.Data) :
    (auxOpeningComp levels aux h c).eval (c := .base O) d = ([⟨"auxiliary opening",
      decide (∀ b, auxPartial levels (aux.f d) c.point b = c.partials ⟨(), h⟩ b)⟩], ()) := by
  unfold auxOpeningComp
  exact eval_ofFn_bind_check (c := .base O) d (2 ^ 7) _ (auxPartial levels (aux.f d) c.point)
    (fun b => by simp only [auxPartial_eq_answer levels h]; rfl) _ _

/-- **The verifier of the auxiliary opening**, with two levels or more. -/
def auxOpeningScript (aux : AuxClaimOracle levels O) (h : levels.nonterminalCount ≠ 0)
    (c : AuxOpeningClaim levels) : Choreo .oracle (.base O) O Unit Unit Unit
      OracleProtocolSpec.done :=
  Choreo.finish (m := .oracle) (Q := Unit)
    (OracleMap.weaken (c₀ := .base O) (c := .base O) (OracleMap.id O))
    (auxOpeningComp levels aux h c)

/-- **The check of the auxiliary opening**, with two levels or more. Input claims:
`AuxOpeningHolds`. Output claims: none. -/
def auxOpeningCheck (aux : AuxClaimOracle levels O) (h : levels.nonterminalCount ≠ 0) :
    Stage O (AuxOpeningClaim levels) Unit where
  spec := OracleProtocolSpec.done
  script := auxOpeningScript levels aux h
  Pre := AuxOpeningHolds levels aux
  Post _ _ := True
  err _ := 0
  errBound := 0

/-- **The auxiliary opening**: with two levels or more the verifier checks the partials against
the payload oracle (`auxOpeningScript`); with one level there is no pending claim and it does
nothing. The choice is made in the script, so the stage has one transcript, the empty one, at
every schedule. Input claims: `AuxOpeningHolds`. Output claims: none.
`crates/binary-jolt-verifier/src/verifier/openings.rs:276-298` -/
def auxOpeningStage (aux : AuxClaimOracle levels O) : Stage O (AuxOpeningClaim levels) Unit where
  spec := OracleProtocolSpec.done
  script := if h : levels.nonterminalCount = 0 then fun _ => outputLine ()
    else auxOpeningScript levels aux h
  Pre := AuxOpeningHolds levels aux
  Post _ _ := True
  err _ := 0
  errBound := 0

/-- **The auxiliary opening as an oracle stage**: it commits nothing and keeps the data. -/
abbrev auxOpeningOStage (aux : AuxClaimOracle levels O) :
    OStage O O (AuxOpeningClaim levels) Unit :=
  OStage.ofStage (auxOpeningStage levels aux)

/-- **The verifier's one check**: on its one transcript the verifier checks that every honest
partial at the member's point is the claimed one, and keeps the committed data. -/
theorem eval_auxOpeningScript (aux : AuxClaimOracle levels O) (h : levels.nonterminalCount ≠ 0)
    (c : AuxOpeningClaim levels) (d : O.Data) :
    (auxOpeningScript levels aux h c).eval d ⟨⟩ =
      ([⟨"auxiliary opening",
        decide (∀ b, auxPartial levels (aux.f d) c.point b = c.partials ⟨(), h⟩ b)⟩], (), d) := by
  rw [auxOpeningScript, Choreo.eval, eval_auxOpeningComp]
  rfl

/-- **The verifier of the auxiliary opening.** With two levels or more it checks that every
honest partial at the auxiliary point, as the payload oracle answers it, is the claimed one:
`P_b = Ã(b, q_7, …, q_{n-1})` for all `b`. With one level there is no pending claim and it checks
nothing. It keeps the committed data.
`crates/binary-jolt-verifier/src/verifier/openings.rs:276-298` -/
theorem eval_auxOpening (aux : AuxClaimOracle levels O) (c : AuxOpeningClaim levels)
    (d : O.Data) :
    ((auxOpeningStage levels aux).script c).eval d ⟨⟩ =
      (if h : levels.nonterminalCount = 0 then [] else [⟨"auxiliary opening",
        decide (∀ b, auxPartial levels (aux.f d) c.point b = c.partials ⟨(), h⟩ b)⟩], (), d) := by
  by_cases h : levels.nonterminalCount = 0
  · simp only [auxOpeningStage, dite_eq_left h]
    rfl
  · simp only [auxOpeningStage, dite_eq_right h]
    exact eval_auxOpeningScript levels aux h c d

/-- **The check of the auxiliary opening is certified**: true partials pass it, since the oracle
answers the honest partials, and a passed check makes the partials true. It draws nothing. -/
theorem auxOpeningCheck_cert (aux : AuxClaimOracle levels O) (h : levels.nonterminalCount ≠ 0) :
    (auxOpeningCheck levels aux h).Cert := by
  refine Stage.Cert.of_inputs
    (fun c d _ => by
      change ((auxOpeningScript levels aux h c).eval d ⟨⟩).2.2 = d
      rw [eval_auxOpeningScript])
    (fun c d pre => ?_) (fun c d => ?_)
    fun _ => Finset.sum_const_zero.le
  · refine completeAt_finish (s := (auxOpeningCheck levels aux h).script c) rfl ?_ ?_
    · erw [eval_auxOpeningScript]
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      exact fun b => (congrFun (pre ⟨(), h⟩) b).symm
    · erw [eval_auxOpeningScript]
      exact ⟨rfl, trivial⟩
  · refine soundAt_done fun accept _ => ?_
    erw [eval_auxOpeningScript] at accept
    have hb := accept _ (List.mem_singleton.mpr rfl)
    simp only [decide_eq_true_eq] at hb
    exact fun m => funext fun b => (hb b).symm

/-- **The auxiliary opening is certified** with error zero, with one level or more. With one
level the member is absent and the claim holds vacuously. -/
theorem auxOpeningStage_cert (aux : AuxClaimOracle levels O) :
    (auxOpeningStage levels aux).Cert := by
  unfold auxOpeningStage
  split
  next single =>
    refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun _ _ _ => completeAt_output ⟨rfl, trivial⟩)
      (fun _ _ => soundAt_output fun _ m => (m.2 single).elim) fun _ => Finset.sum_const_zero.le
  next h => exact auxOpeningCheck_cert levels aux h

/-- **The auxiliary opening as an oracle stage is certified.** -/
theorem auxOpeningOStage_cert (aux : AuxClaimOracle levels O) :
    (auxOpeningOStage levels aux).Cert :=
  (auxOpeningStage_cert levels aux).toOStage

/-- **The opening's input claim is the auxiliary member's output claim**, when the member reads
the payload through the same access. -/
theorem auxOpeningHolds_iff_post {In : Type} (claims : In → AuxClaims levels)
    (gammas : In → Fin levels.nonterminalCount → F128) (aux : AuxClaimOracle levels O)
    (c : AuxOpeningClaim levels) (d : O.Data) :
    AuxOpeningHolds levels aux c d ↔ (auxHostGroup levels claims aux.f gammas).Post c d :=
  Iff.rfl

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The auxiliary opening on the front's committed data**: the payload is the second component,
read through `OracleMap.snd`. -/
abbrev auxOpeningOStage :
    OStage ctx.front.extended ctx.front.extended (AuxOpeningClaim ctx.front.levels) Unit :=
  Stages.auxOpeningOStage ctx.front.levels (OracleMap.snd ctx.Bundle _)

/-- **The auxiliary opening on the front's committed data is certified.** -/
theorem auxOpeningOStage_cert : ctx.auxOpeningOStage.Cert :=
  Stages.auxOpeningOStage_cert ctx.front.levels _

end Rv64imContext

end BinaryJoltQed.Piop.Stages
