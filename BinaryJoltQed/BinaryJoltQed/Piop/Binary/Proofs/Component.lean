import BinaryJoltQed.Piop.Binary.Defs.Component
import BinaryJoltQed.Piop.Binary.Proofs.Certificate
import BinaryJoltQed.Piop.Binary.Proofs.CycleResidual
import BinaryJoltQed.Piop.Binary.Proofs.HostSteps
import BinaryJoltQed.Piop.Binary.Proofs.Membership
import BinaryJoltQed.Piop.Binary.Proofs.Records
import BinaryJoltQed.Piop.Binary.Proofs.Sound
import BinaryJoltQed.Piop.Router.Slots.Proofs.KeepsData

/-!
# Soundness of the composed binary component

This file states what the segment of `Defs/Component.lean` guarantees.

* Each binary draw fails only on a small set: the zero-check point with probability $m/q$
  (`prob_zeroCheckBad_le`), the membership point with $m/q$ (`prob_membershipBad_le`) and the
  gather coefficients with $1/q$ (`prob_gatherBad_le`).
* `checked_join_of`: the router steps' certificate, from the cycle join's certification of the
  digits, decoded pointers (`BinaryView.PointerDecoded`) and any certificate of the join's
  outputs.
* `checked_segment_of`: a certificate for the whole segment. If the component's relation is
  false, the host's final claims hold only after a bad draw. The host supplies certificates for
  the outer batch, the join's outputs and the bytecode batch (`Proofs/HostSteps.lean`).
  `checked_segment_checkingPorts` (`Proofs/PortChecks.lean`) instantiates it with the port
  exit's claims checked inside the segment.
* `segment_claims_complete`: on honest data, the claims between the phases hold for every draw.

## The certificate at the cycle point

The record draw needs `Certified` at the cycle point $r_3$, which the cycle join draws one
coordinate per round. Its converse fixes one failing digit before $r_3$ is drawn, which gives a
nonzero residual of degree at most two in each coordinate (`exists_certificateResidual`). That
residual is the side condition a round-by-round argument carries through the cycle join's
rounds (`configured_certifies_pointer`). The host's router steps run that join
(`BinaryHost.CycleJoin`), so the join certifies the digits at its own error
(`BinaryHost.CycleJoin.checked_certified`). No host premise mentions the certificate.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction PFunctor OracleComp Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)
open Integer.Bridge (wordBits)

variable {O : OracleBundle}

/-- **The error of each challenge of the segment**: $m/q$ at the zero-check point, the outer
batch's errors, $m/q$ at the membership point, $1/q$ at the gather coefficients, the join's
errors, $(m + 1)/q$ at the record draw and the bytecode batch's errors. -/
def segmentErrors (logRecords drawCount : ℕ) {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
    (outer : Errors outerSpec) (join : Errors joinSpec) (bytecode : Errors bytecodeSpec) :
    Errors (segmentSpec logRecords drawCount outerSpec joinSpec bytecodeSpec) :=
  let q : ℝ≥0∞ := Fintype.card F128
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _ (fun _ => (logRecords : ℝ≥0∞) / q) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _ outer fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _ (fun _ => (logRecords : ℝ≥0∞) / q) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _ (fun _ => 1 / q) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _ join fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _
    (fun _ => ((logRecords + 1 : ℕ) : ℝ≥0∞) / q) fun _ => bytecode

open Classical in
/-- **From a count of bad vectors to a probability**: if at most $c\,q^{n-1}$ of the $q^n$
vectors are bad, a uniform vector is bad with probability at most $c/q$. The premise `hEmpty`
covers $n = 0$, where there are no coordinates to divide by. -/
theorem prob_vector_le_div {n : ℕ} (bad : (Fin n → F128) → Prop) (c : ℕ)
    (hCard : (Finset.univ.filter bad).card ≤ c * Fintype.card F128 ^ (n - 1))
    (hEmpty : n = 0 → c = 0) :
    Pr{let x ← $ᵗ (Fin n → F128)}[bad x] ≤ (c : ℝ≥0∞) / Fintype.card F128 := by
  rcases n with _ | n
  · obtain rfl := hEmpty rfl
    have h := (SampleableType.prEvent_uniformSample_le_div_iff (p := bad) (c := 0)).mpr
      (by simpa using hCard)
    simpa using h
  · have h := (SampleableType.prEvent_uniformSample_le_div_iff (p := bad)
      (c := c * Fintype.card F128 ^ n)).mpr (by simpa using hCard)
    refine h.trans (le_of_eq ?_)
    have hq : (Fintype.card F128 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by simp)
    have hq' : (Fintype.card F128 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_succ',
      ENNReal.mul_div_mul_right _ _ hq hq']

namespace BinaryView

variable (view : BinaryView O)

/-- Digits that encode the view's pointers give pointers that agree with the committed ones. -/
theorem pointersAgree_of_encodes (digits : DigitPointer O view.logT) (data : O.Data)
    (hEncodes : digits.Encodes data view.logRecords (view.pointer data)) :
    view.PointersAgree data (view.pointer data) :=
  fun record hRecord => ⟨rfl, (hEncodes record (lt_of_lt_of_le hRecord view.live_le)).1⟩

/-- **True gather claims and a true packed claim give a true endpoint**: the product claims
read the three gathered values, and the packed claim reads the fourth. -/
theorem endpointClaim_of_gatherClaims (data : O.Data) (rho sigma : Fin view.logRecords → F128)
    (values : Fin 4 → F128) (hPointers : view.PointersAgree data (view.pointer data))
    (hClaims : view.GatherClaims rho sigma values data)
    (hPacked : view.PackedClaim rho values data) :
    view.EndpointClaim rho values data := by
  funext k
  fin_cases k
  · exact ((view.claimTrace_product rho sigma _ data hPointers 0).symm.trans (hClaims 0)).symm
  · exact ((view.claimTrace_product rho sigma _ data hPointers 1).symm.trans (hClaims 1)).symm
  · exact ((view.claimTrace_product rho sigma _ data hPointers 2).symm.trans (hClaims 2)).symm
  · exact hPacked

/-- **A broken product equation survives the zero-check point rarely**: with probability at
most $m/q$ over a uniform $\tau$. -/
theorem prob_zeroCheckBad_le (data : O.Data) (hFalse : ¬ view.RolesHold data) :
    Pr{let tau ← $ᵗ (Fin view.logRecords → F128)}[view.ZeroCheckClaim tau data] ≤
      (view.logRecords : ℝ≥0∞) / Fintype.card F128 :=
  prob_vector_le_div _ _ (le_trans (Finset.card_le_card fun tau h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h)
    (view.card_zeroCheckBad_le data hFalse)) id

/-- **A broken membership survives the membership point rarely**: if the endpoint is true and
the digits encode the pointers, the five claims hold with probability at most $m/q$ over a
uniform $\sigma$ when some live record breaks the membership relation. -/
theorem prob_membershipBad_le (digits : DigitPointer O view.logT) (data : O.Data)
    (rho : Fin view.logRecords → F128) (values : Fin 4 → F128)
    (hEncodes : digits.Encodes data view.logRecords (view.pointer data))
    (hFalse : ¬ (view.EndpointClaim rho values data ∧ view.MembershipHolds data)) :
    Pr{let sigma ← $ᵗ (Fin view.logRecords → F128)}[view.GatherClaims rho sigma values data ∧
      view.PackedClaim rho values data] ≤ (view.logRecords : ℝ≥0∞) / Fintype.card F128 := by
  have hPointers := view.pointersAgree_of_encodes digits data hEncodes
  by_cases hEnd : view.EndpointClaim rho values data
  · have hMembership : ¬ view.MembershipHolds data := fun h => hFalse ⟨hEnd, h⟩
    refine prob_vector_le_div _ _ (le_trans (Finset.card_le_card fun sigma h => ?_)
      (view.card_membershipBad_le rho _ data hPointers hMembership)) id
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.1 3, h.1 4⟩
  · refine prob_vector_le_div _ _ ((Finset.card_eq_zero.mpr ?_).trans_le
      (Nat.zero_le _)) id
    refine Finset.eq_empty_of_forall_notMem fun sigma h => hEnd ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact view.endpointClaim_of_gatherClaims data rho sigma values hPointers h.1 h.2

/-- **A false claim survives the gather coefficients rarely**: with probability at most $1/q$
over uniform $\lambda$, whatever the other providers' share `prior`. -/
theorem prob_gatherBad_le (data : O.Data) (rho sigma : Fin view.logRecords → F128)
    (values : Fin 4 → F128) (prior : F128) (hFalse : ¬ view.GatherClaims rho sigma values data) :
    Pr{let lambdas ← $ᵗ (Fin 5 → F128)}[prior +
      view.gatherResidual rho sigma values lambdas data = 0] ≤ 1 / Fintype.card F128 := by
  have hSome : ∃ claim, view.claimTrace rho sigma (view.pointer data) data claim ≠
      view.claimValue sigma (gatheredValues values) claim := by
    by_contra h
    push Not at h
    exact hFalse h
  have h := prob_vector_le_div (n := 5) (fun lambdas =>
    prior + view.gatherResidual rho sigma values lambdas data = 0) 1
    (le_trans (Finset.card_le_card fun lambdas h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h)
      ((view.card_gatherBad_le rho sigma (gatheredValues values) (view.pointer data) data prior
        hSome).trans (by simp))) (by simp)
  simpa using h

/-- **Completeness of the binary claims**: on data that satisfies the relation, for every draw,
the product member's input claim is true, the five claims at the true endpoint are true, the
binary share of the join's residual is zero, and the record draw maps true reduced claims to a
true member input claim.

How to read it: the reduced claims are the honest outputs of the cycle join for the view's
pointers (`traceLanguage`). -/
theorem segment_claims_complete (digits : DigitPointer O view.logT) (writes : Bool)
    (data : O.Data) (hRelation : view.Relation digits data)
    (tau rho sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128)
    (input : RecordInput view.kind.sources.length) (bitPoint : Fin wordBits → F128)
    (cyclePoint writePoint : Fin view.logT → F128)
    (hInput : (input, data) ∈ (view.records digits writes rho sigma lambdas).traceLanguage
      bitPoint cyclePoint writePoint fun data => view.pointer data)
    (draws : Fin (view.records digits writes rho sigma lambdas).drawCount → F128) :
    view.ZeroCheckClaim tau data ∧
      view.GatherClaims rho sigma (productOutputs view data rho) data ∧
      view.gatherResidual rho sigma (productOutputs view data rho) lambdas data = 0 ∧
      (view.records digits writes rho sigma lambdas).inputClaim draws input =
        cubeSum ((view.records digits writes rho sigma lambdas).summand bitPoint cyclePoint
          writePoint draws data) := by
  obtain ⟨hRoles, hMembership, hEncodes, -⟩ := hRelation
  have hPointers := view.pointersAgree_of_encodes digits data hEncodes
  refine ⟨cubeSum_productPolynomial_eq_zero view tau data hRoles, fun claim => ?_,
    view.gatherResidual_honest rho sigma lambdas _ data hPointers hMembership,
    (view.records digits writes rho sigma lambdas).inputClaim_of_input data bitPoint cyclePoint
      writePoint input ((view.records digits writes rho sigma lambdas).inputLanguage_of_trace
        bitPoint cyclePoint writePoint _ hInput) draws⟩
  fin_cases claim
  · exact view.claimTrace_product rho sigma _ data hPointers 0
  · exact view.claimTrace_product rho sigma _ data hPointers 1
  · exact view.claimTrace_product rho sigma _ data hPointers 2
  · exact view.claimTrace_advice rho sigma _ data hPointers hMembership
  · exact view.claimTrace_imm rho sigma _ data hPointers hMembership

end BinaryView

/-! ## Composing certificates through steps that keep the oracle data -/

section Steps

variable {A B : Type} {p q : OracleProtocolSpec}
  [Choreo.HasUniformChallenges p] [Choreo.HasUniformChallenges q]

/-- **A certificate for one public draw**: if the state is false, the next state `next` holds
with probability at most the draw's error. -/
theorem checked_drawStep {C : Type} [SampleableType C] {data : O.Data} {state : Prop}
    (next : C → Prop) {err : Errors (OracleProtocolSpec.challenge C OracleProtocolSpec.done)}
    (bound : ¬ state → Pr{let c ← $ᵗ C}[next c] ≤ err ⟨.inl ⟨⟩, rfl⟩) :
    Checked (drawStep (O := O) C ()) data state (fun c _ => next c) err :=
  Checked.draw next bound fun _ => ⟨.done fun hn h => hn h.2⟩

/-- A protocol of two parts with uniform draws has uniform draws, when the second part does not
depend on the first part's transcript. -/
instance hasUniformChallenges_appendConst {p q : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] [Choreo.HasUniformChallenges q] :
    Choreo.HasUniformChallenges (FreeM.append p fun _ => q) :=
  Choreo.HasUniformChallenges.append p fun _ => q

/-- A public draw returns the oracle data it starts from. -/
theorem drawStep_keeps (C : Type) (data : O.Data) (tr) :
    ((drawStep (O := O) C ()).eval data tr).2.2 = data :=
  rfl

end Steps

section Segment

variable {view : BinaryView O} (digits : DigitPointer O view.logT) (writes : Bool)
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec]

/-- The segment draws every challenge uniformly, when the host's steps do. -/
instance segmentSpec_uniform (logRecords drawCount : ℕ) :
    Choreo.HasUniformChallenges
      (segmentSpec logRecords drawCount outerSpec joinSpec bytecodeSpec) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

omit [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec] in
/-- **The record phase is sound**: if the reduced claims of the join are false, or the join's
own facts `joinOk` fail, the bytecode batch's final claims `done` hold only after a bad record
draw or a bad draw inside the bytecode batch.

How to read it: `hBytecode` is the bytecode batch's certificate: if the member's input claim at
the weights of $(\rho, \sigma, \lambda)$ is false, the batch accepts with `done` only after a
bad draw.
The record draw's certificate is `reduce_round_by_round_sound`, whose error is $(m + 1)/q$. -/
theorem checked_recordPhase
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec)
    (data : O.Data) {joinOk : host.Joined → Prop} {done : host.Output → O.Data → Prop}
    {bytecodeErr : Errors bytecodeSpec} (y : host.Outer) (sigma : Fin view.logRecords → F128)
    (lambdas : Fin 5 → F128) (z : host.Joined)
    (hBytecode : ∀ draws : Fin (view.records digits writes (host.endpoint y) sigma
        lambdas).drawCount → F128,
      Checked (host.bytecode y sigma lambdas z draws) data
        ((view.records digits writes (host.endpoint y) sigma lambdas).inputClaim draws
            (host.recordInput z) =
          cubeSum ((view.records digits writes (host.endpoint y) sigma lambdas).summand
            (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) draws data) ∧
          joinOk z ∧ True)
        (fun w out => done w out ∧ True) bytecodeErr) :
    Checked (recordPhase digits writes host y sigma lambdas z) data
      ((host.recordInput z, data) ∈
          (view.records digits writes (host.endpoint y) sigma lambdas).inputLanguage
          (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) ∧ joinOk z) done
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ (fun _ => bytecodeSpec)
        (fun _ => ((view.logRecords + 1 : ℕ) : ℝ≥0∞) / Fintype.card F128) fun _ =>
          bytecodeErr) := by
  let R := view.records digits writes (host.endpoint y) sigma lambdas
  unfold recordPhase
  have hReduce : Checked (R.reduce (host.recordInput z)) data
      ((host.recordInput z, data) ∈ R.inputLanguage (host.bitPoint z) (host.cyclePoint z)
        (host.writePoint z) ∧ joinOk z)
      (fun out other => R.inputClaim out.2 (host.recordInput z) =
        cubeSum (R.summand (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) out.2 other) ∧
          joinOk z ∧ True) R.rbrError := by
    by_cases hOk : joinOk z
    · exact Checked.of_sound (R.reduce_round_by_round_sound (host.bitPoint z) (host.cyclePoint z)
        (host.writePoint z)) (fun h => ⟨h, hOk⟩) fun _ h => h.1
    · exact Checked.impossible fun _ h => hOk h.2.1
  exact Checked.bind_of_keeps hReduce (fun _ => rfl) fun out =>
    (hBytecode out.2).weaken id fun _ _ h => ⟨h, trivial⟩

omit [Choreo.HasUniformChallenges outerSpec] in
/-- **The gather phase is sound**: if the product endpoint is false, the membership relation
fails, the digits do not encode the pointers, or the outer batch's own facts `outerOk` fail,
then the final claims `done` hold only after a bad draw.

The membership point is bad with probability at most $m/q$ (`prob_membershipBad_le`), the gather
coefficients with $1/q$ (`prob_gatherBad_le`). `hJoin` is the router's certificate and
`hRecord` the record phase's. -/
theorem checked_gatherPhase
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec)
    (data : O.Data) {outerOk : host.Outer → Prop} {joinOk : host.Joined → Prop}
    {done : host.Output → O.Data → Prop} {joinErr : Errors joinSpec}
    {recordErr : Errors (FreeM.append (OracleProtocolSpec.challenge
      (Fin (view.recordDrawCount digits writes) → F128) OracleProtocolSpec.done)
        fun _ => bytecodeSpec)} (y : host.Outer)
    (hJoin : ∀ sigma lambdas, Checked (host.join y sigma lambdas) data
      (host.prior y sigma data +
          view.gatherResidual (host.endpoint y) sigma (host.values y) lambdas data = 0 ∧
        digits.Encodes data view.logRecords (view.pointer data) ∧
        (∀ record, view.live ≤ record → view.pointer data record = 0) ∧
        view.PackedClaim (host.endpoint y) (host.values y) data ∧ outerOk y ∧ True)
      (fun z out => out = data ∧
        (host.recordInput z, data) ∈
          (view.records digits writes (host.endpoint y) sigma lambdas).inputLanguage
            (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) ∧ joinOk z ∧ True) joinErr)
    (hRecord : ∀ sigma lambdas z,
      Checked (recordPhase digits writes host y sigma lambdas z) data
      ((host.recordInput z, data) ∈
          (view.records digits writes (host.endpoint y) sigma lambdas).inputLanguage
            (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) ∧ joinOk z) done recordErr) :
    Checked (gatherPhase digits writes host y) data
      (view.EndpointClaim (host.endpoint y) (host.values y) data ∧ outerOk y ∧
        view.MembershipHolds data ∧ digits.Encodes data view.logRecords (view.pointer data) ∧
        ∀ record, view.live ≤ record → view.pointer data record = 0) done
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _
        (fun _ => (view.logRecords : ℝ≥0∞) / Fintype.card F128) fun _ =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _ (fun _ => 1 / Fintype.card F128) fun _ =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _ joinErr fun _ => recordErr) := by
  unfold gatherPhase
  refine Checked.bind_of_keeps (checked_drawStep (fun sigma =>
      view.GatherClaims (host.endpoint y) sigma (host.values y) data ∧
        view.PackedClaim (host.endpoint y) (host.values y) data ∧ outerOk y ∧
        digits.Encodes data view.logRecords (view.pointer data) ∧
        ∀ record, view.live ≤ record → view.pointer data record = 0) ?_)
    (drawStep_keeps _ _) fun sigma => ?_
  · intro hFalse
    by_cases hBad : digits.Encodes data view.logRecords (view.pointer data) ∧
      ¬ (view.EndpointClaim (host.endpoint y) (host.values y) data ∧ view.MembershipHolds data)
    · exact (prEvent_mono_of_support _ _ _ fun _ _ h => ⟨h.1, h.2.1⟩).trans
        (view.prob_membershipBad_le digits data _ _ hBad.1 hBad.2)
    · refine (prEvent_eq_zero_of_forall_not _ _ fun _ h => hFalse ?_).trans_le zero_le
      obtain ⟨-, -, hOk, hEncodes, hDead⟩ := h
      have hGood : view.EndpointClaim (host.endpoint y) (host.values y) data ∧
          view.MembershipHolds data := by
        by_contra hNot
        exact hBad ⟨hEncodes, hNot⟩
      exact ⟨hGood.1, hOk, hGood.2, hEncodes, hDead⟩
  refine Checked.bind_of_keeps (checked_drawStep (fun lambdas => host.prior y sigma data +
      view.gatherResidual (host.endpoint y) sigma (host.values y) lambdas data = 0 ∧
        digits.Encodes data view.logRecords (view.pointer data) ∧
        (∀ record, view.live ≤ record → view.pointer data record = 0) ∧
        view.PackedClaim (host.endpoint y) (host.values y) data ∧ outerOk y) ?_)
    (drawStep_keeps _ _) fun lambdas => ?_
  · intro hFalse
    by_cases hClaims : view.GatherClaims (host.endpoint y) sigma (host.values y) data
    · exact (prEvent_eq_zero_of_forall_not _ _ fun _ h => hFalse
        ⟨hClaims, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩).trans_le zero_le
    · exact (prEvent_mono_of_support _ _ _ fun _ _ h => h.1).trans
        (view.prob_gatherBad_le data _ sigma _ _ hClaims)
  exact Checked.bind_of_keeps ((hJoin sigma lambdas).weaken
      (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) fun _ _ h => h)
    (host.join_keeps y sigma lambdas data) fun z =>
      (hRecord sigma lambdas z).weaken (fun h => ⟨rfl, h.1, h.2, trivial⟩) fun _ _ h => h

omit [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges bytecodeSpec] in
/-- **The router steps' certificate, from any certificate of the join's outputs.** Take a
certificate of the router steps whose output test is the join's output claims and some claims
`more`. If the join residual is nonzero, the digits do not encode the view's pointers, or the
packed claim is false, the router steps accept with reduced claims in the record input language,
true join outputs, true `more` and a true packed claim only after a bad draw.

How to read it: two certificates of the same steps are joined (`Checked.and`).
* The cycle join certifies the digits when they do not decode at all
  (`BinaryHost.CycleJoin.checked_certified`).
* When the digits encode the pointers, a nonzero sum of the prior term and the residual makes
  the join's outputs or `more` false outside a bad draw (`hOutputs`).
Digits that decode to other cycles are excluded by `hDecoded`. A false packed claim makes the
output test false. -/
theorem checked_join_of {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec
      (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (data : O.Data) {outerOk : host.Outer → Prop}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hDecoded : view.PointerDecoded digits) {more : host.Outer → host.Joined → Prop}
    (hOutputs : ∀ y sigma lambdas, Checked (host.join y sigma lambdas) data
      ((digits.Encodes data view.logRecords (view.pointer data) ∧
          (∀ record, view.live ≤ record → view.pointer data record = 0) →
          host.prior y sigma data +
            view.gatherResidual (host.endpoint y) sigma (host.values y) lambdas data = 0) ∧
        outerOk y)
      (fun z out => stage.OutputHolds (link.cycleOutput z) out ∧ more y z)
      (stage.joinErrors linkError preErr afterErr))
    (y : host.Outer) (sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128) :
    Checked (host.join y sigma lambdas) data
      (host.prior y sigma data +
          view.gatherResidual (host.endpoint y) sigma (host.values y) lambdas data = 0 ∧
        digits.Encodes data view.logRecords (view.pointer data) ∧
        (∀ record, view.live ≤ record → view.pointer data record = 0) ∧
        view.PackedClaim (host.endpoint y) (host.values y) data ∧ outerOk y ∧ True)
      (fun z out => out = data ∧
        (host.recordInput z, data) ∈
          (view.records digits writes (host.endpoint y) sigma lambdas).inputLanguage
            (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) ∧
        (stage.OutputHolds (link.cycleOutput z) data ∧ more y z ∧
          view.PackedClaim (host.endpoint y) (host.values y) data) ∧ True)
      (stage.joinErrors linkError preErr afterErr) := by
  by_cases hPacked : view.PackedClaim (host.endpoint y) (host.values y) data
  · refine ((link.checked_certified linkError agree contract linkSound digits data y sigma lambdas
        preErr afterErr).and (hOutputs y sigma lambdas)).weaken ?_ ?_
    · rintro ⟨hDecodes, hResidual, hOk⟩
      obtain ⟨hEncodes, hDead⟩ := hDecoded data hDecodes
      exact ⟨hResidual ⟨hEncodes, hDead⟩, hEncodes, hDead, hPacked, hOk, trivial⟩
    · rintro z out ⟨rfl, hInput, ⟨hHolds, hMore, -⟩, -⟩
      exact ⟨⟨hHolds, hInput.2.2.2⟩, hHolds, hMore⟩
  · exact Checked.impossible fun _ h => hPacked h.2.2.1.2.2

/-- **Soundness of the binary component's segment, from any certificate of the join's outputs.**
If the component's relation or `start` is false, the host's final claims `done` hold on an
accepting run only after a bad draw. The error of each draw is `segmentErrors`.

How to read the premises. A certificate `Checked s data state post err` does not say that a
true input gives a true output. It says the converse, outside a bad draw: if `state` is false,
then the step accepts with `post` true only with probability at most the errors `err`.
* `link`, `agree`, `contract`, `linkSound`: the host's router steps run the configured cycle
  join, which is sound.
* `hOuter`: the outer batch is sound at the zero-check point (`BinaryHost.OuterSound`).
* `hDecoded`: the view's pointers are the decoded cycles (`BinaryView.PointerDecoded`). Every
  view has such a version (`BinaryView.pointerDecoded_decodedBy`).
* `hOutputs`: when the digits encode the pointers, a nonzero sum of the prior term and the
  gather residual makes the join's outputs or the claims `more` false outside a bad draw.
  `checked_segment_checkingPorts` takes for `more` the increment claims and the claims that the
  step after the join hands on, with the memory claim checked inside the router steps.
* `hBytecode`: if the record member's input claim, the join's outputs, `more` or the packed
  claim are false, the bytecode batch accepts with `done` only after a bad draw. The batch
  receives the outer output `y` and the gather draw $(\sigma, \lambda)$, so its record member
  uses the weights of that draw. A real batch meets it
  (`BinaryHost.BytecodeBatch.checked_of_input`).
The reduced claims of the join need no premise: the record draw checks them
(`checked_recordPhase`). The data never changes: the host's steps keep it.
The proof runs the phases backwards: `checked_recordPhase`, `checked_join_of`, then
`checked_gatherPhase`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the `prepare` call) -/
theorem checked_segment_of {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec
      (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (x : host.Input) (data : O.Data) (start : Prop)
    {outerOk : host.Outer → Prop} {done : host.Output → O.Data → Prop}
    {outerErr : Errors outerSpec} (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    {bytecodeErr : Errors bytecodeSpec}
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hDecoded : view.PointerDecoded digits) {more : host.Outer → host.Joined → Prop}
    (hOutputs : ∀ y sigma lambdas, Checked (host.join y sigma lambdas) data
      ((digits.Encodes data view.logRecords (view.pointer data) ∧
          (∀ record, view.live ≤ record → view.pointer data record = 0) →
          host.prior y sigma data +
            view.gatherResidual (host.endpoint y) sigma (host.values y) lambdas data = 0) ∧
        outerOk y)
      (fun z out => stage.OutputHolds (link.cycleOutput z) out ∧ more y z)
      (stage.joinErrors linkError preErr afterErr))
    (hBytecode : ∀ (keep : Prop) y sigma lambdas z
      (draws : Fin (view.records digits writes (host.endpoint y) sigma lambdas).drawCount → F128),
      Checked (host.bytecode y sigma lambdas z draws) data
      ((view.records digits writes (host.endpoint y) sigma lambdas).inputClaim draws
          (host.recordInput z) =
        cubeSum ((view.records digits writes (host.endpoint y) sigma lambdas).summand
          (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) draws data) ∧
        (stage.OutputHolds (link.cycleOutput z) data ∧ more y z ∧
          view.PackedClaim (host.endpoint y) (host.values y) data) ∧ keep)
      (fun w out => done w out ∧ keep) bytecodeErr) :
    Checked (segment digits writes host x) data (view.Relation digits data ∧ start) done
      (segmentErrors view.logRecords (view.recordDrawCount digits writes)
        outerErr (stage.joinErrors linkError preErr afterErr) bytecodeErr) := by
  unfold segment
  refine Checked.bind_of_keeps (checked_drawStep (fun tau => view.ZeroCheckClaim tau data ∧
      start ∧ view.MembershipHolds data ∧ digits.Encodes data view.logRecords (view.pointer data) ∧
        ∀ record, view.live ≤ record → view.pointer data record = 0) ?_)
    (drawStep_keeps _ _) fun tau => ?_
  · intro hFalse
    by_cases hRoles : view.RolesHold data
    · exact (prEvent_eq_zero_of_forall_not _ _ fun _ h =>
        hFalse ⟨⟨hRoles, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.2.1⟩).trans_le zero_le
    · exact (prEvent_mono_of_support _ _ _ fun _ _ h => h.1).trans
        (view.prob_zeroCheckBad_le data hRoles)
  · refine Checked.bind_of_keeps (hOuter _ tau) (host.outer_keeps x tau data) fun y => ?_
    refine (checked_gatherPhase digits writes host data y
      (joinOk := fun z => stage.OutputHolds (link.cycleOutput z) data ∧ more y z ∧
        view.PackedClaim (host.endpoint y) (host.values y) data)
      (fun sigma lambdas => checked_join_of digits writes host link linkError agree contract
        linkSound data preErr afterErr hDecoded hOutputs y sigma lambdas)
      fun sigma lambdas z => checked_recordPhase digits writes host data y sigma lambdas z
        (joinOk := fun z => stage.OutputHolds (link.cycleOutput z) data ∧ more y z ∧
          view.PackedClaim (host.endpoint y) (host.values y) data)
        fun draws => hBytecode True y sigma lambdas z draws).weaken
      (fun h => ⟨rfl, h.1, h.2.1, h.2.2⟩) fun _ _ h => h

omit [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec] in
/-- **The bytecode premise of `checked_segment_of` is satisfiable.** The forwarding host
(`BinaryHost.forwarding`) meets it at every error, with the final claims `forwardedClaim`.

How to read it: the bytecode step receives the outer output `y` and the gather draw
$(\sigma, \lambda)$. So its report can name the weights at $(\rho, \sigma, \lambda)$, and the
final claim is the record member's claim at those weights. A bytecode step that saw only `z`
and the record draw could not do this. Its one script would have to certify the claims of every
gather draw at once. -/
theorem forwarding_bytecode_checked
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec)
    (data : O.Data) (carried : host.Outer → host.Joined → O.Data → Prop)
    (err : Errors OracleProtocolSpec.done) :
    ∀ (keep : Prop) y sigma lambdas z
      (draws : Fin (view.records digits writes (host.endpoint y) sigma lambdas).drawCount → F128),
      Checked ((host.forwarding digits writes).bytecode y sigma lambdas z draws) data
      ((view.records digits writes (host.endpoint y) sigma lambdas).inputClaim draws
          (host.recordInput z) =
        cubeSum ((view.records digits writes (host.endpoint y) sigma lambdas).summand
          (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) draws data) ∧
        carried y z data ∧ keep)
      (fun w out => host.forwardedClaim digits writes carried w out ∧ keep) err :=
  fun _ _ _ _ _ _ => ⟨.done fun hn h => hn ⟨h.2.1.1, h.2.1.2, h.2.2⟩⟩

end Segment

end BinaryJoltQed.Piop.Binary
