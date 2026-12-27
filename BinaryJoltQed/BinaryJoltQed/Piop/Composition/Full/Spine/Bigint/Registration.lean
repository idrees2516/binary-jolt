import BinaryJoltQed.Piop.Bigint.Proofs.RegistrationSpec
import BinaryJoltQed.Piop.Composition.Full.Interface.AddonPricing
import BinaryJoltQed.Piop.Composition.Full.Interface.Exchange

/-!
# The Xbigint parts before `spartan.outer`: advice claims and registration

With Xbigint records in the proof, the verifier runs two parts of the Xbigint add-on right after
the arithmetic front, in the host stage of the Xbigint registration
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:153-171`).

1. **Advice claims.** The verifier derives one tensor claim per Xbigint advice endpoint of the
   front, from the front's normalized values and the committed placement
   (`crates/binary-jolt-verifier/src/bitz/bigint/reads.rs::advice_claims_with_plan`). It
   draws nothing and receives nothing. A derivation that fails rejects the proof.
2. **Registration.** The verifier draws one record point per class in the `BigintRegistration`
   phase, checks that every class has port tiles and that every native endpoint names a
   registered class, and draws the gather coefficients: one per native endpoint, then two per
   class (`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register`).

This file writes both parts as stage exchanges and certifies them. The advice claims have no
ledger row, and their certificate holds at every error: a run that passes the derivation's check
ends with the derived claims. The registration is certified at its ledger rows
`BigintRecords.registrationEvents`. The point vector costs the phase loss, which covers
$\max_j m_j / q$ (`Bigint.logRecords_le_registrationLoss`), and the coefficient vector costs
$1/q$.

## What stays a parameter

* The derivation of the advice claims: the exchange takes its result, an `Option`, as an
  argument. No Lean definition computes `advice_claims_with_plan`: its inputs, the front's
  normalized advice endpoints with their weight tensors
  (`crates/binary-jolt-verifier/src/bitz/leaves.rs::AdviceEndpoint`;
  `crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::OmegaTensor`) and the committed
  placement's rectangles (`bitz/bigint.rs::BigintPlacement`), have no Lean type yet.
* The Boolean `classesOk` of the registration's shape checks between the two draws.
* The residuals of the native endpoints, as in `Bigint.gatherCoefficients_checked`.

## Main definitions

* `adviceClaimsExchange`: the advice claims as an exchange with no move.
* `registrationExchange`: the registration's two draws and its shape check.

## Main statements

* `adviceClaims_checked`: the advice claims are certified at every error.
* `registration_checked`: the registration is certified at any error that covers its two draws.
* `registrationRows_root`, `registrationRows_gathers`: the ledger's errors of the two draws.
* `registration_checkedAt_rows`: the registration is certified at its ledger rows.
* `registration_checkedAt_shape`: the same for the classes that the shape registers, with the
  decoded records.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open Interactive Interaction OracleComp Verifier.Transcript
open scoped ENNReal
open VirtualOperands (Weight)
open Router.Slots (Checked Errors)
open BinaryJoltQed.Piop.Bigint (ClassRecords pointCoordinates maxPointLength splitPoints
  GathersClose prob_registrationPoints_le prob_gatherCoefficients_le shapeRegistration
  decodedClasses decodedClasses_valid decoded_pointCoordinates shapeRegistration_length
  ledger_logRecords)
open Integer.Bridge (PointerLayout)
open Ledger (nodeError phaseLoss)
open Ledger.Epoch1 (coordinates)

variable {O : OracleBundle} {R : Type}

/-! ### The advice claims -/

/-- **The Xbigint advice claims, as an exchange with no move.** The verifier checks that the
derivation succeeded and passes its claims on. `claims` is the result of the derivation:
`none` when Rust's `advice_claims_with_plan` returns an error. `fallback` is the output after a
failed check, which no accepting run reaches.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:156-163`,
`crates/binary-jolt-verifier/src/bitz/bigint/reads.rs::advice_claims_with_plan` -/
def adviceClaimsExchange {Out : Type} (claims : Option Out) (fallback : Out) :
    StageExchange O R Out OracleProtocolSpec.done where
  uniform := inferInstance
  protocol _ := Choreo.check "bigint advice claims" claims.isSome
    (Choreo.done (claims.getD fallback) (OracleMap.id O))
  public_eq _ _ := rfl

/-- **The advice claims are certified at every error.** The start claim is that the derived
claims, when the derivation succeeds, satisfy `post`. If it fails, the derivation succeeded with
claims that miss `post`, and every run ends with those claims. So no run both passes and ends in
`post`, and no draw is needed. -/
theorem adviceClaims_checked {Out : Type} (claims : Option Out) (fallback : Out) (r : R)
    (d : O.Data) (post : Out → O.Data → Prop) (err : Errors OracleProtocolSpec.done) :
    Checked ((adviceClaimsExchange claims fallback).protocol r) d
      (∀ c, claims = some c → post c d) post err := by
  by_cases h : ∀ c, claims = some c → post c d
  · exact Checked.of_holds h
  · obtain ⟨c, hcm⟩ := not_forall.mp h
    obtain ⟨hc, miss⟩ := Classical.not_imp.mp hcm
    subst hc
    exact Checked.impossible fun _ => miss

/-! ### The registration -/

/-- **The Xbigint registration, as an exchange.** The verifier draws the point vector of `P`
coordinates, checks `classesOk`, and draws the coefficient vector of `G` coordinates. It passes
both vectors on with `x` (what the verifier knew before the phase), and `after` of them (the
transcript after the phase, for the host).

How to read the check: `classesOk` stands for Rust's shape checks between the two draws: every
placed class has port tiles, and every native endpoint names a registered class.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:302` (the point phase),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:315` (the port tiles),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:330` (the endpoints' classes),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:350` and
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:367` (the coefficients) -/
def registrationExchange {X T : Type} (P G : ℕ) (classesOk : Bool) (x : X)
    (after : (Fin P → F128) → (Fin G → F128) → T) :
    StageExchange O R ((((Fin P → F128) × (Fin G → F128)) × X) × T)
      (bigintRegistrationProtocolSpec P G) where
  uniform := inferInstance
  protocol _ := .challenge _ fun v => Choreo.check "bigint registration shape" classesOk
    (.challenge _ fun w => Choreo.done (((v, w), x), after v w) (OracleMap.id O))
  public_eq _ _ := rfl

/-- A check in front of a script keeps its certificates: a run that passes the whole script
passes the script after the check. -/
theorem checked_check {M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {state : Prop} {post : A → M.Data → Prop} {err : Errors p} (name : String) (ok : Bool)
    (cert : Checked s d state post err) : Checked (Choreo.check name ok s) d state post err := by
  obtain ⟨tree⟩ := cert
  refine ⟨tree.weaken id fun tr h => ?_⟩
  rw [Choreo.eval_check] at h
  exact ⟨fun c hc => h.1 c (List.mem_cons_of_mem _ hc), h.2⟩

variable {n : ℕ} {X T : Type}

/-- **The registration is certified at any error that covers its two draws.** The start claim
is that every native endpoint closes (`residuals` vanish) and every class's membership holds.
The end claim is that the router's sum closes at the drawn points and coefficients
(`Bigint.GathersClose`). The point vector may err with $\max_j m_j / q$ and the coefficient
vector with $1/q$; `pointsPrice` and `gathersPrice` ask that `err` is at least these.

How the draws split the error: when every endpoint closes, a false membership survives the
point vector with probability at most $\max_j m_j / q$ (`Bigint.prob_registrationPoints_le`).
When some endpoint does not close, the claim after the point vector is false at every point.
Either way, a false claim after the point vector makes the router's sum close with probability
at most $1/q$ (`Bigint.prob_gatherCoefficients_le`).

Why `hValid`: every live record of every class points inside the trace, as
`Bigint.registrationPoints_checked` asks. `Bigint.decodedClasses_valid` gives it for decoded
pointers.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem registration_checked (logT : ℕ) (classes : Fin n → ClassRecords O)
    (hValid : ∀ j, ∀ record < (classes j).reduction.live, (classes j).pointer record < 2 ^ logT)
    (advice imm : O.Data → Weight F128) (data : O.Data) {endpoints : ℕ}
    (residuals : Fin endpoints → F128) (other : F128) (classesOk : Bool) (x : X)
    (after : (Fin (pointCoordinates classes) → F128) → (Fin (endpoints + 2 * n) → F128) → T)
    (r : R)
    {err : Errors (bigintRegistrationProtocolSpec (pointCoordinates classes) (endpoints + 2 * n))}
    (pointsPrice : (maxPointLength classes : ℝ≥0∞) / Fintype.card F128 ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (gathersPrice : ∀ v, (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤
      errChild oracleRoles err v ⟨.inl ⟨⟩, rfl⟩) :
    Checked ((registrationExchange (O := O) (R := R) _ _ classesOk x after).protocol r) data
      ((∀ e, residuals e = 0) ∧ ∀ j, (classes j).MembershipHolds (advice data) (imm data))
      (fun out _ => GathersClose logT classes (splitPoints classes out.1.1.1) advice imm
        data residuals other out.1.1.2) err := by
  refine Checked.draw (fun v => (∀ e, residuals e = 0) ∧
      ∀ j, (classes j).SumsClose logT (advice data) (imm data) (splitPoints classes v j))
    (fun bad => ?_) fun v => checked_check _ _ ?_
  · refine le_trans ?_ pointsPrice
    by_cases hR : ∀ e, residuals e = 0
    · refine (prEvent_mono_of_support _ _ _ fun _ _ h => h.2).trans ?_
      exact prob_registrationPoints_le logT classes _ _ hValid fun h => bad ⟨hR, h⟩
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => hR h.1]
      exact zero_le
  · refine Checked.draw (GathersClose logT classes (splitPoints classes v) advice imm data
      residuals other) (fun bad => ?_) fun w => ?_
    · exact (prob_gatherCoefficients_le logT classes _ advice imm data residuals other
        bad).trans (gathersPrice v)
    · by_cases h : GathersClose logT classes (splitPoints classes v) advice imm data residuals
          other w
      · exact Checked.of_holds h
      · exact Checked.impossible fun _ => h

/-! ### The ledger's errors of the registration -/

/-- A nonempty linear group on one relation has loss one. -/
private theorem linearGroup_phaseLoss {N : ℕ} (pos : N ≠ 0) :
    phaseLoss (Ledger.group (.linear N) 0) = 1 := by
  simp [Ledger.group, Ledger.GroupKind.len, pos, phaseLoss, Ledger.relationBit,
    Ledger.GroupKind.loss]

/-- **The errors of the registration rows, in order.** The point phase has one node at the
phase loss, left out when the points have no coordinate. The coefficients have one node of loss
one. -/
private theorem registrationRows_errors (records : Ledger.Full.BigintRecords)
    (hG : records.endpoints + 2 * records.classes.length ≠ 0) :
    (ledgerNodes records.registrationEvents).map (·.charge.error) =
      (if coordinates (bigintPointGroups records) = 0 then []
        else [nodeError (phaseLoss (bigintPointGroups records))]) ++ [nodeError 1] := by
  have gathers : Ledger.Full.plainLinear .bigintGathers
      (records.endpoints + 2 * records.classes.length) =
      [.squeeze ⟨.bigintGathers, .plain,
        Ledger.group (.linear (records.endpoints + 2 * records.classes.length)) 0⟩] := by
    unfold Ledger.Full.plainLinear Ledger.Full.draw
    exact ite_eq_right (by simpa [coordinates_group, Ledger.GroupKind.len] using hG)
  have linear := linearGroup_phaseLoss hG
  change (ledgerNodes (Ledger.Full.draw .bigintRegistration (.phase 1)
    (bigintPointGroups records) ++ Ledger.Full.plainLinear .bigintGathers _)).map _ = _
  rw [gathers]
  unfold Ledger.Full.draw
  split
  · change [nodeError (phaseLoss _)] = [nodeError 1]
    rw [linear]
  · change [nodeError (phaseLoss _), nodeError (phaseLoss _)] = [_, nodeError 1]
    rw [linear]

/-- **The ledger's error of the point vector**: the phase loss over the field, or zero when the
vector has no coordinate. -/
theorem registrationRows_root (records : Ledger.Full.BigintRecords) {P G : ℕ}
    (hP : coordinates (bigintPointGroups records) = P)
    (hG : records.endpoints + 2 * records.classes.length = G) (hPos : G ≠ 0) :
    ledgerError records.registrationEvents (bigintRegistrationProtocolSpec P G)
        ⟨.inl ⟨⟩, rfl⟩ =
      if P = 0 then 0 else nodeError (phaseLoss (bigintPointGroups records)) := by
  have errors := registrationRows_errors records (hG ▸ hPos)
  rw [hP] at errors
  unfold ledgerError
  by_cases hP0 : P = 0
  · subst hP0
    rw [ite_eq_left rfl]
    exact ite_eq_left ((subsingleton_vector_iff F128 0).mpr rfl)
  · have wide : ¬ Subsingleton (Fin P → F128) := fun single =>
      hP0 ((subsingleton_vector_iff F128 P).mp single)
    rw [ite_eq_right hP0]
    split
    · exact (wide ‹_›).elim
    · rw [← List.getElem?_map, errors, ite_eq_right hP0]
      rfl

/-- **The ledger's error of the coefficient vector** is one loss over the field, after every
point vector. -/
theorem registrationRows_gathers (records : Ledger.Full.BigintRecords) {P G : ℕ}
    (hP : coordinates (bigintPointGroups records) = P)
    (hG : records.endpoints + 2 * records.classes.length = G) (hPos : G ≠ 0)
    (v : Fin P → F128) :
    errChild oracleRoles (ledgerError records.registrationEvents
      (bigintRegistrationProtocolSpec P G)) v ⟨.inl ⟨⟩, rfl⟩ = nodeError 1 := by
  have errors := registrationRows_errors records (hG ▸ hPos)
  rw [hP] at errors
  have wide : ¬ Subsingleton (Fin G → F128) := fun single =>
    hPos ((subsingleton_vector_iff F128 G).mp single)
  have width := drawWidth_challenge (Fin P → F128)
  unfold errChild ledgerError
  split
  · exact (wide ‹_›).elim
  · rw [← List.getElem?_map, errors]
    change (_ : List ℝ≥0∞)[drawWidth oracleRoles (OraclePos.challenge (Fin P → F128)) + 0]?.getD
      ⊤ = _
    rw [width]
    by_cases hP0 : P = 0
    · subst hP0
      rw [ite_eq_left ((subsingleton_vector_iff F128 0).mpr rfl), ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (mt (subsingleton_vector_iff F128 P).mp hP0), ite_eq_right hP0]
      rfl

/-- **The registration is certified at its ledger rows.** This is `registration_checked` at the
errors of `BigintRecords.registrationEvents`.

Why each premise:
* `hP`, `hG`: the spec's two vectors have the ledger's sizes. For the classes that the shape
  registers, `Bigint.decoded_pointCoordinates` and `Bigint.shapeRegistration_length` give them.
* `hPos`: the coefficient vector is not empty. Every registered class adds two coefficients.
* `hLog`: each class's record exponent is that of some class of the ledger. The phase loss
  covers every such exponent (`Bigint.logRecords_le_registrationLoss`).
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem registration_checkedAt_rows (records : Ledger.Full.BigintRecords) (logT : ℕ)
    (classes : Fin n → ClassRecords O)
    (hValid : ∀ j, ∀ record < (classes j).reduction.live, (classes j).pointer record < 2 ^ logT)
    (advice imm : O.Data → Weight F128) (data : O.Data) {endpoints : ℕ}
    (residuals : Fin endpoints → F128) (other : F128) (classesOk : Bool) (x : X)
    (after : (Fin (pointCoordinates classes) → F128) → (Fin (endpoints + 2 * n) → F128) → T)
    (r : R) (hP : coordinates (bigintPointGroups records) = pointCoordinates classes)
    (hG : records.endpoints + 2 * records.classes.length = endpoints + 2 * n)
    (hPos : endpoints + 2 * n ≠ 0)
    (hLog : ∀ j, ∃ c ∈ records.classes, c.logRecords = (classes j).reduction.logRecords) :
    Checked ((registrationExchange (O := O) (R := R) _ _ classesOk x after).protocol r) data
      ((∀ e, residuals e = 0) ∧ ∀ j, (classes j).MembershipHolds (advice data) (imm data))
      (fun out _ => GathersClose logT classes (splitPoints classes out.1.1.1) advice imm
        data residuals other out.1.1.2)
      (ledgerError records.registrationEvents
        (bigintRegistrationProtocolSpec (pointCoordinates classes) (endpoints + 2 * n))) := by
  refine registration_checked logT classes hValid advice imm data residuals other classesOk
    x after r ?_ fun v => ?_
  · rw [registrationRows_root records hP hG hPos]
    split
    · next hP0 =>
      have hMax : maxPointLength classes = 0 := by
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => ?_)
        exact (Finset.sum_eq_zero_iff.mp hP0 j (Finset.mem_univ j)).le
      rw [hMax, Nat.cast_zero, ENNReal.zero_div]
    · change _ ≤ ((phaseLoss (bigintPointGroups records) : ℕ) : ℝ≥0∞) / Fintype.card F128
      gcongr
      refine Finset.sup_le fun j _ => ?_
      obtain ⟨c, mem, hc⟩ := hLog j
      exact hc ▸ Bigint.logRecords_le_registrationLoss records mem
  · rw [registrationRows_gathers records hP hG hPos]
    change _ ≤ ((1 : ℕ) : ℝ≥0∞) / Fintype.card F128
    rw [Nat.cast_one, one_div]

/-- **The registration of the shape's classes is certified at its ledger rows.** The classes are
those that the shape registers (`Bigint.shapeRegistration`), with the records that
`Bigint.decodedClasses` decodes from `data`. The ledger is the shape's
(`Shape.bigintRecords`). This is `registration_checkedAt_rows` with its size and exponent
premises discharged.

Why `hRegistered`: the shape registers some class. With no class, Rust places no Xbigint record
and runs no registration (`Bigint.Skipped`); every registered class adds two coefficients, so the
coefficient vector is then not empty.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::place_classes` -/
theorem registration_checkedAt_shape (s : Spec.Full.Epoch1.Shape)
    (parts : Spec.Full.Epoch1.BigintRecordParts) (lives : Fin 10 → ℕ)
    (hPos : ∀ j : Fin (shapeRegistration s).length, 0 < ((shapeRegistration s)[j.1]).capacity)
    (hLive : ∀ j : Fin (shapeRegistration s).length,
      ((shapeRegistration s)[j.1]).live lives ≤ ((shapeRegistration s)[j.1]).capacity)
    {logT : ℕ} (pointers : ∀ j : Fin (shapeRegistration s).length,
      PointerLayout O logT ((shapeRegistration s)[j.1]).logRecords)
    (advice imm : O.Data → Weight F128) (data : O.Data) (residuals : Fin parts.endpoints → F128)
    (other : F128) (classesOk : Bool) (x : X)
    (after : (Fin (pointCoordinates (decodedClasses (fun j => (shapeRegistration s)[j.1]) lives
        hPos hLive pointers data)) → F128) →
      (Fin (parts.endpoints + 2 * (shapeRegistration s).length) → F128) → T)
    (r : R) (hRegistered : shapeRegistration s ≠ []) :
    Checked ((registrationExchange (O := O) (R := R) _ _ classesOk x after).protocol r) data
      ((∀ e, residuals e = 0) ∧ ∀ j, (decodedClasses (fun j => (shapeRegistration s)[j.1])
        lives hPos hLive pointers data j).MembershipHolds (advice data) (imm data))
      (fun out _ => GathersClose logT (decodedClasses (fun j => (shapeRegistration s)[j.1])
        lives hPos hLive pointers data) (splitPoints _ out.1.1.1) advice imm data residuals
        other out.1.1.2)
      (ledgerError (s.bigintRecords parts).registrationEvents
        (bigintRegistrationProtocolSpec _ (parts.endpoints + 2 * (shapeRegistration s).length)))
    := by
  refine registration_checkedAt_rows (s.bigintRecords parts) logT _
    (decodedClasses_valid _ lives hPos hLive pointers data) advice imm data residuals other
    classesOk x after r (decoded_pointCoordinates s parts lives hPos hLive pointers data).symm
    (by rw [shapeRegistration_length s parts]; rfl) ?_ fun j => ?_
  · have := List.length_pos_iff.mpr hRegistered
    omega
  · have mem : ((shapeRegistration s)[j.1]).logRecords ∈
        (s.bigintRecords parts).classes.map (·.logRecords) := by
      rw [ledger_logRecords]
      exact List.mem_map_of_mem (List.getElem_mem _)
    obtain ⟨c, hc, eq⟩ := List.mem_map.mp mem
    exact ⟨c, hc, eq⟩

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
