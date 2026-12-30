import BinaryJoltQed.Piop.Stages.M.Front.Cert
import BinaryJoltQed.Piop.Stages.HostedBatchCert
import BinaryJoltQed.Piop.Stages.TableEval

/-!
# The auxiliary member of `spartan.outer`

The integer front ends with one claim per nonterminal level of the exponent forest on the bits of
the auxiliary payload: the value `v_ℓ` of the level is `∑_i w_ℓ(i) A(o_ℓ + i)`, for the level's
weight `w_ℓ`, its table offset `o_ℓ` and the payload bits `A`. Before `spartan.outer` the
verifier draws one coefficient `γ_ℓ` per level (`AuxDraw::new`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs:217-240`). The batch then hosts one
member, `AuxHost` (`reduce.rs:177-211`), that reduces the combined claim
`∑_ℓ γ_ℓ v_ℓ = ∑_s W(s) A(s)`, with `W = ∑_ℓ γ_ℓ w_ℓ(· − o_ℓ)`, over all `n` payload coordinates
in rounds of degree two (`reduce.rs:38`, `reduce.rs:236`). Here `n = 8 + aux_log_rows` with
`aux_log_rows = max(1, log capacity − 8)` (`AuxSource::new` and `AuxSource::variables`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:96-108` and lines 151-153). At the batch
point `q` the prover sends the `PARTIALS = 128` partials `P_b = Ã(b, q_7, …, q_{n-1})`, and the
member's term is `W̃(q) ∑_b eq(q_{0..7}, b) P_b` (`AuxDraw::terminal_in`, `reduce.rs:242-256`,
and `bits_at_in`, `crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs:118-139`;
`PARTIALS` is `crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs:31`). The
partials pass to the separate auxiliary opening (`AuxOpening.lean`).

With a one-level exponent schedule there is no nonterminal level, the front commits no payload,
and Rust draws no coefficient and hosts no member
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:438-449`). The draw is then the
empty stage, and the group has no member and no round.

In Rust the sparse prologue draws first (`SparsePrologue::verify_in`, `stream.rs:415-422`) and
the coefficients `γ` after it, on the same transcript (`stream.rs:442`); the two draws are
separate, and each is a stage here. The hosted members follow the order sparse, auxiliary, then
products (`crates/binary-jolt-verifier/src/verifier/outer.rs:221-240`).

The verifier computes `W̃(q)` from a closed form of each term's weight (`term_weight`,
`reduce.rs:63-168`); the model reads the term with `mleAt q W`, and that the two agree is not
proved here.

## Main definitions

* `AuxClaims`, `AuxClaimsHold`: the claims on the auxiliary tables and their truth.
* `auxWeight`, `auxBit`, `auxCombined`, `auxTrueSum`: the combined weight `W`, the payload bits,
  the combined claim and its true value.
* `auxDrawStage`, `auxDrawTranscript`: the draw of `γ`, empty with one level, and its
  transcript.
* `auxRounds`, `AuxMember`, `auxPartial`, `AuxOpeningClaim`: the member's rounds, the member (none
  with one level), the honest partials and the claim passed to the opening.
* `auxHostGroup`: the member as a hosted group.
* `Rv64imContext.frontAuxClaims`: the auxiliary claims of the front's output.

## Main statements

* `eval_auxDraw`: the verifier of the draw outputs the drawn `γ` and checks nothing.
* `auxDrawStage_cert`, `auxDrawStage_errBound`: the draw is certified with error `1 / |F|`, and
  `0` with one level.
* `cubeSum_auxSummand`: the member's polynomial sums to the true combined claim.
* `mleAt_auxPartial`: the honest partials fold to the payload's value at the batch point.
* `auxHostMemberFacts`: the member facts of the group, for `hostExtend`.
* `auxHostGroup_tailAligned`, `auxHostGroup_rounds`: the group has Rust's shape and
  `8 + aux_log_rows` rounds with two levels or more.
* `Rv64imContext.auxClaimsHold_of_output`: the front's output claims give the auxiliary claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive OracleComp MvPolynomial Matrix
open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open Verifier.Transcript (F128)
open scoped ENNReal

section Multilinear

/-- The multilinear extension of the integer front, `multilinearAt`, is `mleAt`: in
characteristic two `ρ` and `1 − ρ` are the factors `1 + ρ + 1` and `1 + ρ + 0` of `eq`. -/
theorem multilinearAt_eq_mleAt {n : ℕ} (p : Fin n → F128) (t : Fin (2 ^ n) → F128) :
    multilinearAt p t = mleAt p t := by
  refine Finset.sum_congr rfl fun j _ => congrArg (· * t j) (Finset.prod_congr rfl fun k _ => ?_)
  simp only [bits]
  split_ifs
  · rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · rw [add_zero, sub_eq_add_neg, CharTwo.neg_eq, add_comm]

/-- The low seven coordinates of a point, read as `0` past its end. -/
def auxLow {n : ℕ} (q : Fin n → F128) : Fin 7 → F128 :=
  fun i => if h : i.val < n then q ⟨i.val, h⟩ else 0

/-- **The point of partial `b`**: the bits of `b` on the low seven coordinates, `q` above. -/
def auxPartialPoint {n : ℕ} (q : Fin n → F128) (b : Fin (2 ^ 7)) : Fin n → F128 :=
  fun k => if k.val < 7 then (if b.val.testBit k.val then 1 else 0) else q k

/-- **The partials fold to the value at the point**: `∑_b eq(q_{0..7}, b) Ã(b, q_{7..}) = Ã(q)`,
Rust's `bits_at_in` on honest partials. -/
theorem mleAt_fold_partials {n : ℕ} (h7 : 7 ≤ n) (q : Fin n → F128) (A : ℕ → F128) :
    mleAt (auxLow q) (fun b => multilinearAt (auxPartialPoint q b) fun s : Fin (2 ^ n) => A s.val)
      = mleAt q fun s => A s.val := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 7 + m := ⟨n - 7, by omega⟩
  let y : Fin m → F128 := fun i => q (Fin.natAdd 7 i)
  have hq : q = Fin.append (auxLow q) y := by
    funext k
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left, auxLow, dite_eq_left (by omega)]; rfl
    | right i => rw [Fin.append_right]
  have hp (b : Fin (2 ^ 7)) : auxPartialPoint q b = Fin.append (bits b) y := by
    funext k
    induction k using Fin.addCases with
    | left i =>
      simp only [auxPartialPoint, Fin.val_castAdd, i.isLt, ite_true, Fin.append_left, bits]
    | right i =>
      simp only [auxPartialPoint, Fin.val_natAdd, Fin.append_right, y]
      rw [ite_eq_right (by omega)]
  have hA : (fun s : Fin (2 ^ (7 + m)) => A s.val) =
      fun s : Fin (2 ^ (7 + m)) =>
        A ((Tables.slice s 0 7).val + 2 ^ 7 * (Tables.slice s 7 m).val) := by
    funext s
    have hs : s.val / 2 ^ 7 < 2 ^ m := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact s.isLt)
    show A s.val = A (s.val / 2 ^ 0 % 2 ^ 7 + 2 ^ 7 * (s.val / 2 ^ 7 % 2 ^ m))
    rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hs, Nat.mod_add_div]
  simp only [multilinearAt_eq_mleAt, hp]
  rw [hA]
  conv_rhs => rw [hq]
  rw [mleAt_append_slice (auxLow q) y fun a z => A (a.val + 2 ^ 7 * z.val)]
  refine congrArg (mleAt (auxLow q)) (funext fun b => ?_)
  rw [mleAt_append_slice (bits b) y fun a z => A (a.val + 2 ^ 7 * z.val), mleAt_bits]

/-- A sum over `Fin N` of a term that is zero off one index `p` is the term at `p`, if `p < N`. -/
theorem sum_fin_ite_eq {N : ℕ} (p : ℕ) (f : ℕ → F128) :
    ∑ s : Fin N, (if s.val = p then f s.val else 0) = if p < N then f p else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun s => if s = p then f s else 0) N, Finset.sum_ite_eq']
  simp only [Finset.mem_range]

end Multilinear

variable {logBits : ℕ} (levels : ExponentSchedule logBits)

/-! ## The claims and the draw -/

/-- **The claims on the auxiliary tables**, one per nonterminal level, as the front outputs them
(`crates/binary-jolt-verifier/src/bitz/leaves.rs::AuxiliaryEndpoint`). -/
abbrev AuxClaims : Type := (level : Fin levels.nonterminalCount) → AuxiliaryClaim levels level

/-- **The claims on the auxiliary tables hold** of the payload: each value is the weighted sum of
its table's bits. -/
def AuxClaimsHold (claims : AuxClaims levels) (payload : levels.Payload) : Prop :=
  ∀ level, (claims level).HoldsOnTable (levels.tablesOf payload level)

/-- **The combined weight** `W(s) = ∑_ℓ γ_ℓ w_ℓ(s − o_ℓ)` at payload position `s`, zero outside
every table. `crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs:242-256` -/
def auxWeight (claims : AuxClaims levels) (γ : Fin levels.nonterminalCount → F128)
    (position : ℕ) : F128 :=
  ∑ level, γ level * ∑ index,
    if position = tableOffset levels level + index.val then (claims level).weight index else 0

/-- The payload bit at a position, `0` past the payload, as a field element. -/
def auxBit (payload : levels.Payload) (position : ℕ) : F128 :=
  bitValue (levels.payloadBit payload position)

/-- **The combined claim** `∑_ℓ γ_ℓ v_ℓ`, the member's input claim
(`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs:262-269`). -/
def auxCombined (claims : AuxClaims levels) (γ : Fin levels.nonterminalCount → F128) : F128 :=
  ∑ level, γ level * (claims level).value

/-- The true value of the claim of one level: `∑_i w_ℓ(i) A(o_ℓ + i)`. -/
def auxTableValue (claims : AuxClaims levels) (payload : levels.Payload)
    (level : Fin levels.nonterminalCount) : F128 :=
  ∑ index, (claims level).weight index * bitValue (levels.tablesOf payload level index)

/-- **The true combined claim** `∑_ℓ γ_ℓ ∑_i w_ℓ(i) A(o_ℓ + i)`. -/
def auxTrueSum (claims : AuxClaims levels) (γ : Fin levels.nonterminalCount → F128)
    (payload : levels.Payload) : F128 :=
  ∑ level, γ level * auxTableValue levels claims payload level

variable {O : OracleBundle} {In : Type} (claims : In → AuxClaims levels)
  (payloadOf : O.Data → levels.Payload) (Rest : In → O.Data → Prop)

/-- The claims before the draw: the auxiliary claims hold, beside the other claims `Rest`. -/
def AuxDrawPre (x : In) (d : O.Data) : Prop :=
  AuxClaimsHold levels (claims x) (payloadOf d) ∧ Rest x d

/-- The claims after the draw: the combined claim is true, beside `Rest`. -/
def AuxDrawPost (y : WithValue In (Fin levels.nonterminalCount → F128)) (d : O.Data) : Prop :=
  auxCombined levels (claims y.claims) y.value =
    auxTrueSum levels (claims y.claims) y.value (payloadOf d) ∧ Rest y.claims d

/-- **No draw**: with one level the verifier draws nothing, and the coefficients are the empty
vector. -/
def auxSkipDraw : Stage O In (WithValue In (Fin levels.nonterminalCount → F128)) where
  spec := OracleProtocolSpec.done
  script x := outputLine ⟨x, 0⟩
  Pre := AuxDrawPre levels claims payloadOf Rest
  Post := AuxDrawPost levels claims payloadOf Rest
  err _ := 0
  errBound := 0

/-- **The draw of the auxiliary coefficients** `γ ∈ F^{L−1}`, one per nonterminal level, at error
`1 / |F|`; the empty stage with one level.
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs:217-240` (`AuxDraw::new`, the draw at
line 233) and `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:438-449` -/
def auxDrawStage : Stage O In (WithValue In (Fin levels.nonterminalCount → F128)) :=
  if levels.nonterminalCount = 0 then auxSkipDraw levels claims payloadOf Rest
  else drawStage (Fin levels.nonterminalCount → F128) (AuxDrawPre levels claims payloadOf Rest)
    (AuxDrawPost levels claims payloadOf Rest) (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The transcript of the draw of `γ`**: the coefficients `γ` with two levels or more, and the
empty transcript with one level. -/
def auxDrawTranscript (γ : Fin levels.nonterminalCount → F128) :
    OracleTranscript (auxDrawStage levels claims payloadOf Rest).spec :=
  match (motive := ∀ b : Decidable (levels.nonterminalCount = 0), OracleTranscript
      (@ite _ (levels.nonterminalCount = 0) b (auxSkipDraw levels claims payloadOf Rest)
        (drawStage (Fin levels.nonterminalCount → F128) (AuxDrawPre levels claims payloadOf Rest)
          (AuxDrawPost levels claims payloadOf Rest) (Fintype.card F128 : ℝ≥0∞)⁻¹)).spec)
      instDecidableEqNat levels.nonterminalCount 0 with
  | isTrue _ => ⟨⟩
  | isFalse _ => ⟨γ, ⟨⟩⟩

/-- **The verifier of the draw of `γ`.** The verifier draws the coefficients `γ`, one per
nonterminal level, checks nothing, and outputs the claims `x` with `γ`; the committed data does
not change. With one level it draws nothing, and `γ` is the empty vector.
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs:217-240`,
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:437-449` -/
theorem eval_auxDraw (x : In) (d : O.Data) (γ : Fin levels.nonterminalCount → F128) :
    ((auxDrawStage levels claims payloadOf Rest).script x).eval d
        (auxDrawTranscript levels claims payloadOf Rest γ) = ([], ⟨x, γ⟩, d) := by
  unfold auxDrawTranscript auxDrawStage
  cases instDecidableEqNat levels.nonterminalCount 0 with
  | isTrue single =>
    obtain rfl : γ = 0 := funext fun level => (Fin.cast single level).elim0
    rfl
  | isFalse _ => rfl

/-- The empty draw is certified: with zero coefficients both sides of the combined claim are
zero, and with no level the auxiliary claims hold. -/
theorem auxSkipDraw_cert (single : levels.nonterminalCount = 0) :
    (auxSkipDraw levels claims payloadOf Rest).Cert := by
  refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun x d pre => ?_) (fun x d => ?_)
    fun _ => Finset.sum_const_zero.le
  · refine completeAt_output ⟨rfl, ?_, pre.2⟩
    simp only [auxCombined, auxTrueSum, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · exact soundAt_output fun post => ⟨fun level => (Fin.cast single level).elim0, post.2⟩

/-- **The draw of the auxiliary coefficients is certified.** True claims give the true combined
claim at every `γ`. From a false claim of some level, the vector of claimed values differs from
the vector of true values, and a uniform `γ` hides the difference with probability at most
`1 / |F|` (`prob_dot_eq`); a false `Rest` stays false. With one level the stage is empty. -/
theorem auxDrawStage_cert : (auxDrawStage levels claims payloadOf Rest).Cert := by
  unfold auxDrawStage
  split
  next single => exact auxSkipDraw_cert levels claims payloadOf Rest single
  next =>
    refine drawStage_cert (fun x d γ pre => ⟨?_, pre.2⟩) fun x d bad => ?_
    · exact Finset.sum_congr rfl fun level _ => congrArg (γ level * ·) (pre.1 level)
    · refine prob_le_of_not_imp bad (fun _ h => h.2) fun wrong => ?_
      have ne : (fun level => (claims x level).value) ≠
          auxTableValue levels (claims x) (payloadOf d) := fun h => wrong fun level =>
        congrFun h level
      exact (prEvent_mono _ _ (fun γ : Fin levels.nonterminalCount → F128 =>
        γ ⬝ᵥ (fun level => (claims x level).value) =
          γ ⬝ᵥ auxTableValue levels (claims x) (payloadOf d)) fun _ h => h.1).trans
        (prob_dot_eq _ _ ne)

/-- **The error of the draw** is `1 / |F|` with two levels or more and `0` with one. -/
theorem auxDrawStage_errBound : (auxDrawStage levels claims payloadOf Rest).errBound =
    if levels.nonterminalCount = 0 then 0 else (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  unfold auxDrawStage
  split <;> rfl

/-! ## The hosted member -/

/-- **The rounds of the member**: the `n = 8 + aux_log_rows` payload coordinates, and none with
one level. `crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:151-153` -/
def auxRounds : ℕ := if levels.nonterminalCount = 0 then 0 else levels.payloadVariables

/-- **The auxiliary member**: one with two levels or more, none with one. -/
abbrev AuxMember : Type := {_u : Unit // levels.nonterminalCount ≠ 0}

/-- **The honest partial `b`** at the point `q`: the payload's multilinear extension at the bits
of `b` on the low seven coordinates and `q` above, `P_b = Ã(b, q_7, …, q_{n-1})`; it is the
payload oracle's answer at that point, and `0` at a point of the wrong length. -/
def auxPartial (payload : levels.Payload) {n : ℕ} (q : Fin n → F128) (b : Fin (2 ^ 7)) : F128 :=
  if h : n = levels.payloadVariables then
    multilinearAt (fun i => auxPartialPoint q b (Fin.cast h.symm i))
      fun position : Fin (2 ^ levels.payloadVariables) => auxBit levels payload position.val
  else 0

/-- **The claim passed to the auxiliary opening**: the member's point and the partials sent for
it (`AuxCommitted::into_pending`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs:272-286`). -/
structure AuxOpeningClaim where
  /-- The member's point `q`, the batch point of its rounds. -/
  point : Fin (auxRounds levels) → F128
  /-- The `PARTIALS = 128` partials of the member. -/
  partials : AuxMember levels → Fin (2 ^ 7) → F128

/-- **The honest partials fold to the payload's value at the member's point.** -/
theorem mleAt_auxPartial (payload : levels.Payload) {n : ℕ} (e : n = levels.payloadVariables)
    (q : Fin n → F128) :
    mleAt (auxLow q) (auxPartial levels payload q) = mleAt q fun s => auxBit levels payload s.val
    := by
  subst e
  have h7 : 7 ≤ levels.payloadVariables := by unfold ExponentSchedule.payloadVariables; omega
  have partials : auxPartial levels payload q = fun b =>
      multilinearAt (auxPartialPoint q b) fun s => auxBit levels payload s.val :=
    funext fun b => by unfold auxPartial; rw [dite_eq_left rfl]; rfl
  rw [partials]
  exact mleAt_fold_partials h7 q (auxBit levels payload)

variable (gammas : In → Fin levels.nonterminalCount → F128)

/-- **The auxiliary member as a hosted group** of `spartan.outer`. With two levels or more it has
one member over all `n = 8 + aux_log_rows` rounds, each of degree two, whose input claim is the
combined claim `∑_ℓ γ_ℓ v_ℓ` and whose polynomial is `W · A`; the prover sends the 128 partials,
and the term is `W̃(q) ∑_b eq(q_{0..7}, b) P_b`. The output claim is the point and the partials,
true when the partials are the honest ones. With one level it has no member and no round.
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs:177-181` (`AuxHost`), with the
hosted interface at `crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs:183-211` -/
def auxHostGroup : HostedGroup O In (AuxOpeningClaim levels) where
  Member := AuxMember levels
  rounds := auxRounds levels
  window _ := MemberWindow.full
  degree _ := 2
  degree_pos _ := by decide
  deferred := none
  SentOut := AuxMember levels → Fin (2 ^ 7) → F128
  claim x _ := auxCombined levels (claims x) (gammas x)
  term x r sent m := mleAt r (fun s => auxWeight levels (claims x) (gammas x) s.val) *
    mleAt (auxLow r) (sent m)
  makeOutput _ r _ sent _ := ⟨r, sent⟩
  summand x d _ := onePartProd [fun s => auxWeight levels (claims x) (gammas x) s.val,
    fun s => auxBit levels (payloadOf d) s.val]
  honestSent _ r d _ := auxPartial levels (payloadOf d) r
  Pre x d := levels.nonterminalCount ≠ 0 →
    auxCombined levels (claims x) (gammas x) = auxTrueSum levels (claims x) (gammas x) (payloadOf d)
  Post c d := ∀ m, c.partials m = auxPartial levels (payloadOf d) c.point

/-- With two levels or more the member has the payload's rounds. -/
theorem auxRounds_of_ne (h : levels.nonterminalCount ≠ 0) :
    auxRounds levels = levels.payloadVariables :=
  ite_eq_right h

/-- The weighted sum of the payload over its positions is the true combined claim, when the
payload reads zero past its end. -/
theorem sum_auxWeight_mul (claims : AuxClaims levels) (γ : Fin levels.nonterminalCount → F128)
    (A : ℕ → F128) {N : ℕ} (hN : ∀ p, N ≤ p → A p = 0) :
    ∑ s : Fin N, auxWeight levels claims γ s.val * A s.val =
      ∑ level, γ level * ∑ index, (claims level).weight index *
        A (tableOffset levels level + index.val) := by
  simp only [auxWeight, Finset.sum_mul, mul_assoc, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun level _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (γ level * ·) (Finset.sum_congr rfl fun index _ => ?_)
  refine (sum_fin_ite_eq _ fun p => (claims level).weight index * A p).trans ?_
  split_ifs with h
  · rfl
  · rw [hN _ (not_lt.mp h), mul_zero]

/-- **The member's polynomial sums to the true combined claim**: `∑_s W(s) A(s)`, over the
`2^n` payload positions, is `∑_ℓ γ_ℓ ∑_i w_ℓ(i) A(o_ℓ + i)`, since each weight vanishes outside
its table and the payload reads zero past its end. -/
theorem cubeSum_auxSummand (h : levels.nonterminalCount ≠ 0) (claims : AuxClaims levels)
    (γ : Fin levels.nonterminalCount → F128) (payload : levels.Payload) :
    Hosted.cubeSum (onePartProd (n := auxRounds levels)
      [fun s => auxWeight levels claims γ s.val, fun s => auxBit levels payload s.val]) =
      auxTrueSum levels claims γ payload := by
  rw [cubeSum_onePartProd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine (sum_auxWeight_mul levels claims γ _ fun p hp => ?_).trans rfl
  have size : levels.payloadSize = 2 ^ auxRounds levels := by
    rw [auxRounds_of_ne levels h, ExponentSchedule.payloadSize, ite_eq_right h]
  simp only [auxBit, ExponentSchedule.payloadBit, size, dite_eq_right (not_lt.mpr hp), bitValue]
  rfl

/-- **The member's value at the batch point** is the term on the honest partials:
`W̃(q) Ã(q) = W̃(q) ∑_b eq(q_{0..7}, b) P_b`. -/
theorem eval_auxSummand (h : levels.nonterminalCount ≠ 0) (claims : AuxClaims levels)
    (γ : Fin levels.nonterminalCount → F128) (payload : levels.Payload)
    (r : Fin (auxRounds levels) → F128) :
    eval r (onePartProd [fun s => auxWeight levels claims γ s.val,
      fun s => auxBit levels payload s.val]) =
      mleAt r (fun s => auxWeight levels claims γ s.val) *
        mleAt (auxLow r) (auxPartial levels payload r) := by
  rw [eval_onePartProd, mleAt_auxPartial levels _ (auxRounds_of_ne levels h)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- **The member facts of the auxiliary group**, in the form `hostExtend_memberFacts` asks: the
polynomial has degree at most two in each variable, the input claim holds exactly when it is the
polynomial's sum, the honest partials give the member's value as its term, and true output claims
are exactly the honest partials. -/
theorem auxHostMemberFacts : (auxHostGroup levels claims payloadOf gammas).MemberFacts := by
  refine Batch.MemberFacts.ofHonest _ rfl (fun x d => ?_) (fun x d r β sent residual => ?_)
    (fun x d m k => degreeOf_onePartProd_le _ k) fun x d r m => ?_
  · exact ⟨fun pre m => (pre m.2).trans (cubeSum_auxSummand levels m.2 _ _ _).symm,
      fun eq h => (eq ⟨(), h⟩).trans (cubeSum_auxSummand levels h _ _ _)⟩
  · exact ⟨fun h m => by subst h; rfl, fun h => funext h⟩
  · exact (eval_auxSummand levels m.2 _ _ _ r).symm

/-- **The group has Rust's shape**: its one member spans all its rounds. -/
theorem auxHostGroup_tailAligned : (auxHostGroup levels claims payloadOf gammas).TailAligned where
  suffix _ _ := Nat.add_comm _ _
  longest := by
    change auxRounds levels = Finset.univ.sup fun _ : AuxMember levels => auxRounds levels
    by_cases h : levels.nonterminalCount = 0
    · have empty : (Finset.univ : Finset (AuxMember levels)) = ∅ :=
        Finset.univ_eq_empty_iff.mpr ⟨fun m => m.2 h⟩
      rw [empty, Finset.sup_empty, auxRounds, ite_eq_left h]
      rfl
    · have full : (Finset.univ : Finset (AuxMember levels)) = {⟨(), h⟩} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun _ _ => Subtype.ext rfl⟩
      rw [full, Finset.sup_singleton]

/-- **The member's rounds** are `8 + aux_log_rows`, `aux_log_rows = max(1, log capacity − 8)`,
with two levels or more (`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:96-108`). They
can exceed the native `6 + log T` rounds of `spartan.outer`. -/
theorem auxHostGroup_rounds (h : levels.nonterminalCount ≠ 0) :
    (auxHostGroup levels claims payloadOf gammas).rounds =
      8 + max 1 (Planner.auxiliaryLog levels - 8) :=
  auxRounds_of_ne levels h

/-! ## The front's auxiliary claims -/

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The auxiliary claims of the integer front's output**: the normalized claim of each
nonterminal level, rebuilt from the leaf split
(`crates/binary-jolt-verifier/src/bitz/front.rs::IntegerFront`). -/
def frontAuxClaims (y : ctx.front.Stage × ctx.front.Split) : AuxClaims ctx.front.levels :=
  (ctx.front.claims y.2).normalized.auxiliary

/-- **The front's output claims give the auxiliary claims** on the committed payload. -/
theorem auxClaimsHold_of_output {y : ctx.front.Stage × ctx.front.Split}
    {e : ctx.front.extended.Data} (h : (y, e) ∈ ctx.front.outputLanguage) :
    AuxClaimsHold ctx.front.levels (ctx.frontAuxClaims y) e.2 :=
  h.2.2.2.2

end Rv64imContext

end BinaryJoltQed.Piop.Stages
