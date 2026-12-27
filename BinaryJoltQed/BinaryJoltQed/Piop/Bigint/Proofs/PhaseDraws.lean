import BinaryJoltQed.Piop.Bigint.Proofs.MembershipDraw
import BinaryJoltQed.Piop.Ledger.Defs.Full.Schedule
import BinaryJoltQed.Spec.Full.Epoch1.ListFacts

/-!
# The Xbigint membership draws in Rust's draw shape

Rust's `RegisteredBigint::register` makes two draws for the membership gathers.

* The `BigintRegistration` phase draws, in one phase, $m_j$ scalars per class, in class order.
  Rust makes one scalar call per coordinate
  (`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::point_scalars`) and prices the
  phase once. Here the phase is one vector draw of all the coordinates. The values agree by
  `Verifier.Transcript.FS.runReplay_scalarDraws_bind` on the replay, and by
  `Verifier.Transcript.scalarDrawsMatchVector` on the duplex. Each point enters its own relation.
* Then Rust draws one plain coefficient per native endpoint, and then $\gamma_A$, $\gamma_I$ per
  class, in class order. These draws are back to back. The ledger and the spec read them as one
  vector of $E + 2n$ coefficients.

`Proofs/MembershipDraw.lean` drew each class point as its own challenge. This file restates its
two certificates over these two vectors.

The point vector has error $\max_j m_j / q$ (`registrationPoints_checked`). A false class makes
its own point close its sums with probability at most $m_j / q$. The other coordinates are
independent of that point (`prob_splitPoints_eq`). The ledger charges the phase loss, and that
is at least every $m_j$ (`logRecords_le_registrationLoss`). So the ledger covers the error.

The coefficient vector has error $1/q$ (`gatherCoefficients_checked`). Its state is that every
native endpoint closes and every class's sums close. Rust binds each native endpoint value to
the RAM only through this draw. The router's sum is affine in all $E + 2n$ coefficients: the
endpoint residuals and the class defects are its slopes. If one of them is nonzero, the sum
closes on at most a $1/q$ share of the vectors. The ledger charges loss 1 for this plain draw.

## What stays a parameter

The endpoint residuals `residuals` are a parameter of `GathersClose` and of
`gatherCoefficients_checked`. No definition here builds them from Rust's native endpoints
(`crates/binary-jolt-verifier/src/bitz/leaves.rs::BigintNativeEndpoint`). So a caller
that passes zero residuals meets the endpoint conjunct of the start state trivially. The
definition that builds them should reuse `Keccak.Link.Endpoint` and `Endpoint.residual`, as
`Keccak.Link.ramEndpoints` does for the Keccak endpoints.

## Main statements

* `splitPoints`, `splitGammas`: the class points and coefficients inside Rust's two vectors.
* `GathersClose`: the router's sum closes at Rust's coefficient vector.
* `registrationPoints_checked`: the certificate of the registration phase.
* `gatherCoefficients_checked`: the certificate of the gather coefficients.
* `logRecords_le_registrationLoss`: the ledger's phase loss covers each class's point length.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Interaction OracleComp Verifier.Transcript
open scoped ENNReal
open VirtualOperands (Weight)
open Router.Slots (Checked Errors)

variable {O : OracleBundle} {n : ℕ}

/-! ### The registration phase -/

/-- **The length of the registration vector**: the sum of the class record exponents. -/
abbrev pointCoordinates (classes : Fin n → ClassRecords O) : ℕ :=
  ∑ j, (classes j).reduction.logRecords

/-- **The longest class point**: $\max_j m_j$, the loss of the registration phase. -/
def maxPointLength (classes : Fin n → ClassRecords O) : ℕ :=
  Finset.univ.sup fun j => (classes j).reduction.logRecords

/-- **The class points inside the registration vector.** Class $j$ reads the $m_j$ coordinates
after those of the classes before it.

How to read it: `finSigmaFinEquiv_apply` gives the offset of class $j$ as the sum of the earlier
lengths. Rust draws each point with `point_scalars` in class order.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def splitPoints (classes : Fin n → ClassRecords O) :
    (Fin (pointCoordinates classes) → F128) ≃
      ((j : Fin n) → Fin (classes j).reduction.logRecords → F128) :=
  (Equiv.arrowCongr finSigmaFinEquiv.symm (Equiv.refl F128)).trans
    (Equiv.piCurry fun _ _ => F128)

/-- Coordinate $i$ of class $j$'s point is coordinate `finSigmaFinEquiv ⟨j, i⟩` of the vector. -/
theorem splitPoints_apply (classes : Fin n → ClassRecords O)
    (v : Fin (pointCoordinates classes) → F128) (j : Fin n)
    (i : Fin (classes j).reduction.logRecords) :
    splitPoints classes v j i = v (finSigmaFinEquiv ⟨j, i⟩) := rfl

/-- **One class point of a uniform registration vector is uniform.** An event that reads only
class $j$'s point has the same probability as over a uniform point of length $m_j$. -/
theorem prob_splitPoints_eq (classes : Fin n → ClassRecords O) (j : Fin n)
    (event : (Fin (classes j).reduction.logRecords → F128) → Prop) :
    Pr{let v ← $ᵗ (Fin (pointCoordinates classes) → F128)}[event (splitPoints classes v j)] =
      Pr{let u ← $ᵗ (Fin (classes j).reduction.logRecords → F128)}[event u] := by
  classical
  let : SampleableType ((k : Fin n) → Fin (classes k).reduction.logRecords → F128) :=
    SampleableType.ofFintype _
  let : SampleableType ((k : { k // k ≠ j }) → Fin (classes k).reduction.logRecords → F128) :=
    SampleableType.ofFintype _
  refine (SampleableType.prEvent_uniformSample_equiv (splitPoints classes)
    (fun w => event (w j))).trans ?_
  refine (SampleableType.prEvent_uniformSample_equiv
    (Equiv.piSplitAt j fun k => Fin (classes k).reduction.logRecords → F128)
    (fun z => event z.1)).trans ?_
  exact SampleableType.prEvent_uniformSample_fst event

/-- **A false class survives the registration phase with probability at most $\max_j m_j/q$.**
It suffices that one class's membership fails. That class's own point then closes its sums
rarely.

Why the premise: `hValid` says every live record of every class points inside the trace. -/
theorem prob_registrationPoints_le (logT : ℕ) (classes : Fin n → ClassRecords O)
    (advice imm : Weight F128)
    (hValid : ∀ j, ∀ record < (classes j).reduction.live, (classes j).pointer record < 2 ^ logT)
    (hFalse : ¬ ∀ j, (classes j).MembershipHolds advice imm) :
    Pr{let v ← $ᵗ (Fin (pointCoordinates classes) → F128)}[
      ∀ j, (classes j).SumsClose logT advice imm (splitPoints classes v j)] ≤
      (maxPointLength classes : ℝ≥0∞) / Fintype.card F128 := by
  obtain ⟨j, hj⟩ := not_forall.mp hFalse
  calc Pr{let v ← $ᵗ (Fin (pointCoordinates classes) → F128)}[
        ∀ j, (classes j).SumsClose logT advice imm (splitPoints classes v j)]
      ≤ Pr{let v ← $ᵗ (Fin (pointCoordinates classes) → F128)}[
          (classes j).SumsClose logT advice imm (splitPoints classes v j)] :=
        prEvent_mono_of_support _ _ _ fun _ _ h => h j
    _ = Pr{let u ← $ᵗ (Fin (classes j).reduction.logRecords → F128)}[
          (classes j).SumsClose logT advice imm u] :=
        prob_splitPoints_eq classes j _
    _ ≤ ((classes j).reduction.logRecords : ℝ≥0∞) / Fintype.card F128 :=
        (classes j).prob_sumsClose_le logT advice imm (hValid j) hj
    _ ≤ (maxPointLength classes : ℝ≥0∞) / Fintype.card F128 := by
        gcongr
        exact Finset.le_sup (f := fun j => (classes j).reduction.logRecords) (Finset.mem_univ j)

/-- **The registration phase is checked.** The verifier draws the registration vector, then runs
the rest `k`. Suppose each continuation is checked from "every class's sums close at its point".
Then the whole is checked from "every class's membership holds". The error is $\max_j m_j/q$.

How to read it: `price` names that error. `children` is the certificate of the rest. The class
points are `splitPoints classes v`.

Why the premise: `hValid` says every live record of every class points inside the trace.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem registrationPoints_checked (logT : ℕ) (classes : Fin n → ClassRecords O)
    (advice imm : Weight F128)
    (hValid : ∀ j, ∀ record < (classes j).reduction.live, (classes j).pointer record < 2 ^ logT)
    {M : OracleBundle} {A : Type} {tail : OracleProtocolSpec} [Choreo.HasUniformChallenges tail]
    {k : (Fin (pointCoordinates classes) → F128) → Choreo .oracle (.base O) M Unit Unit A tail}
    {data : O.Data} {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (Fin (pointCoordinates classes) → F128) tail)}
    (price : err ⟨.inl ⟨⟩, rfl⟩ = (maxPointLength classes : ℝ≥0∞) / Fintype.card F128)
    (children : ∀ v, Checked (k v) data
      (∀ j, (classes j).SumsClose logT advice imm (splitPoints classes v j)) post
      (errChild oracleRoles err v)) :
    Checked (.challenge _ k) data (∀ j, (classes j).MembershipHolds advice imm) post err := by
  refine Checked.draw _ (fun bad => ?_) children
  rw [price]
  exact prob_registrationPoints_le logT classes advice imm hValid bad

/-! ### The gather coefficients -/

/-- **The gather coefficients inside Rust's coefficient vector**: first the $E$ endpoint
coefficients, then $\gamma_A$ and $\gamma_I$ of each class in class order.

How to read it: `splitGammas_snd_apply` places $\gamma_j(s)$ at index $E + 2j + s$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def splitGammas (endpoints n : ℕ) :
    (Fin (endpoints + 2 * n) → F128) ≃ (Fin endpoints → F128) × (Fin n → Fin 2 → F128) :=
  (Fin.appendEquiv endpoints (2 * n)).symm.trans
    (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.arrowCongr ((finCongr (Nat.mul_comm 2 n)).trans finProdFinEquiv.symm)
        (Equiv.refl F128)).trans (Equiv.curry _ _ _)))

/-- Endpoint coefficient $e$ is coordinate $e$ of the vector. -/
theorem splitGammas_fst_apply (endpoints n : ℕ) (v : Fin (endpoints + 2 * n) → F128)
    (e : Fin endpoints) :
    (splitGammas endpoints n v).1 e = v (Fin.castAdd (2 * n) e) := rfl

/-- $\gamma_j(s)$ is coordinate $E + 2j + s$ of the vector: Rust's draw order. -/
theorem splitGammas_snd_apply (endpoints n : ℕ) (v : Fin (endpoints + 2 * n) → F128)
    (j : Fin n) (s : Fin 2) :
    (splitGammas endpoints n v).2 j s = v ⟨endpoints + (2 * j + s), by omega⟩ := by
  simp only [splitGammas, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    Equiv.curry_apply, Fin.appendEquiv, Equiv.coe_fn_symm_mk]
  refine congrArg v (Fin.ext ?_)
  simp [finProdFinEquiv, Fin.natAdd]
  omega

/-- **The router's sum closes at Rust's coefficient vector.** Endpoint $e$ adds $c_e\, r_e$,
where $c_e$ is its coefficient and $r_e$ its residual. The membership gathers add their
residuals at $\gamma_A$, $\gamma_I$. The sum with `other` is zero.

How to read it: `residuals e` is the residual of native endpoint $e$ in its RAM gather: the
RAM pairing of its registered weights minus its claimed value. It is zero exactly when the
endpoint's value is the RAM's. Rust adds $c_e$ times the value and the weights of endpoint $e$
to the `RamPre` or `RamPost` gather. `other` is the residual of the rest of the router. Both
are fixed before the draw.

`residuals` is a parameter: no definition here builds it from Rust's native endpoints
(`crates/binary-jolt-verifier/src/bitz/leaves.rs::BigintNativeEndpoint`). A caller that
passes zero residuals meets the endpoint part trivially.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def GathersClose (logT : ℕ) (classes : Fin n → ClassRecords O)
    (taus : ∀ j, Fin (classes j).reduction.logRecords → F128) (advice imm : O.Data → Weight F128)
    (data : O.Data) {endpoints : ℕ} (residuals : Fin endpoints → F128) (other : F128)
    (v : Fin (endpoints + 2 * n) → F128) : Prop :=
  MembershipGathersClose logT classes taus advice imm data
    ((∑ e, (splitGammas endpoints n v).1 e * residuals e) + other) (splitGammas endpoints n v).2

/-- **A false endpoint makes its linear form vanish rarely**: at most $1/q$ over uniform
endpoint coefficients, whatever the constant `other`. -/
theorem prob_endpoints_le {endpoints : ℕ} (residuals : Fin endpoints → F128) (other : F128)
    (bad : ¬ ∀ e, residuals e = 0) :
    Pr{let c ← $ᵗ (Fin endpoints → F128)}[(∑ e, c e * residuals e) + other = 0] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  obtain ⟨e, he⟩ := not_forall.mp bad
  let f : (Fin endpoints → F128) → F128 := fun c => (∑ e, c e * residuals e) + other
  have hf0 : f 0 = other := by
    simp only [f, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hfe : f (Pi.single e 1) = residuals e + other := by
    simp only [f]
    rw [Finset.sum_eq_single e (fun e' _ he' => by rw [Pi.single_eq_of_ne he', zero_mul])
      (fun h => absurd (Finset.mem_univ e) h), Pi.single_eq_same, one_mul]
  refine Memory.Read.prob_affine_zero f (fun x y t => ?_) fun hAll => he ?_
  · rw [hf0]
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  · have h0 := hAll 0
    have h1 := hAll (Pi.single e 1)
    rw [hf0] at h0
    rwa [hfe, h0, add_zero] at h1

/-- **One false endpoint or one false class makes the router's sum close rarely**, at most $1/q$
over Rust's coefficient vector.

How to read it: if some class's sums miss, the class coefficients alone give the bound, for
every value of the endpoint coefficients. Otherwise the class terms vanish, some endpoint
residual is nonzero, and the endpoint coefficients give the bound. -/
theorem prob_gatherCoefficients_le (logT : ℕ) (classes : Fin n → ClassRecords O)
    (taus : ∀ j, Fin (classes j).reduction.logRecords → F128) (advice imm : O.Data → Weight F128)
    (data : O.Data) {endpoints : ℕ} (residuals : Fin endpoints → F128) (other : F128)
    (bad : ¬ ((∀ e, residuals e = 0) ∧
      ∀ j, (classes j).SumsClose logT (advice data) (imm data) (taus j))) :
    Pr{let v ← $ᵗ (Fin (endpoints + 2 * n) → F128)}[
      GathersClose logT classes taus advice imm data residuals other v] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  refine (SampleableType.prEvent_uniformSample_equiv (splitGammas endpoints n)
    (fun z => MembershipGathersClose logT classes taus advice imm data
      ((∑ e, z.1 e * residuals e) + other) z.2)).trans_le ?_
  by_cases hClasses : ∀ j, (classes j).SumsClose logT (advice data) (imm data) (taus j)
  · have hEvent : (fun z : (Fin endpoints → F128) × (Fin n → Fin 2 → F128) =>
        MembershipGathersClose logT classes taus advice imm data
          ((∑ e, z.1 e * residuals e) + other) z.2) =
        fun z => (∑ e, z.1 e * residuals e) + other = 0 := by
      funext z
      have hZero (j : Fin n) := ((classes j).defects_eq_zero_iff _ _ _ _).mpr (hClasses j)
      rw [membershipGathersClose_iff]
      simp only [hZero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    rw [hEvent, SampleableType.prEvent_uniformSample_fst
      (fun c : Fin endpoints → F128 => (∑ e, c e * residuals e) + other = 0)]
    exact prob_endpoints_le residuals other fun h => bad ⟨h, hClasses⟩
  · exact SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun x =>
      prob_membershipGathersClose_le logT classes taus advice imm data
        ((∑ e, x e * residuals e) + other) (not_forall.mp hClasses)

/-- **The gather coefficients are checked.** The verifier draws Rust's coefficient vector, then
runs the rest `k`. Suppose each continuation is checked from "the router's sum closes". Then
the whole is checked from "every native endpoint closes and every class's membership sums
close". The error is $1/q$.

How to read it: `price` names that error. `residuals` are the residuals of the native RAM
endpoints, as in `GathersClose`. Rust binds each endpoint value to the RAM only through this
draw, so the state names both the endpoints and the classes. `other` is the residual of the
rest of the router.

`residuals` is a parameter of the theorem: no definition here builds it from Rust's native
endpoints (`crates/binary-jolt-verifier/src/bitz/leaves.rs::BigintNativeEndpoint`). So a
caller that passes zero residuals meets the closing conjunct `∀ e, residuals e = 0` trivially.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem gatherCoefficients_checked (logT : ℕ) (classes : Fin n → ClassRecords O)
    (taus : ∀ j, Fin (classes j).reduction.logRecords → F128) (advice imm : O.Data → Weight F128)
    (data : O.Data) {endpoints : ℕ} (residuals : Fin endpoints → F128) (other : F128)
    {M : OracleBundle} {A : Type} {tail : OracleProtocolSpec} [Choreo.HasUniformChallenges tail]
    {k : (Fin (endpoints + 2 * n) → F128) → Choreo .oracle (.base O) M Unit Unit A tail}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (Fin (endpoints + 2 * n) → F128) tail)}
    (price : err ⟨.inl ⟨⟩, rfl⟩ = (Fintype.card F128 : ℝ≥0∞)⁻¹)
    (children : ∀ v, Checked (k v) data
      (GathersClose logT classes taus advice imm data residuals other v) post
      (errChild oracleRoles err v)) :
    Checked (.challenge _ k) data
      ((∀ e, residuals e = 0) ∧
        ∀ j, (classes j).SumsClose logT (advice data) (imm data) (taus j)) post err := by
  refine Checked.draw _ (fun bad => ?_) children
  rw [price]
  exact prob_gatherCoefficients_le logT classes taus advice imm data residuals other bad

/-! ### The ledger's price of the registration phase -/

/-- **A phase's loss covers each of its groups**: the loss of a group is at most the loss of
any phase that draws it in some relation. -/
theorem loss_le_phaseLoss {groups : List Ledger.ChallengeGroup} {g : Ledger.ChallengeGroup}
    (hg : g ∈ groups) {relation : ℕ} (hRelation : relation ∈ g.relations) :
    g.kind.loss ≤ Ledger.phaseLoss groups := by
  classical
  have hBit : Ledger.relationBit relation ∈
      (groups.flatMap fun g => g.relations.map Ledger.relationBit).dedup :=
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hRelation⟩)
  have hNonempty : ¬ (groups.flatMap fun g => g.relations.map Ledger.relationBit).dedup.isEmpty :=
    fun h => by simp [List.isEmpty_iff.mp h] at hBit
  simp only [Ledger.phaseLoss, hNonempty]
  refine le_trans ?_ (ListFacts.le_foldr_max (List.mem_map_of_mem hBit))
  exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨hg, decide_eq_true (List.mem_map_of_mem hRelation)⟩))

/-- **The ledger covers each class point.** The registration phase of the ledger charges at least
$m$ for every occupied class with point length $m$. So it charges at least $\max_j m_j$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem logRecords_le_registrationLoss (records : Ledger.Full.BigintRecords)
    {bigint : Ledger.Full.BigintClass} (hMem : bigint ∈ records.classes) :
    bigint.logRecords ≤ Ledger.phaseLoss (records.classes.zipIdx.flatMap fun (bigint, relation) =>
      Ledger.group (.point bigint.logRecords) relation) := by
  rcases Nat.eq_zero_or_pos bigint.logRecords with hZero | hPos
  · omega
  obtain ⟨relation, hRelation⟩ := List.mem_iff_getElem?.mp hMem
  have hPair : (bigint, relation) ∈ records.classes.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr hRelation
  have hGroup : (⟨.point bigint.logRecords, [relation]⟩ : Ledger.ChallengeGroup) ∈
      records.classes.zipIdx.flatMap fun (bigint, relation) =>
        Ledger.group (.point bigint.logRecords) relation :=
    List.mem_flatMap.mpr ⟨(bigint, relation), hPair, by
      simp [Ledger.group, Ledger.GroupKind.len, hPos.ne']⟩
  exact loss_le_phaseLoss hGroup (List.mem_singleton_self relation)

end BinaryJoltQed.Piop.Bigint
