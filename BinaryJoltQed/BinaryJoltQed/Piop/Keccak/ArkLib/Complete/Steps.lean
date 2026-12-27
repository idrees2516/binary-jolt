import BinaryJoltQed.Piop.Keccak.ArkLib.Statements

/-!
# Completeness steps of the Keccak GKR

These lemmas show that single steps of a Choreo script keep a completeness relation. A step is
a sum-check round, a challenge or a plain message. Binds and fixed inputs compose them.

## Main results

* `complete_bind`: two steps compose when the first output feeds the second.
* `sumcheckRounds_complete`: the sum-check rounds of any degree keep a relation of this form.
* `drawChallenge_complete`, `sendValues_complete`: one challenge, and one plain message.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction OracleComp Choreo

/-! ### Composition with statement-dependent scripts -/

section Glue

variable {In Mid Out : OracleBundle} {A M T : Type} {p₁ p₂ : OracleProtocolSpec}

/-- **Weakening.** A complete script stays complete from a smaller input relation to a larger
output relation. -/
theorem complete_mono {s : A → Choreo .oracle (.base In) Out Unit Unit T p₁}
    {relIn relIn' : Set ((A × In.Data) × Unit)} {relOut relOut' : Set ((T × Out.Data) × Unit)}
    (hs : PerfectlyComplete s relIn relOut) (hin : relIn' ⊆ relIn) (hout : relOut ⊆ relOut') :
    PerfectlyComplete s relIn' relOut' := fun stmt w h obs hobs =>
  ⟨(hs stmt w (hin h) obs hobs).1, hout (hs stmt w (hin h) obs hobs).2⟩

/-- **A script at a known input.** Suppose the input relation fixes the statement to `a`. If
`s` is complete, so is the script that ignores its input and runs `s a`. -/
theorem complete_fix {s : A → Choreo .oracle (.base In) Out Unit Unit T p₁} (a : A)
    {relIn : Set ((A × In.Data) × Unit)} {relOut : Set ((T × Out.Data) × Unit)}
    (ha : ∀ x ∈ relIn, x.1.1 = a) (hs : PerfectlyComplete s relIn relOut) :
    PerfectlyComplete (fun _ : A => s a) relIn relOut := by
  rintro ⟨b, d⟩ w hin
  obtain rfl : b = a := ha _ hin
  exact hs (b, d) w hin

/-- **A script chosen by its input.** On input `a` the script `t a` runs. It is complete when, for
each `a`, the script `t a` is complete from the inputs equal to `a`. -/
theorem complete_diag {t : A → Choreo .oracle (.base In) Out Unit Unit T p₁}
    {relIn : Set ((A × In.Data) × Unit)} {relOut : Set ((T × Out.Data) × Unit)}
    (h : ∀ a, PerfectlyComplete (fun _ : A => t a) {x | x.1.1 = a ∧ x ∈ relIn} relOut) :
    PerfectlyComplete (fun a => t a) relIn relOut := by
  rintro ⟨a, d⟩ w hin
  exact h a (a, d) w ⟨rfl, hin⟩

/-- **Composition with statement-dependent parts.** On input `a` the script `t a` runs, then the
continuation `k a`. Each part may depend on `a`, and so may the relation `relMid a` between them. -/
theorem complete_bind {t : A → Choreo .oracle (.base In) Mid Unit Unit M p₁}
    {k : A → M → Choreo .oracle (.base Mid) Out Unit Unit T p₂}
    {relIn : Set ((A × In.Data) × Unit)} {relMid : A → Set ((M × Mid.Data) × Unit)}
    {relOut : Set ((T × Out.Data) × Unit)}
    (h₁ : ∀ a, PerfectlyComplete (fun _ : A => t a) {x | x.1.1 = a ∧ x ∈ relIn} (relMid a))
    (h₂ : ∀ a, PerfectlyComplete (k a) (relMid a) relOut) :
    PerfectlyComplete (fun a => (t a).bind (k a)) relIn relOut :=
  complete_diag (t := fun a => (t a).bind (k a)) fun a => PerfectlyComplete.bind (h₁ a) (h₂ a)

/-- **A script on a fixed input.** Let `s` be complete from a relation that holds at `c`. Then the
script that ignores its input and runs `s c` is complete. -/
theorem complete_const {s : M → Choreo .oracle (.base In) Out Unit Unit T p₁} (c : M)
    {relIn : Set ((A × In.Data) × Unit)} {relMid : Set ((M × In.Data) × Unit)}
    {relOut : Set ((T × Out.Data) × Unit)}
    (hc : ∀ a d, ((a, d), ()) ∈ relIn → ((c, d), ()) ∈ relMid)
    (hs : PerfectlyComplete s relMid relOut) :
    PerfectlyComplete (fun _ : A => s c) relIn relOut :=
  fun stmt w h => hs (c, stmt.2) w (hc stmt.1 stmt.2 h)

end Glue

variable {F : Type} [Field F]

/-! ### Sum-check rounds -/

section Rounds

variable {B : OracleBundle} {M : Type} {n : ℕ} (step : Fin n → M → F → F → F)
  (honest : B.Data → Fin n → (Fin n → F) → M)

/-- The running value after the honest rounds from round `i` on, at the challenges `r`. -/
def honestFoldFrom (d : B.Data) (r : Fin n → F) (i : ℕ) (value : F) : F :=
  ((List.finRange n).drop i).foldl
    (fun current j => step j (honest d j (prefixOf r j.val)) (r j) current) value

/-- One honest round advances `honestFoldFrom` by one round. -/
theorem honestFoldFrom_succ (d : B.Data) (r : Fin n → F) (i : Fin n) (value : F) :
    honestFoldFrom step honest d r i.val value =
      honestFoldFrom step honest d r (i.val + 1)
        (step i (honest d i (prefixOf r i.val)) (r i) value) := by
  unfold honestFoldFrom
  rw [List.drop_eq_getElem_cons (by simp)]
  simp

/-- After the last round nothing remains to fold. -/
theorem honestFoldFrom_last (d : B.Data) (r : Fin n → F) (value : F) :
    honestFoldFrom step honest d r n value = value := by
  rw [honestFoldFrom, List.drop_of_length_le (by simp)]
  rfl

/-- The relation before round `i`. The point is zero from coordinate `i` on. Every completion `r`
of the point leads, by the honest rounds, to a value that satisfies `Good`. -/
def roundsInvariant (Good : B.Data → (Fin n → F) → F → Prop) (i : ℕ) :
    Set ((((Fin n → F) × F) × B.Data) × Unit) :=
  {x | (∀ j : Fin n, i ≤ j.val → x.1.1.1 j = 0) ∧
    ∀ r : Fin n → F, (∀ j : Fin n, j.val < i → r j = x.1.1.1 j) →
      Good x.1.2 r (honestFoldFrom step honest x.1.2 r i x.1.1.2)}

/-- Let the point be zero from coordinate `i` on, and let `r` agree with it below `i`. Then the
point is the prefix of `r` of length `i`. -/
theorem prefixOf_eq_point {point r : Fin n → F} {i : ℕ}
    (hzero : ∀ j : Fin n, i ≤ j.val → point j = 0)
    (hr : ∀ j : Fin n, j.val < i → r j = point j) : prefixOf r i = point := by
  funext j
  unfold prefixOf
  split_ifs with h
  · exact hr j h
  · exact (hzero j (Nat.le_of_not_lt h)).symm

/-- **One sum-check round is complete.** It keeps `roundsInvariant` from round `i` to `i + 1`. -/
theorem sumcheckRound_complete (Good : B.Data → (Fin n → F) → F → Prop) (i : Fin n) :
    PerfectlyComplete (sumcheckRound B step honest i) (roundsInvariant step honest Good i)
      (roundsInvariant step honest Good (i.val + 1)) := by
  rintro ⟨⟨point, value⟩, d⟩ w ⟨hzero, hgood⟩ obs hobs
  simp only [jointRun, sumcheckRound, withInputOracles, jointRunAux_send, liftUnif_pure, pure_bind,
    jointRunAux_challenge, jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    VerifierComp.eval_monadPure, OracleMap.weaken, PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply, List.all_nil, Bool.and_true, ite_true, support_simulateQ_liftChalMessage,
    support_drawRootChal, Set.mem_univ, true_and] at hobs
  obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hobs
  refine ⟨rfl, fun j hj => ?_, fun r hr => ?_⟩
  · dsimp only at hj ⊢
    rw [Function.update_of_ne (fun h => by rw [h] at hj; omega)]
    exact hzero j (by omega)
  · dsimp only at hr ⊢
    have hri : r i = x := by simpa using hr i (by simp)
    have hbelow : ∀ j : Fin n, j.val < i.val → r j = point j := fun j hj => by
      rw [hr j (by omega), Function.update_of_ne (fun h => by rw [h] at hj; omega)]
    have hstart := hgood r hbelow
    rw [honestFoldFrom_succ, prefixOf_eq_point hzero hbelow, hri] at hstart
    exact hstart

/-- **The `n` sum-check rounds are complete.** Suppose every completion `r` of the rounds leads
from the start value, by the honest rounds, to a value that satisfies `Good`. Then the output
point and value satisfy `Good`. -/
theorem sumcheckRounds_complete (Good : B.Data → (Fin n → F) → F → Prop) :
    PerfectlyComplete (sumcheckRounds B n step honest)
      {x | ∀ r : Fin n → F, Good x.1.2 r
        (foldRounds (fun k current => step k (honest x.1.2 k (prefixOf r k.val)) (r k) current)
          x.1.1)}
      {x | Good x.1.2 x.1.1.1 x.1.1.2} := by
  rintro ⟨start, d⟩ w h
  refine PerfectlyComplete.repeatUp n (roundsInvariant step honest Good)
    (fun i => sumcheckRound_complete step honest Good i) ?_ (((0 : Fin n → F), start), d) w
    ⟨fun _ _ => rfl, fun r _ => h r⟩
  rintro ⟨⟨point, value⟩, d⟩ w ⟨-, hgood⟩ obs hobs
  simp only [jointRun, withInputOracles] at hobs
  obtain rfl := OracleComp.eq_of_mem_support_pure _ hobs
  refine ⟨rfl, ?_⟩
  have hend := hgood point fun _ _ => rfl
  rw [honestFoldFrom_last] at hend
  exact hend

end Rounds

/-! ### Challenges and plain messages -/

section Moves

variable {B : OracleBundle} {S : Type}

/-- **A challenge is complete.** If the input relation gives `Good c` for every challenge `c`,
the output satisfies `Good`. -/
theorem drawChallenge_complete {C : Type} {relIn : Set ((S × B.Data) × Unit)}
    (Good : C → B.Data → Prop) (h : ∀ x ∈ relIn, ∀ c, Good c x.1.2) :
    PerfectlyComplete (drawChallenge B C) relIn {x | Good x.1.1 x.1.2} := by
  rintro ⟨stmt, d⟩ w hin obs hobs
  simp only [jointRun, drawChallenge, withInputOracles, jointRunAux_challenge, jointRunAux_finish,
    simulateQ_pure, pure_bind] at hobs
  obtain ⟨c, _, hc⟩ := OracleComp.mem_support_bind_peel _ _ hobs
  obtain rfl := OracleComp.eq_of_mem_support_pure _ hc
  exact ⟨rfl, h _ hin c⟩

omit [Field F] in
/-- **A vector message is complete.** The output is the honest vector `honest` read on the
tables, also when the vector is empty. -/
theorem sendValues_complete (count : ℕ) (honest : B.Data → Fin count → F)
    {relIn : Set ((S × B.Data) × Unit)} (Good : (Fin count → F) → B.Data → Prop)
    (h : ∀ x ∈ relIn, Good (honest x.1.2) x.1.2) :
    PerfectlyComplete (sendValues B F count honest) relIn {x | Good x.1.1 x.1.2} := by
  rintro ⟨stmt, d⟩ w hin obs hobs
  cases count with
  | zero =>
    simp only [jointRun, sendValues, withInputOracles] at hobs
    obtain rfl := OracleComp.eq_of_mem_support_pure _ hobs
    have he : (Fin.elim0 : Fin 0 → F) = honest d := funext fun i => i.elim0
    refine ⟨rfl, ?_⟩
    show Good Fin.elim0 d
    rw [he]
    exact h _ hin
  | succ count =>
    simp only [jointRun, sendValues, withInputOracles] at hobs
    obtain rfl := OracleComp.eq_of_mem_support_pure _ hobs
    exact ⟨rfl, h _ hin⟩

end Moves

end BinaryJoltQed.Piop.Keccak
