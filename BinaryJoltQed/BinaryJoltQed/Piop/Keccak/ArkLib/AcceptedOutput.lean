import BinaryJoltQed.Piop.Keccak.ArkLib.Reduction

/-!
# Accepted outputs and the transcripts of a loop

The oracle verifier of a Keccak GKR step accepts a transcript when every check holds. It then
outputs a statement (`Choreo.oracleVerifier_verifyWith_eq_some_iff`). This module packs both facts
into one `Option`, `acceptedOutput`: `some` of the output when every check holds, `none`
otherwise. The plain verifier `verifyReduction` returns such an `Option` too. So the two
verifiers can be compared step by step.

A transcript of a loop of equal rounds splits into the transcripts of the rounds and of the tail.
`loopRounds` splits it and `loopTranscript` joins the parts back. On a loop of sum-check rounds
this decodes the round messages and the challenges. Every sum-check round accepts, and the
accepted output is the fold of the round function, as `foldRounds` computes it.

## Main definitions

* `acceptedOutput`: the output statement if every check holds, else `none`.
* `loopRounds`, `loopTranscript`: split and join a transcript of a loop.
* `roundMessages`, `roundChallenges`, `roundsTranscript`: decode and encode sum-check rounds.

## Main statements

* `acceptedOutput_eq_some_iff`: `acceptedOutput` is `some out` iff every check holds and the
  output is `out`.
* `acceptedOutput_bind`: the accepted output of two steps in a row.
* `acceptedOutput_repeatUp`: the accepted output of a loop is a fold over its rounds.
* `loopRounds_loopTranscript`: splitting a joined transcript gives back its parts.
* `acceptedOutput_sumcheckRounds`: the sum-check rounds accept with the challenges as the point
  and the fold of the round function as the value.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction Choreo PFunctor

/-! ### Accepted outputs -/

section Accepted

variable {S : Type} {D : Type _}

/-- **The accepted output.** It is `some` of the output statement when every check of an
evaluation holds, and `none` otherwise. Read `result` as the value of `Choreo.eval`: the list of
checks, the output statement and the output oracle data. The data does not enter.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def acceptedOutput (result : List VerifierCheck × S × D) : Option S :=
  if result.1.all VerifierCheck.holds then some result.2.1 else none

/-- **`acceptedOutput` is `some out` exactly when the verifier accepts with output `out`.** The
right side is the acceptance condition of `Choreo.oracleVerifier_verifyWith_eq_some_iff`: every
check holds and the output statement is `out`. -/
theorem acceptedOutput_eq_some_iff (result : List VerifierCheck × S × D) (out : S) :
    acceptedOutput result = some out ↔
      (∀ chk ∈ result.1, chk.holds = true) ∧ result.2.1 = out := by
  unfold acceptedOutput
  split
  · rename_i h
    rw [List.all_eq_true] at h
    rw [Option.some.injEq]
    exact ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩
  · rename_i h
    rw [List.all_eq_true] at h
    exact ⟨fun e => (nomatch e), fun ⟨hall, _⟩ => absurd hall h⟩

/-- **A check in front.** The accepted output of a check `ok` followed by the checks `cs` is that
of `cs` when `ok` holds, and `none` otherwise. -/
theorem acceptedOutput_cons (name : String) (ok : Bool) (cs : List VerifierCheck) (out : S)
    (d : D) :
    acceptedOutput ({ name := name, holds := ok } :: cs, out, d) =
      if ok then acceptedOutput (cs, out, d) else none := by
  cases ok <;> simp [acceptedOutput]

/-- **No checks.** An evaluation with no checks accepts with its output. -/
theorem acceptedOutput_nil (out : S) (d : D) : acceptedOutput (([] : List VerifierCheck), out, d) =
    some out :=
  rfl

private theorem acceptedOutput_of_all {cs : List VerifierCheck}
    (h : cs.all VerifierCheck.holds = true) (out : S) (d : D) :
    acceptedOutput (cs, out, d) = some out := by
  simp [acceptedOutput, h]

private theorem acceptedOutput_of_not_all {cs : List VerifierCheck}
    (h : cs.all VerifierCheck.holds = false) (out : S) (d : D) :
    acceptedOutput (cs, out, d) = none := by
  simp [acceptedOutput, h]

private theorem acceptedOutput_append_of_all {cs₁ : List VerifierCheck}
    (h : cs₁.all VerifierCheck.holds = true) (cs₂ : List VerifierCheck) (out : S) (d : D) :
    acceptedOutput (cs₁ ++ cs₂, out, d) = acceptedOutput (cs₂, out, d) := by
  simp [acceptedOutput, List.all_append, h]

private theorem acceptedOutput_append_of_not_all {cs₁ : List VerifierCheck}
    (h : cs₁.all VerifierCheck.holds = false) (cs₂ : List VerifierCheck) (out : S) (d : D) :
    acceptedOutput (cs₁ ++ cs₂, out, d) = none := by
  simp [acceptedOutput, List.all_append, h]

end Accepted

/-! ### Two steps in a row -/

section Bind

variable {c : OracleScope} {Mid Out : OracleBundle} {P Q R StmtMid StmtOut : Type}
  {p₁ p₂ : OracleProtocolSpec}

/-- **The accepted output of two steps in a row.** Suppose the first step accepts its transcripts
as `first` says, and the second as `second` says, on all oracle data. Then the composed step
splits its transcript in two. It accepts as `first` on the first part, followed by `second` on the
second part from the first output.

The premises quantify over the oracle data because the second step runs on the data that the
first outputs. -/
theorem acceptedOutput_bind (s₁ : Choreo .oracle c Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (first : OracleTranscript p₁ → Option StmtMid)
    (second : StmtMid → OracleTranscript p₂ → Option StmtOut)
    (h₁ : ∀ d tr, acceptedOutput (s₁.eval d tr) = first tr)
    (h₂ : ∀ x d tr, acceptedOutput ((s₂ x).eval d tr) = second x tr) (d : c.bundle.Data)
    (tr : OracleTranscript (FreeM.append p₁ fun _ => p₂)) :
    acceptedOutput ((s₁.bind s₂).eval d tr) =
      first (Generic.Transcript.split p₁ (fun _ => p₂) tr).1 >>= fun x =>
        second x (Generic.Transcript.split p₁ (fun _ => p₂) tr).2 := by
  obtain ⟨t₁, t₂, rfl⟩ : ∃ t₁ t₂, tr = Generic.Transcript.append p₁ (fun _ => p₂) t₁ t₂ :=
    ⟨_, _, (Generic.Transcript.append_split p₁ (fun _ => p₂) tr).symm⟩
  rw [eval_bind, Generic.Transcript.split_append]
  dsimp only
  rw [← h₁ d t₁]
  generalize s₁.eval d t₁ = r₁
  obtain ⟨cs₁, mid, md⟩ := r₁
  dsimp only
  have e₂ := h₂ mid md t₂
  generalize (s₂ mid).eval md t₂ = r₂ at e₂ ⊢
  obtain ⟨cs₂, out, od⟩ := r₂
  dsimp only
  cases hc : cs₁.all VerifierCheck.holds
  · rw [acceptedOutput_append_of_not_all hc, acceptedOutput_of_not_all hc]
    rfl
  · rw [acceptedOutput_append_of_all hc, acceptedOutput_of_all hc]
    exact e₂

end Bind

/-! ### Loops of equal rounds -/

section Loop

variable (P0 : OracleProtocolSpec)

/-- **Split a transcript of a loop.** A transcript of `n` rounds of the protocol `P0` followed by
the tail `q` gives the transcript of each round and the transcript of the tail. The recursion
follows `Choreo.repeatProtocolSpec`, which puts the last round in front of the tail first. -/
def loopRounds : (n : ℕ) → (q : OracleProtocolSpec) →
    OracleTranscript (repeatProtocolSpec (fun _ => P0) n q) →
      (Fin n → OracleTranscript P0) × OracleTranscript q
  | 0, _, tr => (Fin.elim0, tr)
  | n + 1, q, tr =>
    let rest := loopRounds n (FreeM.append P0 fun _ => q) tr
    (Fin.snoc (α := fun _ => OracleTranscript P0) rest.1
        (Generic.Transcript.split P0 (fun _ => q) rest.2).1,
      (Generic.Transcript.split P0 (fun _ => q) rest.2).2)

/-- **Join the transcripts of a loop.** The transcripts `rounds` of the `n` rounds and the
transcript `rest` of the tail form one transcript of the loop. It inverts `loopRounds`
(`loopRounds_loopTranscript`). -/
def loopTranscript : (n : ℕ) → (q : OracleProtocolSpec) → (Fin n → OracleTranscript P0) →
    OracleTranscript q → OracleTranscript (repeatProtocolSpec (fun _ => P0) n q)
  | 0, _, _, rest => rest
  | n + 1, q, rounds, rest =>
    loopTranscript n (FreeM.append P0 fun _ => q) (Fin.init rounds)
      (Generic.Transcript.append P0 (fun _ => q) (rounds (Fin.last n)) rest)

/-- **Splitting a joined loop transcript gives back its parts.** -/
theorem loopRounds_loopTranscript (n : ℕ) : ∀ (q : OracleProtocolSpec)
    (rounds : Fin n → OracleTranscript P0) (rest : OracleTranscript q),
    loopRounds P0 n q (loopTranscript P0 n q rounds rest) = (rounds, rest) := by
  induction n with
  | zero =>
    intro q rounds rest
    refine Prod.ext (funext fun i => i.elim0) ?_
    rfl
  | succ n ih =>
    intro q rounds rest
    simp only [loopRounds, loopTranscript, ih, Generic.Transcript.split_append,
      Fin.snoc_init_self]

/-- **The accepted output of a loop.** Suppose each round `i` accepts as `round i` says, and the
tail as `finish` says, on all oracle data. Then the loop of `n` rounds accepts as follows. It
folds `round i` over the rounds in order, on the round transcripts that `loopRounds` gives. It
stops at the first rejection, and then runs `finish` on the tail transcript.

Read `repeatUp n body tail x` as the loop from the statement `x`. The statements, the oracles,
the prover states and the round protocols are the same in every round, as in the Keccak GKR. -/
theorem acceptedOutput_repeatUp {T : Type} {B : OracleBundle} {W : Type} {Out : OracleBundle}
    {R StmtOut : Type} (n : ℕ) : ∀ {q : OracleProtocolSpec}
    (body : (i : Fin n) → T → Choreo .oracle (.base B) B W W T P0)
    (tail : T → Choreo .oracle (.base B) Out W R StmtOut q)
    (round : Fin n → T → OracleTranscript P0 → Option T)
    (finish : T → OracleTranscript q → Option StmtOut),
    (∀ i x d tr, acceptedOutput ((body i x).eval d tr) = round i x tr) →
    (∀ x d tr, acceptedOutput ((tail x).eval d tr) = finish x tr) →
    ∀ x d tr, acceptedOutput ((repeatUp (T := fun _ => T) (B := fun _ => B)
        (W := fun _ => W) (p := fun _ => P0) n body tail x).eval d tr) =
      (List.finRange n).foldlM (fun y i => round i y ((loopRounds P0 n q tr).1 i)) x >>=
        fun y => finish y (loopRounds P0 n q tr).2 := by
  induction n with
  | zero =>
    intro q body tail round finish _ hfinish x d tr
    refine (hfinish x d tr).trans ?_
    simp only [List.finRange_zero, List.foldlM_nil]
    rfl
  | succ n ih =>
    intro q body tail round finish hround hfinish x d tr
    have hlast : ∀ y d' t, acceptedOutput (((body (Fin.last n) y).bind tail).eval d' t) =
        round (Fin.last n) y (Generic.Transcript.split P0 (fun _ => q) t).1 >>= fun z =>
          finish z (Generic.Transcript.split P0 (fun _ => q) t).2 :=
      fun y => acceptedOutput_bind (body (Fin.last n) y) tail _ _ (hround (Fin.last n) y) hfinish
    refine (ih (q := FreeM.append P0 fun _ => q) (fun i => body i.castSucc) _
      (fun i => round i.castSucc) _ (fun i => hround i.castSucc) hlast x d tr).trans ?_
    simp only [loopRounds, List.finRange_succ_last, List.foldlM_append, List.foldlM_map,
      List.foldlM_cons, List.foldlM_nil, bind_pure, Fin.snoc_castSucc, Fin.snoc_last, bind_assoc]

end Loop

/-! ### Sum-check rounds -/

section Rounds

variable {F : Type} [Field F] {M : Type} {n : ℕ}

/-- **The round messages of a sum-check transcript.** Message `i` is the coefficients that the
prover sends in round `i`.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:278`, `sumcheck` -/
def roundMessages (tr : OracleTranscript (roundsProtocolSpec M F n)) (i : Fin n) : M :=
  ((loopRounds (roundProtocolSpec M F) n OracleProtocolSpec.done tr).1 i).1

/-- **The challenges of a sum-check transcript.** Challenge `i` is the field element that the
verifier draws in round `i`.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:278`, `sumcheck` -/
def roundChallenges (tr : OracleTranscript (roundsProtocolSpec M F n)) (i : Fin n) : F :=
  ((loopRounds (roundProtocolSpec M F) n OracleProtocolSpec.done tr).1 i).2.1

/-- **The transcript of sum-check rounds** with the round messages `messages` and the challenges
`challenges`. It inverts `roundMessages` and `roundChallenges`.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:278`, `sumcheck` -/
def roundsTranscript (messages : Fin n → M) (challenges : Fin n → F) :
    OracleTranscript (roundsProtocolSpec M F n) :=
  loopTranscript (roundProtocolSpec M F) n OracleProtocolSpec.done
    (fun i => ⟨messages i, challenges i, ⟨⟩⟩) ⟨⟩

omit [Field F] in
/-- The round messages of `roundsTranscript messages challenges` are `messages`. -/
@[simp]
theorem roundMessages_roundsTranscript (messages : Fin n → M) (challenges : Fin n → F) :
    roundMessages (roundsTranscript messages challenges) = messages := by
  funext i
  unfold roundMessages roundsTranscript
  rw [loopRounds_loopTranscript]

omit [Field F] in
/-- The challenges of `roundsTranscript messages challenges` are `challenges`. -/
@[simp]
theorem roundChallenges_roundsTranscript (messages : Fin n → M) (challenges : Fin n → F) :
    roundChallenges (roundsTranscript messages challenges) = challenges := by
  funext i
  unfold roundChallenges roundsTranscript
  rw [loopRounds_loopTranscript]

private theorem foldlM_some {α β : Type} (g : β → α → β) (l : List α) (x : β) :
    l.foldlM (fun y i => (some (g y i) : Option β)) x = some (l.foldl g x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => exact ih (g x a)

omit [Field F] in
private theorem foldl_rounds (step : Fin n → M → F → F → F) (messages : Fin n → M)
    (challenges : Fin n → F) (l : List (Fin n)) (point : Fin n → F) (value : F) :
    l.foldl (fun (y : (Fin n → F) × F) i =>
        (Function.update y.1 i (challenges i), step i (messages i) (challenges i) y.2))
      (point, value) =
      (fun j => if j ∈ l then challenges j else point j,
        l.foldl (fun v i => step i (messages i) (challenges i) v) value) := by
  induction l generalizing point value with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases ha : j = a
      · subst ha
        simp
      · simp [hj, ha]

/-- **The sum-check rounds accept, with the challenges and the folded value.** On every
transcript the `n` rounds from the claimed value `start` pass, since they make no check. The
output point is the challenges of the transcript. The output value is the fold of the round
function `step` over the round messages and the challenges, as in `foldRounds`.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:278`, `sumcheck` -/
theorem acceptedOutput_sumcheckRounds (B : OracleBundle) (step : Fin n → M → F → F → F)
    (honest : B.Data → Fin n → (Fin n → F) → M) (start : F) :
    ∀ d tr, acceptedOutput ((sumcheckRounds B n step honest start).eval d tr) =
      some (roundChallenges tr,
        foldRounds (fun k value => step k (roundMessages tr k) (roundChallenges tr k) value)
          start) := by
  intro d tr
  refine (acceptedOutput_repeatUp (roundProtocolSpec M F) n
      (fun i => sumcheckRound B step honest i) _
      (fun i y r => some (Function.update y.1 i r.2.1, step i r.1 r.2.1 y.2))
      (fun y _ => some y) (fun i x d' r => ?_) (fun x d' r => rfl)
      ((0 : Fin n → F), start) d tr).trans ?_
  · obtain ⟨coefficients, challenge, ⟨⟩⟩ := r
    rfl
  · simp only [foldlM_some, foldl_rounds step, List.mem_finRange, ite_true]
    rfl

end Rounds

end BinaryJoltQed.Piop.Keccak
