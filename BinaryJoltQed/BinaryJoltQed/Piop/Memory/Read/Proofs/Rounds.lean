import BinaryJoltQed.Piop.Memory.Read.Proofs.RoundLoop
import BinaryJoltQed.Piop.Memory.Read.Proofs.MemberClaims

/-! Simultaneous restriction of the three Sum-check members and the mirror claims. -/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open Interactive Interaction Sumcheck Matrix
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open PFunctor FreeM OracleComp
open scoped ENNReal NNReal

open Sumcheck.Impl.Representation (evaluate toMessage evaluate_eq)

attribute [local instance] fieldComparison lawfulFieldComparison

/-- A side condition that can share the challenges of a cubic Sum-check. -/
structure CarriesThroughRounds (M : List F128 → Prop) : Prop where
  keep : ∀ l, M l → ∀ r, M (l ++ [r])
  bound : ∀ l, ¬ M l → {r | M (l ++ [r])}.ncard ≤ 3

/-- The fixed challenges with one more challenge `r` appended. -/
def appendChallenge {count k : ℕ} (fixed : FixedChallenges count (k + 1)) (r : F128) :
    FixedChallenges count k :=
  ⟨fixed.val ++ [r], Spartan.length_append_singleton_add _ _ fixed.property⟩

/-- **Two carried conditions carry together.** If `P` and `Q` each carry through the rounds,
then `P ∧ Q` does too. When `P` holds, the challenges that make the conjunction true make `Q`
true. Hence the bound of `Q` applies. Otherwise the bound of `P` applies. -/
theorem CarriesThroughRounds.and {P Q : List F128 → Prop} (p : CarriesThroughRounds P)
    (q : CarriesThroughRounds Q) : CarriesThroughRounds (fun l => P l ∧ Q l) := by
  refine ⟨fun l h t => ⟨p.keep l h.1 t, q.keep l h.2 t⟩, ?_⟩
  intro l bad
  by_cases h : P l
  · exact (Set.ncard_le_ncard (s := {r | P (l ++ [r]) ∧ Q (l ++ [r])})
      (t := {r | Q (l ++ [r])}) (fun _ hx => hx.2)).trans (q.bound _ fun k => bad ⟨h,k⟩)
  exact (Set.ncard_le_ncard (s := {r | P (l ++ [r]) ∧ Q (l ++ [r])})
    (t := {r | P (l ++ [r])}) (fun _ hx => hx.1)).trans (p.bound _ h)

/-- **A fixed proposition carries through the rounds.** It ignores the challenges. Hence a false
proposition stays false, and no challenge is exceptional. -/
theorem CarriesThroughRounds.const (P : Prop) : CarriesThroughRounds (fun _ => P) :=
  ⟨fun _ h _ => h, fun _ h => by simp [h]⟩

/-- **A Sum-check summand over a table of fixed challenges.** Its statement is the list of
challenges drawn so far, and its oracle is the data, which no round changes. The polynomial
`poly k` with `k` variables left is given directly. The premise `poly_fix` says that appending a
challenge substitutes it for the first free variable. -/
def tableSummand {bound : ℕ} (count : ℕ) (oracle : OracleBundle)
    (poly : (k : ℕ) → FixedChallenges count k → oracle.Data → Input F128 bound k)
    (poly_fix : ∀ (k : ℕ) (r : F128) (fixed : FixedChallenges count (k + 1)) (data : oracle.Data),
      (poly k (appendChallenge fixed r) data).val =
        CPoly.CMvPolynomial.partialEvalFirst r (poly (k + 1) fixed data).val) :
    Summand F128 bound where
  Stmt := FixedChallenges count
  Oracle _ := oracle
  poly fixed data := poly _ fixed data
  fixStmt r fixed := appendChallenge fixed r
  fixOracle _ := OracleMap.id _
  poly_fix r fixed data := poly_fix _ r fixed data

/-- **Three table summands batched with coefficients in the statement**, as `Summand.sumOf`. -/
abbrev tableBatch {bound count : ℕ} (oracle : OracleBundle)
    (poly : Fin 3 → (k : ℕ) → FixedChallenges count k → oracle.Data → Input F128 bound k)
    (poly_fix : ∀ (i : Fin 3) (k : ℕ) (r : F128) (fixed : FixedChallenges count (k + 1))
      (data : oracle.Data), (poly i k (appendChallenge fixed r) data).val =
        CPoly.CMvPolynomial.partialEvalFirst r (poly i (k + 1) fixed data).val) :
    Summand F128 bound :=
  Summand.sumOf fun i => tableSummand count oracle (poly i) (poly_fix i)

/-- **Three table summands keep the same challenges, coefficients and side condition**
through a loop with a codec and a degree for each round. The premise `honest` bounds the degree
of the batched summand in the variable each round binds. The premise `cubic` lets a side
condition with at most three exceptional challenges per round fit the budget of every round the
loop runs. -/
theorem tableRounds_certificate {bound count : ℕ} (oracle : OracleBundle)
    (poly : Fin 3 → (k : ℕ) → FixedChallenges count k → oracle.Data → Input F128 bound k)
    (poly_fix : ∀ (i : Fin 3) (k : ℕ) (r : F128) (fixed : FixedChallenges count (k + 1))
      (data : oracle.Data), (poly i k (appendChallenge fixed r) data).val =
        CPoly.CMvPolynomial.partialEvalFirst r (poly i (k + 1) fixed data).val)
    (codec : ℕ → Codec F128 bound) (degree : ℕ → ℕ)
    (codecs : ∀ k, k < count → RoundCodec (codec k) (degree k)) (cubic : ∀ k, k < count → 3 ≤ degree k)
    (data : oracle.Data) (β : Fin 3 → F128)
    (honest : ∀ (k : ℕ) (fixed : FixedChallenges count (k + 1)),
      ((tableBatch oracle poly poly_fix).poly (k := k + 1) (β, fun _ => fixed)
        (fun _ => data)).val.degreeOf 0 ≤ degree k)
    (s : F128) (P : Prop) (M : List F128 → Prop) (carry : CarriesThroughRounds M) :
    let S := tableBatch oracle poly poly_fix
    let start := (s, (β, fun _ : Fin 3 => (⟨[], Nat.zero_add _⟩ : FixedChallenges count count)))
    Certificate (codecLoop S codec count start) (fun _ => data) (fun _ => data)
      ((start, fun _ => data) ∈ S.language ![0, 1] count ∧ P ∧ M [])
      (fun y => ((y.1, (β, fun _ => y.2.2 0)), fun _ => data) ∈ S.language ![0, 1] 0 ∧
        P ∧ M (y.2.2 0).val) (codecLoopError codec degree count) := by
  intro S start
  let o : ∀ k, (S.Oracle k).Data := fun _ _ => data
  let H : ∀ k, S.Stmt k → Prop := fun _ x => x.1 = β ∧ x.2 = fun _ => x.2 0
  let side : ∀ k, S.Stmt k → Prop := fun _ x => P ∧ M (x.2 0).val
  have laws : LoopInvariant S codec degree count o H side := by
    constructor
    · exact codecs
    · exact fun _ _ => rfl
    · rintro k r ⟨w, points⟩ ⟨hβ, same⟩
      refine ⟨hβ, funext fun i => Subtype.ext ?_⟩
      exact congrArg (fun z => z.val ++ [r]) (congrFun same i)
    · rintro k - ⟨w, points⟩ ⟨hβ, same⟩
      have eq : (w, points) = (β, fun _ => points 0) := Prod.ext hβ same
      rw [eq]
      exact honest k (points 0)
    · exact fun _ r _ h => ⟨h.1, carry.keep _ h.2 r⟩
    · intro k hk x hn
      by_cases hp : P
      · refine le_trans ?_ ((carry.bound (x.2 0).val (fun h => hn ⟨hp, h⟩)).trans (cubic k hk))
        exact Set.ncard_le_ncard fun _ h => h.2
      · have empty : {r | side k (S.fixStmt r x)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => hp h.1
        rw [empty, Set.ncard_empty]
        exact Nat.zero_le _
  have initial : H count start.2 := ⟨rfl, rfl⟩
  refine Certificate.congr (codecLoop_certificate laws (fun y =>
    ((y.1, (β, fun _ => y.2.2 0)), fun _ => data) ∈ S.language ![0, 1] 0 ∧
        P ∧ M (y.2.2 0).val) ?_ count le_rfl start initial) ?_
    (fun _ => Iff.rfl)
  · rintro ⟨t, w, points⟩ shape
    unfold loopState
    have same : (w, points) = (β, fun _ => points 0) := Prod.ext shape.1 shape.2
    have eq : (t, w, points) = (t, β, fun _ => points 0) := congrArg (t, ·) same
    rw [and_iff_right shape]
    exact and_congr (iff_of_eq (congrArg (fun z => (z, o 0) ∈ S.language ![0, 1] 0) eq)) Iff.rfl
  · exact ⟨fun h => ⟨h.1, initial, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- All three members retain the same challenges, coefficients and side condition. -/
theorem readRounds_certificate (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) {plan : PortPlan}
    (hooks : PortHooks config oracle plan) (data : oracle.Data)
    (p : Fin 6 → F128) (r₃ : Fin config.logT → F128) (τ : Fin config.logKRam → F128)
    (γ : Fin 3 → F128) (draws : PortDraws config.logKRam plan) (β : Fin 3 → F128) (s : F128)
    (P : Prop) (M : List F128 → Prop) (carry : CarriesThroughRounds M) :
    let S := readBatch config oracle bitsOf hooks p r₃ τ γ draws
    let n := config.logKRam + config.logT
    let start := (s, (β, fun _ : Fin 3 => initialStatement config))
    Certificate (S.sumcheckWith ![0, 1] cubicCodec n Unit start)
      (fun _ => data) (fun _ => data)
      ((start, fun _ => data) ∈ S.language ![0, 1] n ∧ P ∧ M [])
      (fun y => ((y.1, (β, fun _ => y.2.2 0)), fun _ => data) ∈ S.language ![0, 1] 0 ∧
        P ∧ M (y.2.2 0).val) (cubicCodec.sumcheckRbrError n) := by
  intro S n start
  let poly := fun (i : Fin 3) (k : ℕ) (fixed : FixedChallenges n k) (d : oracle.Data) =>
    (portMembers config oracle bitsOf hooks p r₃ τ γ draws i).poly (k := k) fixed d
  let poly_fix := fun (i : Fin 3) (k : ℕ) (r : F128) (fixed : FixedChallenges n (k + 1))
      (d : oracle.Data) =>
    (portMembers config oracle bitsOf hooks p r₃ τ γ draws i).poly_fix r fixed d
  exact tableRounds_certificate oracle poly poly_fix (fun _ => cubicCodec) (fun _ => 3)
    (fun _ _ => cubicCodec_roundCodec) (fun _ _ => le_refl 3) data β
    (fun k fixed => ((tableBatch oracle poly poly_fix).poly (k := k + 1) (β, fun _ => fixed)
      (fun _ => data)).property 0) s P M carry

end BinaryJoltQed.Piop.Memory.Read
