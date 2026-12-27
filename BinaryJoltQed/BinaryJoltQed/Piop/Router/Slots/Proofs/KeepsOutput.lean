import BinaryJoltQed.Piop.Router.Slots.Proofs.KeepsData

/-!
# Composing certificates and returning both outputs

`Checked.bind_of_keeps` composes two certificates. The composed script returns the second
step's output only, so a later output test cannot speak of the first step's output. Here the
composed script returns both outputs (`bindPair`). Its output test may then tie the first
step's output to the second step's run on it (`Checked.bindPair_of_keeps`).

## Main definitions

* `bindPair`: run a step, run a second step on its output, and return both outputs.
* `pairErrors`: the challenge errors of `bindPair`, the first step's and then the second's.

## Main results

* `Checked.bindPair_of_keeps`: when the first step keeps its oracle data, a certificate of the
  first step and one of the second step at each output give a certificate of `bindPair`. Its
  output test may read both outputs.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Router.Slots

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM

variable {O : OracleBundle} {A B : Type} {p q : OracleProtocolSpec}

/-- The protocol of `bindPair`: the first step's rounds, then the second's, then no round. -/
abbrev PairSpec (p q : OracleProtocolSpec) : OracleProtocolSpec :=
  FreeM.append p fun _ => FreeM.append q fun _ => OracleProtocolSpec.done

/-- The rounds of `bindPair` draw uniform challenges when the rounds of each step do. -/
instance pairSpecUniform [Choreo.HasUniformChallenges p] [Choreo.HasUniformChallenges q] :
    Choreo.HasUniformChallenges (PairSpec p q) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-- **Run two steps and return both outputs.** Run `s`, then run `k a` on the output `a` of
`s`. The result is the pair of `a` and the output of `k a`. The last step `done` sends no
message and draws no challenge. It only forms the pair. -/
def bindPair (s : Choreo .oracle (.base O) O Unit Unit A p)
    (k : A → Choreo .oracle (.base O) O Unit Unit B q) :
    Choreo .oracle (.base O) O Unit Unit (A × B) (PairSpec p q) :=
  s.bind fun a => (k a).bind fun b => Choreo.done (a, b) (OracleMap.id O)

/-- **The challenge errors of `bindPair`.** Each challenge of the first step has its error in
`err`. Each challenge of the second step has its error in `cost`. The last step draws no
challenge, so its error is zero. -/
def pairErrors (err : Errors p) (cost : Errors q) : Errors (PairSpec p q) :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p
    (fun _ => FreeM.append q fun _ => OracleProtocolSpec.done) err fun _ =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles q (fun _ => OracleProtocolSpec.done) cost
        fun _ _ => 0

/-- **Composing certificates and keeping both outputs.** Let the first step `s` return the
data it starts from on every transcript. Let `s` be checked with the output test `mid`. Let
the second step `k a` be checked with the output test `post a`, for each output `a` of `s`,
when its state is `mid a data`. Then `bindPair s k` is checked with the output test that reads
`post a b` on its output pair `(a, b)`.

How to read it. `Checked.bind_of_keeps` gives the same certificate for `s.bind k`. There the
output test cannot name `a`, since the output of `s.bind k` does not contain it. Here the
test `post a` may name the output `a` of the first step, and so the statement the second
step ran on.

Why each premise is there. `hKeeps` lets the second certificate be needed at `data` only. The
two certificates `hs` and `hk` are the two steps' own results. -/
theorem Checked.bindPair_of_keeps [Choreo.HasUniformChallenges p] [Choreo.HasUniformChallenges q]
    {s : Choreo .oracle (.base O) O Unit Unit A p}
    {k : A → Choreo .oracle (.base O) O Unit Unit B q} {data : O.Data} {state : Prop}
    {mid : A → O.Data → Prop} {post : A → B → O.Data → Prop} {err : Errors p} {cost : Errors q}
    (hs : Checked s data state mid err) (hKeeps : ∀ tr, (s.eval data tr).2.2 = data)
    (hk : ∀ a, Checked (k a) data (mid a data) (post a) cost) :
    Checked (bindPair s k) data state (fun out d => post out.1 out.2 d)
      (pairErrors err cost) := by
  refine Checked.bind_of_keeps hs hKeeps fun a => ?_
  refine Checked.bind (mid := post a) (hk a) fun b d => ?_
  unfold Checked
  exact ⟨.done fun hn h => hn h.2⟩

end BinaryJoltQed.Piop.Router.Slots
