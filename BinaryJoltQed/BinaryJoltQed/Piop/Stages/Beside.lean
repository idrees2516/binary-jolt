import BinaryJoltQed.Piop.Stages.Seq

/-!
# A stage under a claim about the committed data

Some input claims of a stage are not output claims of the stage before it but facts about the
committed data, such as the claim of `router.cycles` that every chunk of the witness is one-hot,
which `router.slots` does not output. Such a fact `Inv` cannot pass through `Stage.Cert.seq`,
whose link asks that the second stage's input claims hold exactly when the first stage's output
claims do. Instead it enters the input claims of the block: `s.assuming Inv` is the stage `s` with
the input claims `s.Pre x d ∧ Inv d`.

`s.assuming Inv` is not certified from a certificate of `s` alone. Let `s` have no messages, the
input and output claims `True` and error zero, and let `Inv` be `False`: the input claims of
`s.assuming Inv` are false, and every run ends with true output claims. The stage is certified
when `Inv` also enters its output claims (`Stage.beside`, `Stage.Cert.beside`): every run keeps
the committed data, so a false `Inv` stays false. In a sequence the output claims need not carry
`Inv` when the second stage's input claims hold exactly when the first stage's output claims and
`Inv` do (`Stage.Cert.seq_assuming`).

A claim may also read a point that an earlier stage drew, such as the claim that the entry residual
vanishes at the slot point `x` of `router.slots`. It passes through a stage that passes `x` on
unchanged (`Stage.Keeps`) by the same argument (`Stage.besideKept`, `Stage.Cert.besideKept`).

## Main definitions

* `Stage.assuming`: a stage with a claim about the committed data added to its input claims.
* `Stage.beside`: a stage with a claim about the committed data added to its input and output
  claims.
* `Stage.besideKept`: a stage with a claim about a part of its claims and the committed data
  added to its input and output claims; `Stage.beside` is the case of a trivial part.

## Main statements

* `Stage.Cert.beside`: a certified stage is certified beside any claim about the committed data.
* `Stage.Cert.besideKept`: a certified stage that passes a part of its input claims on to its
  output claims (`Stage.Keeps`) is certified beside any claim about that part and the data.
* `Stage.Cert.seq_assuming`: two certified stages in sequence are certified under a claim `Inv`
  about the committed data when the first stage's output claims and `Inv` give the second stage's
  input claims, and the second stage's input claims give back both.
* `Stage.Cert.seq_assuming_with_pre`: the same when the forward direction also uses the first
  stage's input claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open scoped ENNReal

variable {O : OracleBundle} {In Mid Mid' Out : Type}

/-- **A stage under a claim about the committed data**: the stage `s`, with the claim `Inv d`
about the committed data `d` added to its input claims. The script, the output claims and the
errors are those of `s`. -/
def Stage.assuming (s : Stage O In Out) (Inv : O.Data → Prop) : Stage O In Out where
  spec := s.spec
  script := s.script
  Pre x d := s.Pre x d ∧ Inv d
  Post := s.Post
  err := s.err
  errBound := s.errBound

/-- **A stage beside a claim about the committed data**: the stage `s`, with the claim `Inv d`
about the committed data `d` added to its input and to its output claims. The script and the
errors are those of `s`. -/
def Stage.beside (s : Stage O In Out) (Inv : O.Data → Prop) : Stage O In Out where
  spec := s.spec
  script := s.script
  Pre x d := s.Pre x d ∧ Inv d
  Post y d := s.Post y d ∧ Inv d
  err := s.err
  errBound := s.errBound

/-- **A certified stage is certified beside any claim about the committed data**: every run
keeps the data, so a true claim stays true for completeness, and a false claim stays false, so
that no run ends with it true. -/
theorem Stage.Cert.beside {s : Stage O In Out} (c : s.Cert) (Inv : O.Data → Prop) :
    (s.beside Inv).Cert :=
  Stage.Cert.of_inputs c.keeps
    (fun _ _ pre obs h => (c.completeAt pre.1 obs h).imp_right fun h => ⟨h.1, h.2, pre.2⟩)
    (fun x d => c.soundAt_beside Inv x d) c.bound

/-- **Two certified stages in sequence under a claim about the committed data are certified**
when the first stage's output claims and the claim give the second stage's input claims, and the
second stage's input claims give back both. From true input claims and a true claim every honest
run of the first stage ends with true output claims, and the data is kept, so the second starts
from true input claims. From false input claims of the first stage, an accepting run of it ends
with true output claims only through a bad challenge, and otherwise the second stage starts from
false input claims. From a false claim, the second stage starts from false input claims, since
they imply the claim and the data is kept. In both cases an accepting run of the second stage
ends with true output claims only through a bad challenge of its own. -/
theorem Stage.Cert.seq_assuming {s₁ : Stage O In Mid} {s₂ : Stage O Mid' Out}
    {input : Mid → Mid'} {Inv : O.Data → Prop} (c₁ : s₁.Cert) (c₂ : s₂.Cert)
    (forward : ∀ y d, s₁.Post y d → Inv d → s₂.Pre (input y) d)
    (backward : ∀ y d, s₂.Pre (input y) d → s₁.Post y d ∧ Inv d) :
    ((s₁.seq s₂ input).assuming Inv).Cert :=
  (c₁.beside Inv).seq (input := input) c₂ fun y d => ⟨fun h => forward y d h.1 h.2, backward y d⟩

/-- **Two certified stages in sequence under a claim about the committed data are certified when
the second stage tests the extra part of its input claims itself.** As `Stage.Cert.seq_assuming`,
except that the forward direction may also use the first stage's input claims
(`Stage.Cert.seq_with_pre`). Soundness uses only the backward direction, so the errors are
unchanged: the extra part of the second stage's input claims, which neither the first stage's
output claims nor `Inv` give, is a claim that the second stage tests itself. In Rust
`memory.read` tests that the straddle increments of a cycle do not overlap its native write, as the
coefficient of `γ_p · γ_mem` in its RAM read equation
(`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs:72-90`). -/
theorem Stage.Cert.seq_assuming_with_pre {s₁ : Stage O In Mid} {s₂ : Stage O Mid' Out}
    {input : Mid → Mid'} {Inv : O.Data → Prop} (c₁ : s₁.Cert) (c₂ : s₂.Cert)
    (forward : ∀ x y d, s₁.Pre x d → Inv d → s₁.Post y d → s₂.Pre (input y) d)
    (backward : ∀ y d, s₂.Pre (input y) d → s₁.Post y d ∧ Inv d) :
    ((s₁.seq s₂ input).assuming Inv).Cert :=
  (c₁.beside Inv).seq_with_pre (input := input) c₂
    (fun x y d pre post => forward x y d pre.1 pre.2 post.1) backward

/-- **A stage beside a claim about a kept part of its claims and the committed data**: the stage
`s`, with the claim `Inv (f x) d` added to its input claims and `Inv (g y) d` added to its output
claims, where `f x` is a part of the input claims `x` and `g y` a part of the output claims `y`.
The script and the errors are those of `s`. When `s` passes `f x` on as `g y` (`Stage.Keeps`), the
claim is the same before and after the stage: `router.cycles` passes on the slot point `x` that
`router.slots` drew, so a claim about the committed data at `x` passes through it. `Stage.beside`
is the case of a trivial kept part (`Stage.beside_eq_besideKept`). -/
def Stage.besideKept {K : Type} (s : Stage O In Out) (f : In → K) (g : Out → K)
    (Inv : K → O.Data → Prop) : Stage O In Out where
  spec := s.spec
  script := s.script
  Pre x d := s.Pre x d ∧ Inv (f x) d
  Post y d := s.Post y d ∧ Inv (g y) d
  err := s.err
  errBound := s.errBound

/-- **A stage beside a claim about the committed data is beside a claim about a trivial kept
part**: `Stage.beside` is `Stage.besideKept` with the kept part in `Unit`. -/
theorem Stage.beside_eq_besideKept (s : Stage O In Out) (Inv : O.Data → Prop) :
    s.beside Inv = s.besideKept (fun _ => ()) (fun _ => ()) fun _ => Inv :=
  rfl

/-- **A stage that passes on a part of its claims is sound at one input beside a claim about that
part.** From false input claims or a false `Inv (f x) d`, an accepting run of a certified stage
that passes on `f x` as `g y` ends with true output claims and a true `Inv (g y)` only through a
bad challenge of the stage. If `Inv (f x) d` is false it stays false: every run keeps the data, and
`g y = f x` on every transcript, so no run ends with `Inv (g y)` true. -/
theorem Stage.Cert.soundAt_besideKept {K : Type} {s : Stage O In Out} (c : s.Cert) {f : In → K}
    {g : Out → K} (kept : s.Keeps f g) (Inv : K → O.Data → Prop) (x : In) (d : O.Data) :
    SoundAt (s.script x) d (s.Pre x d ∧ Inv (f x) d) (fun y e => s.Post y e ∧ Inv (g y) e)
      s.err := by
  by_cases held : Inv (f x) d
  · exact SoundAt.weaken (c.soundAt x d) (fun h => ⟨h, held⟩) fun _ _ h => h.1
  · refine SoundAt.impossible fun tr h => held ?_
    rw [← c.keeps x d tr, ← kept x d tr]
    exact h.2

/-- **A certified stage is certified beside any claim about a part of its claims that it passes
on.** If every run of `s` has `g y = f x` (`Stage.Keeps`), then `s` beside `Inv` is certified at
the errors of `s`. Completeness: the honest run keeps the data and `g y = f x`, so a true
`Inv (f x) d` gives a true `Inv (g y) d`. Soundness: a false `Inv (f x) d` stays false
(`Stage.Cert.soundAt_besideKept`). -/
theorem Stage.Cert.besideKept {K : Type} {s : Stage O In Out} (c : s.Cert) {f : In → K}
    {g : Out → K} (kept : s.Keeps f g) (Inv : K → O.Data → Prop) :
    (s.besideKept f g Inv).Cert :=
  Stage.Cert.of_inputs c.keeps
    (fun _ _ pre obs hobs => by
      obtain ⟨accept, ⟨same, post⟩, passed⟩ := kept.completeAt (c.completeAt pre.1) obs hobs
      exact ⟨accept, same, post, passed ▸ pre.2⟩)
    (fun x d => c.soundAt_besideKept kept Inv x d) c.bound

end BinaryJoltQed.Piop.Stages
