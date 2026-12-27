import BinaryJoltQed.Piop.Integer.Proofs.Bigint.KeepsData
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# A script on a projection of the host's bundle that hands the host's bundle on

The BitZ front's tail reads only the configured bits of the host's committed oracles, commits the
auxiliary payload and runs the exponent forest
(`crates/binary-jolt-verifier/src/bitz/front.rs:439` and `:388`). The library states that argument
on the leaf sources' own bundle, and it ends with the auxiliary payload added. On the host, the
verifier queries the configured bits through the host's commitments, keeps the auxiliary payload
as a commitment the later openings read, and the next stage starts from the host's commitments.

`onHost proj s` is that run: `s` answers its input oracles through `proj` from the host's
bundle, and every final output map of `s` becomes the projection back to the host's bundle,
through any oracle messages `s` sends. The checks and the output statement are those of `s` on
the projected data.

## Main definitions

* `handOn back s`: `s` with each final output map replaced by `back`, read through the oracle
  messages sent before it.
* `onHost proj s`: `s` on the host's bundle, through `proj`, handing the host's bundle on.
* `joinOn back glue s`: `s` with each final output map `out` replaced by `glue` of `back`
  paired with `out`.
* `onHostJoin proj glue s`: `s` on the host's bundle, through `proj`, handing on `glue` of the
  host's bundle and the output oracles of `s`, such as the auxiliary payload.
* `payloadJoin`: the glue that keeps the host's bundle on the left and the payload on the right.
* `joinOnPublic`: `joinOn` on a public script.

## Main statements

* `eval_onHost`: the checks and output statement are those of `s` on `proj` of the data, and the
  output data is the host's data.
* `onHost_keepsData`: the lifted script keeps the host's data.
* `onHost_checked`: a certificate of `s` on the projected data, whose end claim reads the
  host's data, is one of the lifted script on the host's data, at the same errors.
* `eval_onHostJoin`: the checks and output statement are those of `s` on `proj` of the data,
  and the output data is `glue` of the host's data and the output data of `s`.
* `onHostJoin_keepsBase`: the host's part of the output data is the input data.
* `toPublic_joinOn`, `toPublic_onHostJoin`: the public part of the joined script is the joined
  public part of `s`, moved along `proj`.
* `onHostJoin_checked`: a certificate of `s` on the projected data, whose end claim reads the
  host's data and the output oracles of `s`, is one of the joined script, at the same errors.
-/

namespace BinaryJoltQed.Piop.Integer

open Interactive Interaction
open Router.Slots (Checked Errors)

/-- **Replace the final output maps.** `handOn back s` runs `s` and ends with the oracles that
`back` reads from the scope `s` starts in: at each oracle message the map is moved to the larger
scope by dropping the new oracle. Nothing else changes. -/
def handOn {B : OracleBundle} : {m : Choreo.Mode} → {c : Choreo.OracleScope} →
    {Out : OracleBundle} → {P Q S : Type} → {p : m.Tree} → OracleMap c.bundle B →
    Choreo m c Out P Q S p → Choreo m c B P Q S p
  | _, _, _, _, _, _, _, back, .finish _ decision => .finish back decision
  | _, _, _, _, _, _, _, back, .send X msg k => .send X msg fun x => handOn back (k x)
  | _, c, _, _, _, _, _, back, .sendOracle X I msg k =>
      .sendOracle X I msg fun h =>
        handOn (back.comp (OracleMap.fst c.bundle (OracleBundle.of X I))) (k h)
  | _, _, _, _, _, _, _, back, .challenge C k => .challenge C fun ch => handOn back (k ch)
  | _, _, _, _, _, _, _, back, .proverUpdate step k => .proverUpdate step (handOn back k)
  | _, _, _, _, _, _, _, back, .verifierRun prog k =>
      .verifierRun prog fun a => handOn back (k a)

/-- The run of `handOn back s` has the checks and output statement of `s`, and ends with `back`
of the data it started from. -/
theorem eval_handOn {B : OracleBundle} : {m : Choreo.Mode} → {c : Choreo.OracleScope} →
    {Out : OracleBundle} → {P Q S : Type} → {p : m.Tree} → (back : OracleMap c.bundle B) →
    (s : Choreo m c Out P Q S p) → (d : c.bundle.Data) → (tr : Generic.Transcript m.roles p) →
    (handOn back s).eval d tr = ((s.eval d tr).1, (s.eval d tr).2.1, back.f d)
  | _, _, _, _, _, _, _, _, .finish _ _, _, ⟨⟩ => rfl
  | .plain, _, _, _, _, _, _, back, .send _ _ k, d, ⟨x, tr⟩ => eval_handOn back (k x) d tr
  | .oracle, _, _, _, _, _, _, back, .send _ _ k, d, ⟨x, tr⟩ => eval_handOn back (k x) d tr
  | .oracle, c, _, _, _, _, _, back, .sendOracle X I _ k, d, ⟨x, tr⟩ =>
      eval_handOn (c := .extend c (OracleBundle.of X I))
        (back.comp (OracleMap.fst c.bundle (OracleBundle.of X I)))
        (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) tr
  | .plain, _, _, _, _, _, _, back, .challenge _ k, d, ⟨ch, tr⟩ => eval_handOn back (k ch) d tr
  | .oracle, _, _, _, _, _, _, back, .challenge _ k, d, ⟨ch, tr⟩ => eval_handOn back (k ch) d tr
  | _, _, _, _, _, _, _, back, .proverUpdate _ k, d, tr => eval_handOn back k d tr
  | _, _, _, _, _, _, _, back, .verifierRun _ k, d, tr => by
      simp only [handOn, Choreo.eval, eval_handOn back (k _) d tr]

/-- **Run a script on a projection of the host's bundle and hand the host's bundle on.** The
script `s` reads its input oracles through `proj` from the host's committed oracles; its oracle
messages stay in its own scope, and its run ends with the host's oracles, unchanged. -/
def onHost {H In Out : OracleBundle} {P Q S : Type} {p : OracleProtocolSpec}
    (proj : OracleMap H In) (s : Choreo .oracle (.base In) Out P Q S p) :
    Choreo .oracle (.base H) H P Q S p :=
  handOn (OracleMap.id H) (s.mapBundle (c' := .base H) proj)

variable {H In Out : OracleBundle} {S : Type} {p : OracleProtocolSpec}

/-- The run of `onHost proj s` on the host's data `d` has the checks and output statement of `s`
on `proj` of `d`, and ends with `d`. -/
theorem eval_onHost {P Q : Type} (proj : OracleMap H In)
    (s : Choreo .oracle (.base In) Out P Q S p) (d : H.Data)
    (tr : Generic.Transcript oracleRoles p) :
    (onHost proj s).eval d tr = ((s.eval (proj.f d) tr).1, (s.eval (proj.f d) tr).2.1, d) := by
  rw [onHost, eval_handOn, Choreo.eval_mapBundle]
  rfl

/-- **The lifted script keeps the host's data.** -/
theorem onHost_keepsData (proj : OracleMap H In) (s : Choreo .oracle (.base In) Out Unit Unit S p) :
    KeepsData (onHost proj s) := fun d tr => by
  rw [eval_onHost]

/-- **A certificate of the script on the projected data lifts to the host.** Let `s` carry
`state` to `post` of its output statement on `proj` of the host's data `d`, with `post` read at
`d`, at the errors `err`. Then `onHost proj s` carries `state` to `post` on `d` at the same
errors: its checks and output statement are those of `s` on the projected data, and it ends with
`d`. The inner end claim cannot read the inner output oracles, which the lifted run drops. -/
theorem onHost_checked [Choreo.HasUniformChallenges p] {proj : OracleMap H In}
    {s : Choreo .oracle (.base In) Out Unit Unit S p} {d : H.Data} {state : Prop}
    {post : S → H.Data → Prop} {err : Errors p}
    (cert : Checked s (proj.f d) state (fun a _ => post a d) err) :
    Checked (onHost proj s) d state post err := by
  simp only [Checked, eval_onHost] at cert ⊢
  exact cert

/-- **Replace the final output maps, keeping the script's own output.** `joinOn back glue s`
runs `s` and ends with `glue` of two parts: the oracles that `back` reads from the scope `s`
starts in, and the oracles `s` hands on. As in `handOn`, at each oracle message `back` moves to
the larger scope by dropping the new oracle. Nothing else changes. -/
def joinOn {B Post : OracleBundle} : {m : Choreo.Mode} → {c : Choreo.OracleScope} →
    {Out : OracleBundle} → {P Q S : Type} → {p : m.Tree} → OracleMap c.bundle B →
    OracleMap (B.sum Out) Post → Choreo m c Out P Q S p → Choreo m c Post P Q S p
  | _, _, _, _, _, _, _, back, glue, .finish out decision =>
      .finish (glue.comp (back.pair out)) decision
  | _, _, _, _, _, _, _, back, glue, .send X msg k => .send X msg fun x => joinOn back glue (k x)
  | _, c, _, _, _, _, _, back, glue, .sendOracle X I msg k =>
      .sendOracle X I msg fun h =>
        joinOn (back.comp (OracleMap.fst c.bundle (OracleBundle.of X I))) glue (k h)
  | _, _, _, _, _, _, _, back, glue, .challenge C k =>
      .challenge C fun ch => joinOn back glue (k ch)
  | _, _, _, _, _, _, _, back, glue, .proverUpdate step k =>
      .proverUpdate step (joinOn back glue k)
  | _, _, _, _, _, _, _, back, glue, .verifierRun prog k =>
      .verifierRun prog fun a => joinOn back glue (k a)

/-- The run of `joinOn back glue s` has the checks and output statement of `s`, and ends with
`glue` of `back` of the data it started from and the output data of `s`. -/
theorem eval_joinOn {B Post : OracleBundle} : {m : Choreo.Mode} → {c : Choreo.OracleScope} →
    {Out : OracleBundle} → {P Q S : Type} → {p : m.Tree} → (back : OracleMap c.bundle B) →
    (glue : OracleMap (B.sum Out) Post) → (s : Choreo m c Out P Q S p) →
    (d : c.bundle.Data) → (tr : Generic.Transcript m.roles p) →
    (joinOn back glue s).eval d tr =
      ((s.eval d tr).1, (s.eval d tr).2.1, glue.f (back.f d, (s.eval d tr).2.2))
  | _, _, _, _, _, _, _, _, _, .finish _ _, _, ⟨⟩ => rfl
  | .plain, _, _, _, _, _, _, back, glue, .send _ _ k, d, ⟨x, tr⟩ =>
      eval_joinOn back glue (k x) d tr
  | .oracle, _, _, _, _, _, _, back, glue, .send _ _ k, d, ⟨x, tr⟩ =>
      eval_joinOn back glue (k x) d tr
  | .oracle, c, _, _, _, _, _, back, glue, .sendOracle X I _ k, d, ⟨x, tr⟩ =>
      eval_joinOn (c := .extend c (OracleBundle.of X I))
        (back.comp (OracleMap.fst c.bundle (OracleBundle.of X I))) glue
        (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) tr
  | .plain, _, _, _, _, _, _, back, glue, .challenge _ k, d, ⟨ch, tr⟩ =>
      eval_joinOn back glue (k ch) d tr
  | .oracle, _, _, _, _, _, _, back, glue, .challenge _ k, d, ⟨ch, tr⟩ =>
      eval_joinOn back glue (k ch) d tr
  | _, _, _, _, _, _, _, back, glue, .proverUpdate _ k, d, tr => eval_joinOn back glue k d tr
  | _, _, _, _, _, _, _, back, glue, .verifierRun _ k, d, tr => by
      simp only [joinOn, Choreo.eval, eval_joinOn back glue (k _) d tr]

/-- **`joinOn` on a public script.** It replaces each final output map `out` by `glue` of
`back` paired with `out`, as `joinOn` does, and keeps every challenge, oracle handle and verifier
computation. -/
def joinOnPublic {B Post : OracleBundle} : {m : Choreo.Mode} → {c : Choreo.OracleScope} →
    {Out : OracleBundle} → {S : Type} → {p : m.Tree} → OracleMap c.bundle B →
    OracleMap (B.sum Out) Post → Choreo.Public m c Out S p → Choreo.Public m c Post S p
  | _, _, _, _, _, back, glue, .finish out decision =>
      .finish (glue.comp (back.pair out)) decision
  | _, _, _, _, _, back, glue, .send X k => .send X fun x => joinOnPublic back glue (k x)
  | _, c, _, _, _, back, glue, .sendOracle X I k =>
      .sendOracle X I fun h =>
        joinOnPublic (c := .extend c (OracleBundle.of X I))
          (back.comp (OracleMap.fst c.bundle (OracleBundle.of X I))) glue (k h)
  | _, _, _, _, _, back, glue, .challenge C k =>
      .challenge C fun ch => joinOnPublic back glue (k ch)
  | _, _, _, _, _, back, glue, .verifierRun prog k =>
      .verifierRun prog fun a => joinOnPublic back glue (k a)

/-- **The public part of `joinOn back glue s` is `joinOnPublic` of the public part of `s`.** The
replaced output maps read only the oracles in scope, never a prover message, so the verifier of
the joined script is determined by the verifier of `s`. -/
theorem toPublic_joinOn {B Post : OracleBundle} : {m : Choreo.Mode} → {c : Choreo.OracleScope} →
    {Out : OracleBundle} → {P Q S : Type} → {p : m.Tree} → (back : OracleMap c.bundle B) →
    (glue : OracleMap (B.sum Out) Post) → (s : Choreo m c Out P Q S p) →
    (joinOn back glue s).toPublic = joinOnPublic back glue s.toPublic
  | _, _, _, _, _, _, _, _, _, .finish _ _ => rfl
  | .plain, _, _, _, _, _, _, back, glue, .send X _ k =>
      congrArg (Choreo.Public.send X) (funext fun x => toPublic_joinOn back glue (k x))
  | .oracle, _, _, _, _, _, _, back, glue, .send X _ k =>
      congrArg (Choreo.Public.send X) (funext fun x => toPublic_joinOn back glue (k x))
  | .oracle, c, _, _, _, _, _, back, glue, .sendOracle X I _ k =>
      congrArg (Choreo.Public.sendOracle X I) (funext fun h =>
        toPublic_joinOn (c := .extend c (OracleBundle.of X I))
          (back.comp (OracleMap.fst c.bundle (OracleBundle.of X I))) glue (k h))
  | _, _, _, _, _, _, _, back, glue, .challenge C k =>
      congrArg (Choreo.Public.challenge C) (funext fun ch => toPublic_joinOn back glue (k ch))
  | _, _, _, _, _, _, _, back, glue, .proverUpdate _ k => toPublic_joinOn back glue k
  | _, _, _, _, _, _, _, back, glue, .verifierRun _ k =>
      congrArg (Choreo.Public.verifierRun _) (funext fun a => toPublic_joinOn back glue (k a))

/-- **Run a script on a projection of the host's bundle and hand on what it adds.** The script
`s` reads its input oracles through `proj` from the host's committed oracles. Its run ends with
`glue` of the host's oracles, unchanged, and the oracles `s` hands on. For the Xbigint front's
tail, `s` hands on the configured bits with the auxiliary payload, which the verifier commits
after the head (`crates/binary-jolt-verifier/src/bitz/front.rs:439`), and the glue keeps the
payload beside the host's commitments, where the later openings read it. -/
def onHostJoin {H In Out Post : OracleBundle} {P Q S : Type} {p : OracleProtocolSpec}
    (proj : OracleMap H In) (glue : OracleMap (H.sum Out) Post)
    (s : Choreo .oracle (.base In) Out P Q S p) : Choreo .oracle (.base H) Post P Q S p :=
  joinOn (OracleMap.id H) glue (s.mapBundle (c' := .base H) proj)

/-- **The glue that keeps the payload on the right.** The script hands on its input bundle `In`
with the payload `Pay` added; the next stage reads the host's bundle `H` with `Pay` added. -/
def payloadJoin (H In Pay : OracleBundle) : OracleMap (H.sum (In.sum Pay)) (H.sum Pay) :=
  (OracleMap.id H).par (OracleMap.snd In Pay)

variable {Post : OracleBundle}

/-- The run of `onHostJoin proj glue s` on the host's data `d` has the checks and output
statement of `s` on `proj` of `d`, and ends with `glue` of `d` and the output data of `s`. -/
theorem eval_onHostJoin {P Q : Type} (proj : OracleMap H In) (glue : OracleMap (H.sum Out) Post)
    (s : Choreo .oracle (.base In) Out P Q S p) (d : H.Data)
    (tr : Generic.Transcript oracleRoles p) :
    (onHostJoin proj glue s).eval d tr =
      ((s.eval (proj.f d) tr).1, (s.eval (proj.f d) tr).2.1,
        glue.f (d, (s.eval (proj.f d) tr).2.2)) := by
  rw [onHostJoin, eval_joinOn, Choreo.eval_mapBundle]
  rfl

/-- **The public part of the joined script is the script's public part, moved to the host's
bundle along `proj` and joined.** So two scripts with the same public part, run on the host
through the same `proj` and `glue`, have the same verifier. -/
theorem toPublic_onHostJoin {P Q : Type} (proj : OracleMap H In)
    (glue : OracleMap (H.sum Out) Post) (s : Choreo .oracle (.base In) Out P Q S p) :
    (onHostJoin proj glue s).toPublic =
      joinOnPublic (c := .base H) (OracleMap.id H) glue
        (s.toPublic.mapBundle (c' := .base H) proj) := by
  rw [onHostJoin, toPublic_joinOn, Choreo.toPublic_mapBundle]

/-- **The joined script keeps the host's data.** Let `strip` read the host's part back from the
glued bundle. Then on every data and transcript, the host's part of the output data is the
data the run started from. -/
theorem onHostJoin_keepsBase {P Q : Type} (proj : OracleMap H In)
    {glue : OracleMap (H.sum Out) Post} {strip : OracleMap Post H}
    (law : ∀ x, strip.f (glue.f x) = x.1) (s : Choreo .oracle (.base In) Out P Q S p)
    (d : H.Data) (tr : Generic.Transcript oracleRoles p) :
    strip.f ((onHostJoin proj glue s).eval d tr).2.2 = d := by
  rw [eval_onHostJoin]
  exact law _

/-- **A certificate of the script on the projected data lifts to the joined script.** Let `s`
carry `state` to `post` on `proj` of the host's data `d`, with `post` read at `glue` of `d` and
the output data of `s`, at the errors `err`. Then `onHostJoin proj glue s` carries `state` to
`post` on `d` at the same errors. Unlike `onHost_checked`, the end claim may read the oracles
that `s` hands on, such as the auxiliary payload. -/
theorem onHostJoin_checked [Choreo.HasUniformChallenges p] {proj : OracleMap H In}
    {glue : OracleMap (H.sum Out) Post} {s : Choreo .oracle (.base In) Out Unit Unit S p}
    {d : H.Data} {state : Prop} {post : S → Post.Data → Prop} {err : Errors p}
    (cert : Checked s (proj.f d) state (fun a o => post a (glue.f (d, o))) err) :
    Checked (onHostJoin proj glue s) d state post err := by
  simp only [Checked, eval_onHostJoin] at cert ⊢
  exact cert

end BinaryJoltQed.Piop.Integer
