import BinaryJoltQed.Piop.Stages.MapOut
import BinaryJoltQed.Piop.Stages.M.Outer.Batch

/-!
# The sparse prologue of `spartan.outer` as a list of draws

Before the batch of `spartan.outer` on RV64IM the verifier draws the challenges of the sparse
checks, block by block in opcode order: for a comparison block `τ, ξ, α, β`, for a decoder block
the coefficients `c_Q, c_G`, for a sign-extension block `τ, ξ`
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:703-825`, `draw_in`). Each draw is one
challenge: it checks nothing and turns a claim `Before x` on the committed data into a claim
`After x c` at the drawn challenge `c` (`SparseDraw`).

`sparsePrologueStage steps` runs the draws of the list `steps` in order on the claims `x`: its
input claims are every step's claim before its draw (`SparseBefore`), and its output is `x`
with the draws `c`, at which every step's claim after its draw holds (`SparseAfter`). The
verifier checks nothing and outputs `x` with the challenges of its transcript
(`eval_sparsePrologue`); the error is the sum of the steps' errors
(`sparsePrologueStage_errBound`).

Each step names the hosted group of the outer batch that reads its challenge: the comparison or
decoder member, and the empty group for a sign extension, whose zero claim no member hosts
(`sparse.rs:804-814`). `sparseGroup steps` joins these groups in the order of the list, and the
claim after every draw is the groups' input claims beside the unhosted claims
(`sparseAfter_iff`).

## Main definitions

* `SparseDraw`: one draw of the prologue, with the hosted group that reads it.
* `SparseDraws`, `SparseBefore`, `SparseAfter`: the draws of a list of steps and their claims.
* `sparsePrologueStage`, `sparsePrologueTranscript`: the draws in order, and their transcript.
* `SparseOut`, `sparseGroup`: the joined hosted groups of the steps, and their output claims.
* `SparseHosted`, `SparseUnhosted`, `SparseEndpoints`: the groups' input claims, the claims no
  group reads, and the groups' output claims.

## Main statements

* `eval_sparsePrologue`: the verifier draws the challenges, checks nothing and outputs them.
* `sparsePrologueStage_cert`, `sparsePrologueStage_errBound`: it is certified, at the sum of the
  steps' errors.
* `sparseGroup_facts`, `sparseGroup_pre`, `sparseGroup_post`, `sparseAfter_iff`: the joined
  group satisfies its member facts, and its claims are those of the steps.

## Implementation notes

The draws run on the claims `x` beside the draws made so far (`sparseFrom`): the claim after an
earlier draw rides beside the later draws, and every later step's claim before its draw rides
beside an earlier one. Each step's stage is therefore given for every type `S` of claims, read
as claims on `x` through a map `S → X`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive OracleComp
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {O : OracleBundle} {X : Type}

/-- **One draw of the sparse prologue.** The verifier draws one challenge of type `Draws`; from
the claim `Before x` it gives the claim `After x c` at every challenge `c`, and from a false one
a true `After x c` with probability at most `loss`, beside any other claims that it leaves
alone (`cert`). The group is the hosted group of the outer batch that reads the claims and the
challenge; the claim after the draw is its input claim beside the part `Unhosted` that no member
reads. -/
structure SparseDraw (O : OracleBundle) (X : Type) where
  /-- The type of the challenge. -/
  Draws : Type
  /-- The challenge is drawn uniformly. -/
  [sampleable : SampleableType Draws]
  /-- The claim before the draw. -/
  Before : X → O.Data → Prop
  /-- The claim at the drawn challenge. -/
  After : X → Draws → O.Data → Prop
  /-- The error of the draw. -/
  loss : ℝ≥0∞
  /-- The draw is certified beside any claims `Carry` on claims `S` read as `f s : X`. -/
  cert : ∀ {S : Type} (f : S → X) (Carry : S → O.Data → Prop),
    (drawStage Draws (fun s d => Before (f s) d ∧ Carry s d)
      (fun y d => After (f y.claims) y.value d ∧ Carry y.claims d) loss).Cert
  /-- The output claims of the hosted group. -/
  Out : Type
  /-- The hosted group that reads the claims and the challenge. -/
  group : HostedGroup O (X × Draws) Out
  /-- The group satisfies its member facts. -/
  facts : group.MemberFacts
  /-- The group defers no member. -/
  undeferred : group.deferred = none
  /-- The part of the claim after the draw that no hosted member reads. -/
  Unhosted : X → Draws → O.Data → Prop
  /-- The claim after the draw is the group's input claim beside its unhosted part. -/
  after_iff : ∀ x c d, After x c d ↔ group.Pre (x, c) d ∧ Unhosted x c d

attribute [instance] SparseDraw.sampleable

namespace SparseDraw

/-- **The draw on claims `S`**, read as claims on `x` through `f`, beside the claims `Carry`. -/
abbrev stage (t : SparseDraw O X) {S : Type} (f : S → X) (Carry : S → O.Data → Prop) :
    Stage O S (WithValue S t.Draws) :=
  drawStage t.Draws (fun s d => t.Before (f s) d ∧ Carry s d)
    (fun y d => t.After (f y.claims) y.value d ∧ Carry y.claims d) t.loss

/-- The verifier of one draw outputs the claims with the drawn challenge and checks nothing. -/
theorem eval_stage (t : SparseDraw O X) {S : Type} (f : S → X) (Carry : S → O.Data → Prop)
    (s : S) (d : O.Data) (c : t.Draws) :
    ((t.stage f Carry).script s).eval d ⟨c, ⟨⟩⟩ = ([], ⟨s, c⟩, d) :=
  rfl

end SparseDraw

/-- The draws of the steps, one challenge per step in order. -/
def SparseDraws : List (SparseDraw O X) → Type
  | [] => Unit
  | t :: ts => t.Draws × SparseDraws ts

/-- **Every step's claim before its draw.** -/
def SparseBefore : List (SparseDraw O X) → X → O.Data → Prop
  | [], _, _ => True
  | t :: ts, x, d => t.Before x d ∧ SparseBefore ts x d

/-- **Every step's claim after its draw**, each at its own challenge. -/
def SparseAfter : (steps : List (SparseDraw O X)) → X → SparseDraws steps → O.Data → Prop
  | [], _, _, _ => True
  | t :: ts, x, c, d => t.After x c.1 d ∧ SparseAfter ts x c.2 d

/-- **The draws of `steps` beside the claims `Carry`**, on claims `S` read as `f s : X`: the first
step's draw beside the later steps' claims before their draws, then the later draws beside its
claim after the draw. -/
def sparseFrom : (steps : List (SparseDraw O X)) → {S : Type} → (S → X) →
    (S → O.Data → Prop) → Stage O S (WithValue S (SparseDraws steps))
  | [], _, f, Carry => (passStage Carry).mapOut (fun s => ⟨s, ()⟩)
      (fun s d => SparseBefore [] (f s) d ∧ Carry s d)
      (fun y d => SparseAfter [] (f y.claims) y.value d ∧ Carry y.claims d)
  | t :: ts, S, f, Carry =>
    ((t.stage f fun s d => SparseBefore ts (f s) d ∧ Carry s d).seq
      (sparseFrom ts (fun y : WithValue S t.Draws => f y.claims)
        fun y d => t.After (f y.claims) y.value d ∧ Carry y.claims d) id).mapOut
      (fun z => ⟨z.claims.claims, (z.claims.value, z.value)⟩)
      (fun s d => SparseBefore (t :: ts) (f s) d ∧ Carry s d)
      (fun y d => SparseAfter (t :: ts) (f y.claims) y.value d ∧ Carry y.claims d)

/-- The transcript of `sparseFrom`: the challenges in order. -/
def sparseFromTranscript : (steps : List (SparseDraw O X)) → {S : Type} → (f : S → X) →
    (Carry : S → O.Data → Prop) → SparseDraws steps →
    OracleTranscript (sparseFrom steps f Carry).spec
  | [], _, _, _, _ => Stage.mapOutTranscript _ ⟨⟩
  | _ :: ts, _, _, _, c =>
    Stage.mapOutTranscript _ (Stage.seqTranscript _ _ ⟨c.1, ⟨⟩⟩ (sparseFromTranscript ts _ _ c.2))

/-- The input claims of `sparseFrom`: every step's claim before its draw, beside `Carry`. -/
theorem sparseFrom_pre : ∀ (steps : List (SparseDraw O X)) {S : Type} (f : S → X)
    (Carry : S → O.Data → Prop) (s : S) (d : O.Data),
    (sparseFrom steps f Carry).Pre s d ↔ SparseBefore steps (f s) d ∧ Carry s d
  | [], _, _, _, _, _ => Iff.rfl
  | _ :: _, _, _, _, _, _ => Iff.rfl

/-- The output claims of `sparseFrom`: every step's claim after its draw, beside `Carry`. -/
theorem sparseFrom_post : ∀ (steps : List (SparseDraw O X)) {S : Type} (f : S → X)
    (Carry : S → O.Data → Prop) (y : WithValue S (SparseDraws steps)) (d : O.Data),
    (sparseFrom steps f Carry).Post y d ↔
      SparseAfter steps (f y.claims) y.value d ∧ Carry y.claims d
  | [], _, _, _, _, _ => Iff.rfl
  | _ :: _, _, _, _, _, _ => Iff.rfl

/-- **The sparse draws in sequence are certified**: each draw is certified, and the claim after
one draw, beside the claims before the later draws, is the input claim of the rest. -/
theorem sparseFrom_cert : ∀ (steps : List (SparseDraw O X)) {S : Type} (f : S → X)
    (Carry : S → O.Data → Prop), (sparseFrom steps f Carry).Cert
  | [], _, _, Carry => (passStage_cert Carry).mapOut (fun _ _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩)
      fun _ _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | t :: ts, _, f, Carry =>
    ((t.cert f fun s d => SparseBefore ts (f s) d ∧ Carry s d).seq (sparseFrom_cert ts _ _)
      fun y d => and_left_comm.trans (sparseFrom_pre ts (fun y : WithValue _ t.Draws => f y.claims)
        (fun y d => t.After (f y.claims) y.value d ∧ Carry y.claims d) y d).symm).mapOut
      (fun _ _ => and_assoc) fun z d => (sparseFrom_post ts (fun y : WithValue _ t.Draws =>
        f y.claims) (fun y d => t.After (f y.claims) y.value d ∧ Carry y.claims d) z d).trans
        ⟨fun ⟨a, b, c⟩ => ⟨⟨b, a⟩, c⟩, fun ⟨⟨b, a⟩, c⟩ => ⟨a, b, c⟩⟩

/-- **The error of the sparse draws in sequence** is the sum of the draws' errors. -/
theorem sparseFrom_errBound : ∀ (steps : List (SparseDraw O X)) {S : Type} (f : S → X)
    (Carry : S → O.Data → Prop), (sparseFrom steps f Carry).errBound = (steps.map (·.loss)).sum
  | [], _, _, _ => rfl
  | t :: ts, _, _, _ => by
    rw [List.map_cons, List.sum_cons, ← sparseFrom_errBound ts]
    rfl

/-- **The verifier of the sparse draws**: on the draws `c` it checks nothing, outputs the claims
`s` beside `c`, and keeps the committed data. -/
theorem eval_sparseFrom : ∀ (steps : List (SparseDraw O X)) {S : Type} (f : S → X)
    (Carry : S → O.Data → Prop) (s : S) (d : O.Data) (c : SparseDraws steps),
    ((sparseFrom steps f Carry).script s).eval d (sparseFromTranscript steps f Carry c) =
      ([], ⟨s, c⟩, d)
  | [], _, _, _, _, _, () => rfl
  | t :: ts, S, f, Carry, s, d, (c, cs) => by
    refine (Stage.eval_mapOut _ _ _ _ s d _).trans ?_
    dsimp only
    erw [Stage.eval_seq]
    dsimp only
    erw [SparseDraw.eval_stage]
    dsimp only
    erw [eval_sparseFrom ts]
    rfl

variable (steps : List (SparseDraw O X))

/-- **The sparse prologue**: the verifier draws the challenges of `steps` in order. From the
claims `x` at which every step's claim before its draw holds, it outputs `x` with the draws, at
which every step's claim after its draw holds.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:703-825` (`draw_in`) -/
def sparsePrologueStage : Stage O X (WithValue X (SparseDraws steps)) :=
  (sparseFrom steps id fun _ _ => True).mapOut id (SparseBefore steps)
    fun y d => SparseAfter steps y.claims y.value d

/-- **The transcript of the sparse prologue**: the draws `c`, one challenge per step in order. -/
def sparsePrologueTranscript (c : SparseDraws steps) :
    OracleTranscript (sparsePrologueStage steps).spec :=
  Stage.mapOutTranscript _ (sparseFromTranscript steps id _ c)

/-- **The verifier of the sparse prologue.** On the draws `c` it checks nothing, outputs the
claims `x` with `c`, and leaves the committed data unchanged.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:703-825` -/
theorem eval_sparsePrologue (x : X) (d : O.Data) (c : SparseDraws steps) :
    ((sparsePrologueStage steps).script x).eval d (sparsePrologueTranscript steps c) =
      ([], ⟨x, c⟩, d) :=
  (Stage.eval_mapOut _ _ _ _ x d _).trans (by rw [eval_sparseFrom]; rfl)

/-- **The sparse prologue is certified**: each draw is, from every step's claim before its draw
to every step's claim at its challenge. -/
theorem sparsePrologueStage_cert : (sparsePrologueStage steps).Cert :=
  (sparseFrom_cert steps id _).mapOut
    (fun x d => ((sparseFrom_pre steps id _ x d).trans ⟨And.left, fun h => ⟨h, trivial⟩⟩).symm)
    fun y d => (sparseFrom_post steps id _ y d).trans ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- **The error of the sparse prologue** is the sum of the steps' errors. -/
theorem sparsePrologueStage_errBound :
    (sparsePrologueStage steps).errBound = (steps.map (·.loss)).sum :=
  sparseFrom_errBound steps id _

/-! ## The hosted groups of the steps -/

/-- The output claims of the steps' groups, in order. -/
def SparseOut : List (SparseDraw O X) → Type
  | [] => Unit
  | t :: ts => t.Out × SparseOut ts

/-- **The steps' groups joined**, in the order of the list, on the claims with the draws: the
first step's group, reading the claims and its challenge, beside the join of the rest
(`hostExtend`), both tail-aligned in `max` of their rounds. -/
def sparseGroup : (steps : List (SparseDraw O X)) →
    HostedGroup O (WithValue X (SparseDraws steps)) (SparseOut steps)
  | [] => HostedGroup.empty
  | t :: ts => ((hostExtend (t.group.comap fun y : WithValue X (SparseDraws (t :: ts)) =>
      (y.claims, y.value.1)).toBatch ((sparseGroup ts).comap fun y => ⟨y.claims, y.value.2⟩)
      ).toGroup).comap fun y => (y, y)

/-- **The groups' input claims**: every step's group at its challenge. -/
def SparseHosted : (steps : List (SparseDraw O X)) → X → SparseDraws steps → O.Data → Prop
  | [], _, _, _ => True
  | t :: ts, x, c, d => t.group.Pre (x, c.1) d ∧ SparseHosted ts x c.2 d

/-- **The claims that no group reads**: every step's unhosted claim at its challenge. -/
def SparseUnhosted : (steps : List (SparseDraw O X)) → X → SparseDraws steps → O.Data → Prop
  | [], _, _, _ => True
  | t :: ts, x, c, d => t.Unhosted x c.1 d ∧ SparseUnhosted ts x c.2 d

/-- **The groups' output claims**: those of every step's group. -/
def SparseEndpoints : (steps : List (SparseDraw O X)) → SparseOut steps → O.Data → Prop
  | [], _, _ => True
  | t :: ts, o, d => t.group.Post o.1 d ∧ SparseEndpoints ts o.2 d

/-- **The joined groups satisfy their member facts and defer no member.** -/
theorem sparseGroup_facts : ∀ steps : List (SparseDraw O X),
    (sparseGroup steps).MemberFacts ∧ (sparseGroup steps).deferred = none
  | [] => ⟨HostedGroup.empty_memberFacts, rfl⟩
  | t :: ts => by
    obtain ⟨rest, none⟩ := sparseGroup_facts ts
    exact ⟨((hostExtend_memberFacts
      (t.facts.comap fun y : WithValue X (SparseDraws (t :: ts)) => (y.claims, y.value.1))
      (rest.comap fun y : WithValue X (SparseDraws (t :: ts)) => ⟨y.claims, y.value.2⟩)
      (.inl t.undeferred)).toGroup).comap fun y => (y, y),
      (hostExtend_deferred_eq_none _ _).mpr ⟨t.undeferred, none⟩⟩

/-- **The input claims of the joined groups** are those of every step's group. -/
theorem sparseGroup_pre : ∀ (steps : List (SparseDraw O X)) (y : WithValue X (SparseDraws steps))
    (d : O.Data), (sparseGroup steps).Pre y d ↔ SparseHosted steps y.claims y.value d
  | [], _, _ => Iff.rfl
  | _ :: ts, _, d => and_congr Iff.rfl (sparseGroup_pre ts _ d)

/-- **The output claims of the joined groups** are those of every step's group. -/
theorem sparseGroup_post : ∀ (steps : List (SparseDraw O X)) (o : SparseOut steps) (d : O.Data),
    (sparseGroup steps).Post o d ↔ SparseEndpoints steps o d
  | [], _, _ => Iff.rfl
  | _ :: ts, _, d => and_congr Iff.rfl (sparseGroup_post ts _ d)

/-- **The claims after every draw are the groups' input claims beside the unhosted claims.** -/
theorem sparseAfter_iff : ∀ (steps : List (SparseDraw O X)) (x : X) (c : SparseDraws steps)
    (d : O.Data), SparseAfter steps x c d ↔ SparseHosted steps x c d ∧ SparseUnhosted steps x c d
  | [], _, _, _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  | t :: ts, x, c, d => by
    rw [SparseAfter, SparseHosted, SparseUnhosted, t.after_iff, sparseAfter_iff ts]
    exact and_and_and_comm

end BinaryJoltQed.Piop.Stages
