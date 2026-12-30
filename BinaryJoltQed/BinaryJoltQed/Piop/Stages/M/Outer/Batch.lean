import BinaryJoltQed.Piop.Stages.HostedBatchCert
import BinaryJoltQed.Piop.Stages.M.Outer.Prologue

/-!
# The hosted batch of `spartan.outer` on RV64IM

On RV64IM with a reserved M table the batch of `spartan.outer` runs, beside the native member of
`6 + t` rounds of degree three, the hosted members of the sparse checks and the auxiliary member,
in this order: for each reserved M block in opcode order its comparison member, then its decoder
member, then the auxiliary member when the front committed the auxiliary payload
(`crates/binary-jolt-verifier/src/verifier/outer.rs:222-241`, `Outer::hosted`, and the member
shapes of `SparseGeometry::new`, `crates/binary-jolt-verifier/src/bitz/sparse.rs:386-438`).
No GF(2^128) product member is hosted on RV64IM: those come from the records of Xgf128
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:478-487`).

The merged batch has `N = max (6 + t) n_h` rounds, `n_h` the largest number of rounds of a hosted
member, and every block is tail-aligned: the native member starts at the native offset
`N − (6 + t)`, which is positive when a comparison member (`12 + ℓ` rounds), a decoder member
(`log w + 6 + ℓ`) or the auxiliary member (`8 + aux_log_rows`) is longer than the native one
(`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule`, lines 156-169).

Here the hosted members are the groups of the prologue's steps (`DrawStep.group`), joined into one
hosted group (`HostedGroup.join`); a sign extension contributes the empty group. `hostExtend`
merges the join into the native batch, and `HostedGroup.keepInput` passes the prologue's claims
and draws to the output, so that the claims the batch does not read pass through it.

## Main definitions

* `Batch.toGroup`, `HostedGroup.comap`, `Batch.comap`, `HostedGroup.empty`,
  `HostedGroup.keepInput`: a batch read as a hosted group, a group or a batch read through a map
  of its input claims, the group with no member, and a group that outputs its input claims.
* `JoinOut`, `HostedGroup.join`: `n` hosted groups as one, tail-aligned.
* `prologueGroup`: the groups of the prologue's steps, joined.
* `hostedOuterBatch`: the native batch extended by `prologueGroup`.

## Main statements

* `HostedGroup.join_memberFacts`, `HostedGroup.join_pre`, `HostedGroup.join_post`: the join
  satisfies its member facts and defers nothing; its claims are those of every group.
* `hostedOuterBatch_memberFacts`: the hosted batch satisfies its member facts.
* `hostedOuterBatch_rounds`, `hostedOuterBatch_coords_native`: its rounds and the native offset.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open scoped ENNReal

variable {O : OracleBundle} {In In' Out : Type}

/-- **A batch read as a hosted group**: the group's terms, output claims and honest values read
the batch's points at the group's point. -/
def Batch.toGroup (B : Batch O In Out) : HostedGroup O In Out where
  Member := B.Member
  rounds := B.rounds
  window := B.window
  degree := B.degree
  degree_pos := B.degree_pos
  deferred := B.deferred
  SentOut := B.SentOut
  claim := B.claim
  term x r := B.term x (B.points x r)
  makeOutput x r := B.makeOutput x (B.points x r)
  summand := B.summand
  honestSent x r := B.honestSent x (B.points x r)
  Pre := B.Pre
  Post := B.Post

/-- A batch read as a group satisfies the group's member facts when it satisfies its own. -/
theorem Batch.MemberFacts.toGroup {B : Batch O In Out} (h : B.MemberFacts) :
    B.toGroup.MemberFacts where
  degree_le := h.degree_le
  claim_of_pre := h.claim_of_pre
  pre_of_claim := h.pre_of_claim
  honest_term := h.honest_term
  honest_post := h.honest_post
  term_of_post := h.term_of_post
  residual_of_post := h.residual_of_post

/-- **A hosted group read through a map `f` of its input claims.** -/
def HostedGroup.comap (G : HostedGroup O In Out) (f : In' → In) : HostedGroup O In' Out where
  Member := G.Member
  rounds := G.rounds
  window := G.window
  degree := G.degree
  degree_pos := G.degree_pos
  deferred := G.deferred
  SentOut := G.SentOut
  claim x := G.claim (f x)
  term x := G.term (f x)
  makeOutput x := G.makeOutput (f x)
  summand x := G.summand (f x)
  honestSent x := G.honestSent (f x)
  Pre x := G.Pre (f x)
  Post := G.Post

/-- **A hosted group read through a map keeps its member facts**: every fact holds at the input
`f x` because it held at every input. -/
theorem HostedGroup.MemberFacts.comap {G : HostedGroup O In Out} (h : G.MemberFacts)
    (f : In' → In) : (G.comap f).MemberFacts where
  degree_le x := h.degree_le (f x)
  claim_of_pre x := h.claim_of_pre (f x)
  pre_of_claim x := h.pre_of_claim (f x)
  honest_term x := h.honest_term (f x)
  honest_post x := h.honest_post (f x)
  term_of_post x := h.term_of_post (f x)
  residual_of_post x := h.residual_of_post (f x)

/-- **A batch read through a map `f` of its input claims.** -/
def Batch.comap (B : Batch O In Out) (f : In' → In) : Batch O In' Out where
  Member := B.Member
  rounds := B.rounds
  window := B.window
  degree := B.degree
  degree_pos := B.degree_pos
  deferred := B.deferred
  Points := B.Points
  SentOut := B.SentOut
  points x := B.points (f x)
  claim x := B.claim (f x)
  term x := B.term (f x)
  makeOutput x := B.makeOutput (f x)
  summand x := B.summand (f x)
  honestSent x := B.honestSent (f x)
  Pre x := B.Pre (f x)
  Post := B.Post

/-- **A batch read through a map keeps its member facts**, input by input. -/
theorem Batch.MemberFacts.comap {B : Batch O In Out} (h : B.MemberFacts) (f : In' → In) :
    (B.comap f).MemberFacts where
  degree_le x := h.degree_le (f x)
  claim_of_pre x := h.claim_of_pre (f x)
  pre_of_claim x := h.pre_of_claim (f x)
  honest_term x := h.honest_term (f x)
  honest_post x := h.honest_post (f x)
  term_of_post x := h.term_of_post (f x)
  residual_of_post x := h.residual_of_post (f x)

/-- **The group with no member**: no round, nothing sent, and trivial claims. A sign extension
hosts no member (`crates/binary-jolt-verifier/src/bitz/sparse.rs:806-816`). -/
def HostedGroup.empty : HostedGroup O In Unit where
  Member := Empty
  rounds := 0
  window := Empty.elim
  degree := Fin.elim0
  degree_pos j := j.elim0
  deferred := none
  SentOut := Unit
  claim _ := Empty.elim
  term _ _ _ := Empty.elim
  makeOutput _ _ _ _ _ := ()
  summand _ _ := nofun
  honestSent _ _ _ := ()
  Pre _ _ := True
  Post _ _ := True

/-- **The group with no member satisfies the member facts**: there is no member to check, and its
input and output claims are `True`. -/
theorem HostedGroup.empty_memberFacts : (HostedGroup.empty (O := O) (In := In)).MemberFacts where
  degree_le _ _ m := m.elim
  claim_of_pre _ _ _ m := m.elim
  pre_of_claim _ _ _ := trivial
  honest_term _ _ _ m := m.elim
  honest_post _ _ _ _ _ := trivial
  term_of_post _ _ _ _ _ _ _ m := m.elim
  residual_of_post _ _ _ _ _ _ _ m := m.elim

/-- **A group that also outputs its input claims**, with the group's output claims. -/
def HostedGroup.keepInput (G : HostedGroup O In Out) : HostedGroup O In (In × Out) where
  Member := G.Member
  rounds := G.rounds
  window := G.window
  degree := G.degree
  degree_pos := G.degree_pos
  deferred := G.deferred
  SentOut := G.SentOut
  claim := G.claim
  term := G.term
  makeOutput x r β sent residual := (x, G.makeOutput x r β sent residual)
  summand := G.summand
  honestSent := G.honestSent
  Pre := G.Pre
  Post y := G.Post y.2

/-- **A group that passes its input to its output keeps its member facts**: the members, their
claims and their degrees are those of the group. -/
theorem HostedGroup.MemberFacts.keepInput {G : HostedGroup O In Out} (h : G.MemberFacts) :
    G.keepInput.MemberFacts where
  degree_le := h.degree_le
  claim_of_pre := h.claim_of_pre
  pre_of_claim := h.pre_of_claim
  honest_term := h.honest_term
  honest_post := h.honest_post
  term_of_post := h.term_of_post
  residual_of_post := h.residual_of_post

/-- The output claims of `n` groups joined: those of the first group, then those of the rest. -/
def JoinOut : (n : ℕ) → (Fin n → Type) → Type
  | 0, _ => Unit
  | n + 1, Out => Out 0 × JoinOut n fun i => Out i.succ

/-- The output claims of group `i` among those of the join. -/
def JoinOut.get : {n : ℕ} → {Out : Fin n → Type} → JoinOut n Out → (i : Fin n) → Out i
  | 0, _, _, i => i.elim0
  | _ + 1, Out, y, i => Fin.cases (motive := Out) y.1 (fun j => JoinOut.get y.2 j) i

/-- **`n` hosted groups joined into one**, on the same input claims: the first group beside the
join of the rest (`hostExtend`), both tail-aligned in `max` of their rounds. The members are those
of the groups in order, and one batching coefficient per member is drawn by the batch that hosts
the join. -/
def HostedGroup.join : (n : ℕ) → {Out : Fin n → Type} →
    ((i : Fin n) → HostedGroup O In (Out i)) → HostedGroup O In (JoinOut n Out)
  | 0, _, _ => HostedGroup.empty
  | n + 1, _, G =>
    ((hostExtend (G 0).toBatch (HostedGroup.join n fun i => G i.succ)).toGroup).comap
      fun x => (x, x)

/-- **The join satisfies its member facts and defers no member** when every group does. -/
theorem HostedGroup.join_memberFacts : ∀ (n : ℕ) {Out : Fin n → Type}
    (G : (i : Fin n) → HostedGroup O In (Out i)), (∀ i, (G i).MemberFacts) →
    (∀ i, (G i).deferred = none) →
    (HostedGroup.join n G).MemberFacts ∧ (HostedGroup.join n G).deferred = none
  | 0, _, _, _, _ => ⟨HostedGroup.empty_memberFacts, rfl⟩
  | n + 1, _, G, facts, undeferred => by
    obtain ⟨rest, none⟩ := HostedGroup.join_memberFacts n (fun i => G i.succ)
      (fun i => facts i.succ) fun i => undeferred i.succ
    exact ⟨((hostExtend_memberFacts (facts 0) rest (.inl (undeferred 0))).toGroup).comap _,
      (hostExtend_deferred_eq_none _ _).mpr ⟨undeferred 0, none⟩⟩

/-- **The input claims of the join** are those of every group. -/
theorem HostedGroup.join_pre : ∀ (n : ℕ) {Out : Fin n → Type}
    (G : (i : Fin n) → HostedGroup O In (Out i)) (x : In) (d : O.Data),
    (HostedGroup.join n G).Pre x d ↔ ∀ i, (G i).Pre x d
  | 0, _, _, _, _ => ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | n + 1, _, G, x, d => by
    refine (and_congr Iff.rfl (HostedGroup.join_pre n (fun i => G i.succ) x d)).trans ?_
    exact (Fin.forall_fin_succ (P := fun i => (G i).Pre x d)).symm

/-- **The output claims of the join** are those of every group. -/
theorem HostedGroup.join_post : ∀ (n : ℕ) {Out : Fin n → Type}
    (G : (i : Fin n) → HostedGroup O In (Out i)) (y : JoinOut n Out) (d : O.Data),
    (HostedGroup.join n G).Post y d ↔ ∀ i, (G i).Post (y.get i) d
  | 0, _, _, _, _ => ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | n + 1, _, G, y, d => by
    refine (and_congr Iff.rfl (HostedGroup.join_post n (fun i => G i.succ) y.2 d)).trans ?_
    exact (Fin.forall_fin_succ (P := fun i => (G i).Post (y.get i) d)).symm

variable {X : Type} {n : ℕ} (steps : Fin n → DrawStep O X)

/-- **The hosted groups of the prologue's steps**, joined, each reading the claims and its own
challenge, and passing the prologue's claims and draws to the output. -/
def prologueGroup : HostedGroup O (PrologueState steps)
    (PrologueState steps × JoinOut n fun i => (steps i).Out) :=
  (HostedGroup.join n fun i => (steps i).group.comap fun s => (s.1, s.2 i)).keepInput

/-- **The hosted groups of the prologue satisfy the member facts and defer nothing**: each step's
group does, read at its own challenge, and a join of such groups does. -/
theorem prologueGroup_memberFacts :
    (prologueGroup steps).MemberFacts ∧ (prologueGroup steps).deferred = none :=
  let h := HostedGroup.join_memberFacts n
    (fun i => (steps i).group.comap fun s : PrologueState steps => (s.1, s.2 i))
    (fun i => (steps i).facts.comap _) fun i => (steps i).undeferred
  ⟨h.1.keepInput, h.2⟩

/-- **The input claims of the joined groups**: those of every step's group at its challenge. -/
theorem prologueGroup_pre_iff (s : PrologueState steps) (d : O.Data) :
    (prologueGroup steps).Pre s d ↔ ∀ i, (steps i).group.Pre (s.1, s.2 i) d :=
  HostedGroup.join_pre n _ s d

/-- **The input claims of the joined groups** hold once every step's claim after its draw does. -/
theorem prologueGroup_pre {s : PrologueState steps} {d : O.Data}
    (h : ∀ i, (steps i).After s.1 (s.2 i) d) : (prologueGroup steps).Pre s d :=
  (HostedGroup.join_pre n _ s d).mpr fun i => (steps i).group_pre _ _ _ (h i)

/-- **The output claims of the joined groups**: on the state `s` and the groups' outputs `outs`,
the output claims of every step's group at its own output `outs.get i`. Stated on the pair
`(s, outs)`, which every output of the joined groups is. -/
theorem prologueGroup_post (s : PrologueState steps) (outs : JoinOut n fun i => (steps i).Out)
    (d : O.Data) :
    (prologueGroup steps).Post (s, outs) d ↔ ∀ i, (steps i).group.Post (outs.get i) d :=
  HostedGroup.join_post n _ outs d

variable {In₀ Out₀ : Type} (base : Batch O In₀ Out₀)

/-- **The hosted batch of `spartan.outer`**: the native batch `base` extended by the joined
groups of the prologue's steps. Its members are the native members, then the hosted members in
the steps' order; it has `max n₀ n_h` rounds, with the native block at the tail
(`crates/binary-jolt-verifier/src/verifier/outer.rs:222-241` for the order of the hosted
members, `crates/binary-jolt-verifier/src/stages/engine.rs:598-628` for the placement). -/
def hostedOuterBatch : Batch O (In₀ × PrologueState steps)
    (Out₀ × (PrologueState steps × JoinOut n fun i => (steps i).Out)) :=
  hostExtend base (prologueGroup steps)

/-- **The hosted batch satisfies its member facts** when the native batch does. -/
theorem hostedOuterBatch_memberFacts (hB : base.MemberFacts) :
    (hostedOuterBatch steps base).MemberFacts :=
  hostExtend_memberFacts hB (prologueGroup_memberFacts steps).1
    (.inr (prologueGroup_memberFacts steps).2)

/-- **The rounds of the hosted batch**: the larger of the native rounds and the joined groups'. -/
theorem hostedOuterBatch_rounds :
    (hostedOuterBatch steps base).rounds = max base.rounds (prologueGroup steps).rounds :=
  rfl

/-- **The native offset**: variable `k` of a native member is bound in round `N − n₀ + c`, where
`c` is its round in the native batch, `n₀` the native rounds and `N` the hosted batch's
(`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::native_offset`, lines
160-163). -/
theorem hostedOuterBatch_coords_native (m : base.Member) (k : Fin (base.window m).len) :
    (((hostedOuterBatch steps base).window (.inl m)).coords k).val =
      (hostedOuterBatch steps base).rounds - base.rounds + ((base.window m).coords k).val :=
  hostExtend_coords_inl base (prologueGroup steps) m k

end BinaryJoltQed.Piop.Stages
