import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Scopes

/-!
# One path per head: Rust's count of the scoped degrees

Rust computes a member's round degrees from one product of each head, not from all of them. Its
comment says every path reads one factor from each chunk, with the same scopes. This library
counts every head product (`PortedScopes.accessTerms`, `PortedScopes.writeTerms`). This file
shows the two counts give the same degrees whenever every product of a head has the same scopes.

## The invariant

`PortedScopes.HeadPathsAgree` says that any two products of the same head have the same factor
scopes, up to order. Rust's construction makes it hold, so Rust needs no check.

* One factor per chunk. A head's products are the paths through its carry matrices, one matrix
  per chunk. Each path takes exactly one entry from each matrix
  (`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::visit_products`).
* Scopes fixed by the chunk. An entry's scope is read from the lane range of its chunk alone
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::head_scope`). Those
  ranges depend on the layout and the port's lane bits, not on the path
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new`).

So every path of a head has one factor per chunk, with that chunk's scope. Rust then counts one
path per head (`builder.rs::MemberPlan::expand`). A Lean descriptor's scopes are an
abstract parameter, with no chunks. A product's factors may lie anywhere. So the invariant stays
a law of the scopes, which a concrete geometry proves.

## Main definitions

* `firstPath`: the first product of a head, the one path Rust counts.
* `PortedScopes.HeadPathsAgree`: the invariant.
* `PortedScopes.pathAccessDegrees`, `PortedScopes.pathWriteDegrees`: Rust's count.

## Main statements

* `scopedDegree_le_iff`, `scopedDegree_congr`: the degree depends only on the terms' counts.
* `PortedScopes.accessDegrees_eq_path`, `PortedScopes.writeDegrees_eq_path`: the two counts
  agree under the invariant.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::MemberPlan::expand`
-/

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- `scopedDegree` of a nonempty list unfolds to a maximum. -/
theorem scopedDegree_cons (slots round : ℕ) (term : List ColumnScope)
    (terms : List (List ColumnScope)) :
    scopedDegree slots (term :: terms) round =
      max (term.countP fun scope => scope.uses slots round) (scopedDegree slots terms round) :=
  rfl

/-- **A round's degree is at most `d`** exactly when `d` is at least one and every term's count
in that round is at most `d`. -/
theorem scopedDegree_le_iff {slots round d : ℕ} {terms : List (List ColumnScope)} :
    scopedDegree slots terms round ≤ d ↔
      1 ≤ d ∧ ∀ term ∈ terms, (term.countP fun scope => scope.uses slots round) ≤ d := by
  induction terms with
  | nil => simp [scopedDegree]
  | cons term terms ih =>
    rw [scopedDegree_cons, max_le_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- **Two term lists with the same counts give the same degree.** Read the premises as: every
term of each list has a term of the other with the same count in the round. -/
theorem scopedDegree_congr {slots round : ℕ} {terms terms' : List (List ColumnScope)}
    (forth : ∀ term ∈ terms, ∃ term' ∈ terms',
      (term.countP fun scope => scope.uses slots round) =
        term'.countP fun scope => scope.uses slots round)
    (back : ∀ term' ∈ terms', ∃ term ∈ terms,
      (term.countP fun scope => scope.uses slots round) =
        term'.countP fun scope => scope.uses slots round) :
    scopedDegree slots terms round = scopedDegree slots terms' round := by
  have self := fun (ts : List (List ColumnScope)) =>
    (scopedDegree_le_iff (slots := slots) (round := round) (terms := ts)).1 le_rfl
  refine le_antisymm (scopedDegree_le_iff.2 ⟨(self terms').1, fun term mem => ?_⟩)
    (scopedDegree_le_iff.2 ⟨(self terms).1, fun term' mem => ?_⟩)
  · obtain ⟨term', mem', eq⟩ := forth term mem
    exact eq ▸ (self terms').2 term' mem'
  · obtain ⟨term, mem', eq⟩ := back term' mem
    exact eq ▸ (self terms).2 term mem'

/-- **The first product of a head**, the one path Rust counts for the degrees. It is empty when
the head has no products, as Rust then adds no term.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::MemberPlan::expand` -/
def firstPath (n : ℕ) : List (Fin n) :=
  if h : 0 < n then [⟨0, h⟩] else []

/-- The first path of a head with a product `term` holds the product `0`. -/
theorem mem_firstPath {n : ℕ} (term : Fin n) : ⟨0, term.pos⟩ ∈ firstPath n := by
  simp [firstPath, term.pos]

variable {O : OracleBundle} {S : Type}

namespace PortedScopes

variable {descriptor : PortedDescriptor O S} (scopes : PortedScopes descriptor)

/-- **Every product of a head has the same scopes**, up to the order of its factors.

How to read it. `headScopes π term` lists the scopes of the factors of product `term` of the
head $H_\pi$. Rust assumes this when it counts one path per head: each path reads one factor from
each chunk, and a factor's scope is its chunk's lane range.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::MemberPlan::expand`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::head_scope` -/
def HeadPathsAgree : Prop :=
  ∀ π (term term' : Fin (descriptor.headTerms π)),
    (scopes.headScopes π term).Perm (scopes.headScopes π term')

/-- **The access terms Rust counts**: as `accessTerms`, with the first product of each head only.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_access` -/
def pathAccessTerms : List (List ColumnScope) :=
  (List.finRange descriptor.flavours).flatMap fun f =>
    (List.finRange descriptor.ports).flatMap fun π =>
      if 0 < descriptor.words f π then
        (firstPath (descriptor.headTerms π)).map (scopes.accessTerm f π)
      else []

/-- **The write terms Rust counts**: as `writeTerms`, with the first product of each head only.
The residual term is kept.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
def pathWriteTerms : List (List ColumnScope) :=
  (List.finRange descriptor.flavours).flatMap fun f =>
    (List.finRange descriptor.ports).flatMap fun π =>
      if descriptor.routes f π then
        (firstPath (descriptor.headTerms π)).flatMap (fun term =>
            List.replicate (descriptor.protects.toNat + 1) (scopes.writeTerm π term)) ++
          [[.call, .record descriptor.laneBits, .record descriptor.laneBits]]
      else []

/-- **The access degrees as Rust counts them**, one path per head.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish` -/
def pathAccessDegrees (round : Fin (descriptor.laneBits + descriptor.recordBits)) : ℕ :=
  scopedDegree descriptor.laneBits scopes.pathAccessTerms round

/-- **The write degrees as Rust counts them**, one path per head, the residual term included.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish` -/
def pathWriteDegrees (round : Fin (descriptor.laneBits + descriptor.recordBits)) : ℕ :=
  scopedDegree descriptor.laneBits scopes.pathWriteTerms round

variable {scopes}

/-- Under the invariant, two products of a head have the same count in every round. -/
theorem HeadPathsAgree.countP_eq (agree : scopes.HeadPathsAgree) (slots round : ℕ)
    (π : Fin descriptor.ports) (term term' : Fin (descriptor.headTerms π)) :
    ((scopes.headScopes π term).countP fun scope => scope.uses slots round) =
      (scopes.headScopes π term').countP fun scope => scope.uses slots round :=
  (agree π term term').countP_eq _

/-- **The access degrees agree with Rust's count** when every product of a head has the same
scopes. -/
theorem accessDegrees_eq_path (agree : scopes.HeadPathsAgree) :
    scopes.accessDegrees = scopes.pathAccessDegrees := by
  funext round
  refine scopedDegree_congr (fun term mem => ?_) (fun term mem => ?_)
  · simp only [accessTerms, List.mem_flatMap, List.mem_finRange, true_and] at mem
    obtain ⟨f, π, mem⟩ := mem
    split_ifs at mem with used
    · obtain ⟨product, -, rfl⟩ := List.mem_map.1 mem
      refine ⟨scopes.accessTerm f π ⟨0, product.pos⟩, ?_, ?_⟩
      · simp only [pathAccessTerms, List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨f, π, ?_⟩
        simp only [used, ↓reduceIte]
        exact List.mem_map_of_mem (mem_firstPath product)
      · simp only [accessTerm, List.countP_append]
        rw [agree.countP_eq descriptor.laneBits round π product ⟨0, product.pos⟩]
    · simp at mem
  · simp only [pathAccessTerms, List.mem_flatMap, List.mem_finRange, true_and] at mem
    obtain ⟨f, π, mem⟩ := mem
    split_ifs at mem with used
    · obtain ⟨product, -, rfl⟩ := List.mem_map.1 mem
      refine ⟨scopes.accessTerm f π product, ?_, rfl⟩
      simp only [accessTerms, List.mem_flatMap, List.mem_finRange, true_and]
      refine ⟨f, π, ?_⟩
      simp only [used, ↓reduceIte]
      exact List.mem_map_of_mem (List.mem_finRange product)
    · simp at mem

/-- **The write degrees agree with Rust's count** when every product of a head has the same
scopes. -/
theorem writeDegrees_eq_path (agree : scopes.HeadPathsAgree) :
    scopes.writeDegrees = scopes.pathWriteDegrees := by
  funext round
  refine scopedDegree_congr (fun term mem => ?_) (fun term mem => ?_)
  · simp only [writeTerms, List.mem_flatMap, List.mem_finRange, true_and] at mem
    obtain ⟨f, π, mem⟩ := mem
    split_ifs at mem with routed
    · simp only [pathWriteTerms, List.mem_flatMap, List.mem_finRange, true_and]
      rcases List.mem_append.1 mem with mem | mem
      · obtain ⟨product, -, mem⟩ := List.mem_flatMap.1 mem
        obtain rfl := List.eq_of_mem_replicate mem
        refine ⟨scopes.writeTerm π ⟨0, product.pos⟩, ⟨f, π, ?_⟩, ?_⟩
        · simp only [routed, ↓reduceIte]
          exact List.mem_append_left _
            (List.mem_flatMap.2
              ⟨_, mem_firstPath product, List.mem_replicate.2 ⟨by omega, rfl⟩⟩)
        · simp only [writeTerm, List.countP_append]
          rw [agree.countP_eq descriptor.laneBits round π product ⟨0, product.pos⟩]
      · refine ⟨term, ⟨f, π, ?_⟩, rfl⟩
        simp only [routed, ↓reduceIte]
        exact List.mem_append_right _ mem
    · simp at mem
  · simp only [pathWriteTerms, List.mem_flatMap, List.mem_finRange, true_and] at mem
    obtain ⟨f, π, mem⟩ := mem
    split_ifs at mem with routed
    · refine ⟨term, ?_, rfl⟩
      simp only [writeTerms, List.mem_flatMap, List.mem_finRange, true_and]
      refine ⟨f, π, ?_⟩
      simp only [routed, ↓reduceIte]
      rcases List.mem_append.1 mem with mem | mem
      · obtain ⟨product, -, mem⟩ := List.mem_flatMap.1 mem
        exact List.mem_append_left _
          (List.mem_flatMap.2 ⟨product, List.mem_finRange product, mem⟩)
      · exact List.mem_append_right _ mem
    · simp at mem

end PortedScopes

end BinaryJoltQed.Piop.Reduce.Ports.Ported
