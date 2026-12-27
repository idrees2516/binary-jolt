import BinaryJoltQed.Piop.Composition.Full.Interface.Pricing
import BinaryJoltQed.Piop.Composition.Full.Defs.WitnessOracle

/-!
# A protocol priced by a ledger meets the ledger total on every path

The full protocol reads the error of each challenge from the ledger by position
(`ledgerError`). This file shows that such errors sum to at most the ledger total on every
path, provided every priced draw has a ledger node (`PricedBy`).

The reason is counting. Along one path the priced draws take the positions `0, 1, ..., k - 1`,
each once. `PricedBy` puts each of them inside the ledger, so `k` is at most the ledger length.
The path sum is then a prefix sum of the ledger, which is at most the whole sum.

The bound needs no fact about which row prices which draw. A wire that draws a challenge the
ledger prices at another site still meets it. So the bound says nothing about whether each
node error is the right one; round-by-round soundness is where that matters.

## Main definitions

* `atPosition`: a function of the ledger position of a challenge, zero at a fixed challenge.

## Main results

* `path_positions`: the priced draws of a path take an initial run of positions.
* `sum_ledgerError_le`: on every path of a priced protocol the errors sum to at most the
  ledger total.
* `sum_withMessageError`: the witness message adds no error to a path.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal

open Classical in
/-- **A function of the ledger position of a challenge.** A challenge with more than one value
takes `f` at its position among the priced draws. A challenge with one value takes zero.

`ledgerError events p` is `atPosition p` at the lookup into the ledger nodes. -/
def atPosition (p : OracleProtocolSpec) (f : ℕ → ℝ≥0∞) (n : ChallengeNode oracleRoles p) :
    ℝ≥0∞ :=
  if Subsingleton ((challengeSpec oracleRoles p).Range n) then 0 else
    f (challengeIndex oracleRoles p n.1)

/-- Below a message the position grows by the message's width. -/
private theorem atPosition_child {a : OraclePoly.A} {next : OraclePoly.B a → OracleProtocolSpec}
    (b : OraclePoly.B a) (f : ℕ → ℝ≥0∞) (n : ChallengeNode oracleRoles (next b)) :
    atPosition (.liftBind a next) f ⟨.inr ⟨b, n.val⟩, n.property⟩ =
      atPosition (next b) (fun i => f (drawWidth oracleRoles a + i)) n :=
  rfl

/-- A bound on the positions of a child gives one on the positions below the message. -/
private theorem index_child {a : OraclePoly.A} {next : OraclePoly.B a → OracleProtocolSpec}
    (b : OraclePoly.B a) {L : ℕ}
    (h : ∀ n : ChallengeNode oracleRoles (.liftBind a next),
      ¬ Subsingleton ((challengeSpec oracleRoles (.liftBind a next)).Range n) →
        challengeIndex oracleRoles (.liftBind a next) n.1 < L)
    (n : ChallengeNode oracleRoles (next b))
    (priced : ¬ Subsingleton ((challengeSpec oracleRoles (next b)).Range n)) :
    drawWidth oracleRoles a + challengeIndex oracleRoles (next b) n.1 < L :=
  h ⟨.inr ⟨b, n.val⟩, n.property⟩ priced

/-- **The priced draws of a path take an initial run of positions.** On every path there is a
count `k` such that any function of the position sums to its sum over `0, ..., k - 1`. Any
bound `L` on the positions of the priced draws of the protocol bounds `k`.

Read the first clause at the indicator of one position: each position below `k` is met once and
no other is met. The second clause holds because the last position `k - 1` is met. -/
theorem path_positions : ∀ (p : OracleProtocolSpec) (path : Path p), ∃ k : ℕ,
    (∀ f : ℕ → ℝ≥0∞, ∑ n ∈ challengeNodesOn oracleRoles p path, atPosition p f n =
      ∑ i ∈ Finset.range k, f i) ∧
    ∀ L : ℕ, (∀ n : ChallengeNode oracleRoles p,
      ¬ Subsingleton ((challengeSpec oracleRoles p).Range n) →
        challengeIndex oracleRoles p n.1 < L) → k ≤ L
  | .pure _, _ => ⟨0, fun _ => by rw [challengeNodesOn_pure, Finset.sum_empty, Finset.range_zero,
      Finset.sum_empty], fun _ _ => Nat.zero_le _⟩
  | .liftBind a next, ⟨b, path⟩ => by
    obtain ⟨k, sum, bound⟩ := path_positions (next b) path
    have unpriced (width : drawWidth oracleRoles a = 0)
        (root : ∀ f, ∑ n ∈ challengeNodesOn oracleRoles (.liftBind a next) ⟨b, path⟩,
            atPosition (.liftBind a next) f n =
          ∑ n ∈ challengeNodesOn oracleRoles (next b) path,
            atPosition (.liftBind a next) f ⟨.inr ⟨b, n.val⟩, n.property⟩) :
        ∃ k : ℕ, (∀ f : ℕ → ℝ≥0∞,
          ∑ n ∈ challengeNodesOn oracleRoles (.liftBind a next) ⟨b, path⟩,
            atPosition (.liftBind a next) f n = ∑ i ∈ Finset.range k, f i) ∧
        ∀ L : ℕ, (∀ n : ChallengeNode oracleRoles (.liftBind a next),
          ¬ Subsingleton ((challengeSpec oracleRoles (.liftBind a next)).Range n) →
            challengeIndex oracleRoles (.liftBind a next) n.1 < L) → k ≤ L := by
      refine ⟨k, fun f => ?_, fun L h => bound L fun n priced => ?_⟩
      · rw [root f]
        simp only [atPosition_child, width, Nat.zero_add]
        exact sum f
      · simpa [width] using index_child b h n priced
    cases owner_eq : owner oracleRoles a with
    | sender =>
      have width : drawWidth oracleRoles a = 0 := by simp [drawWidth, owner_eq]
      exact unpriced width fun f => sum_challengeNodesOn_sender owner_eq _ b path
    | receiver =>
      by_cases single : Subsingleton (Move oracleRoles a)
      · have width : drawWidth oracleRoles a = 0 := by simp [drawWidth, single]
        refine unpriced width fun f => ?_
        rw [sum_challengeNodesOn_receiver owner_eq]
        have zero : atPosition (.liftBind a next) f ⟨.inl ⟨⟩, owner_eq⟩ = 0 := ite_eq_left single
        rw [zero, zero_add]
      · have width : drawWidth oracleRoles a = 1 := by simp [drawWidth, owner_eq, single]
        refine ⟨k + 1, fun f => ?_, fun L h => ?_⟩
        · rw [sum_challengeNodesOn_receiver owner_eq]
          have first : atPosition (.liftBind a next) f ⟨.inl ⟨⟩, owner_eq⟩ = f 0 :=
            ite_eq_right single
          simp only [atPosition_child, width, first]
          rw [sum (fun i => f (1 + i)), Finset.sum_range_succ', add_comm]
          simp only [Nat.add_comm 1]
        · have root := h ⟨.inl ⟨⟩, owner_eq⟩ single
          have rest := bound (L - 1) fun n priced => by
            have := index_child b h n priced
            omega
          change 0 < L at root
          omega

/-- The lookup of every position of a list of nodes sums to the total of the list. -/
private theorem sum_lookup (ns : List Ledger.Full.Node) :
    ∑ i ∈ Finset.range ns.length, ((ns[i]?).map (·.charge.error)).getD ⊤ =
      (ns.map (·.charge.error)).sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some] at ih ⊢
    rw [ih]

/-- **On every path of a priced protocol the errors sum to at most the ledger total.** The
errors are read from the ledger by position, as in `ledgerError`.

Why `PricedBy`: a priced draw past the end of the ledger has error `⊤`. With every priced draw
inside the ledger, the path sum is a prefix sum of the ledger.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem sum_ledgerError_le {events : List Ledger.Full.Event} {p : OracleProtocolSpec}
    (priced : PricedBy events p) (path : Path p) :
    ∑ n ∈ challengeNodesOn oracleRoles p path, ledgerError events p n ≤
      ((ledgerNodes events).map (·.charge.error)).sum := by
  obtain ⟨k, sum, bound⟩ := path_positions p path
  have read : ledgerError events p =
      atPosition p fun i => (((ledgerNodes events)[i]?).map (·.charge.error)).getD ⊤ := rfl
  rw [read, sum, ← sum_lookup]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (bound _ priced))

/-- **The witness message adds no error to a path.** On a path that sends the witness message
and then follows `path`, the errors of `withMessageError s price` sum to those of `price` on
`path`. The message is a prover move, so it is no challenge. -/
theorem sum_withMessageError (s : Spec.Full.Epoch1.Shape) {rest : OracleProtocolSpec}
    (price : ChallengeNode oracleRoles rest → ℝ≥0∞) (path : Path rest) :
    ∑ n ∈ challengeNodesOn oracleRoles (withMessageSpec s rest) ⟨⟨⟩, path⟩,
        withMessageError s price n =
      ∑ n ∈ challengeNodesOn oracleRoles rest path, price n :=
  sum_challengeNodesOn_sender (P := OraclePoly) (roles := oracleRoles)
    (a := .oracle (WitnessMessage s) (messageInterface s)) (next := fun _ => rest) rfl
    (withMessageError s price) ⟨⟩ path

end BinaryJoltQed.Piop.Composition.Full
