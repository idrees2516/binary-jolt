import BinaryJoltQed.Guan.Defs.Scheduler
/-!
# The fold algebra's binding under collision resistance

 — the
random-oracle-model half of the crate's security profile, formalized.

`crates/binary-jolt-guan/src/pcd.rs` builds the fold algebra as Blake3
cascades — leaf claims, fold challenges, parent claims — and states
its binding as collision resistance in the random-oracle model. Here
the hash is abstract and the collision-resistance assumption is a
hypothesis (`hinj`) on the injective hash, so every theorem is
assumption-free: the binding of the whole composition to its inputs is
exactly as strong as the hash's injectivity on the canonical encoding,
which is what the ROM statement says.

The model keeps the encoding as a list of words — lane, step and io
digest for a leaf; the two segments' fields and claims for a
challenge; the two child claims and the challenge for a parent — and
the injective hash fixes the encoded word list, hence every field.
-/


set_option autoImplicit false

namespace BinaryJoltQed.Guan.Proofs.Soundness

/-! ### The fold algebra over an abstract hash -/

/-- The abstract hash of the fold algebra: a function from the encoded
word list to the claim. -/
abbrev Hash := List Nat → Nat

variable {h : Hash}

/-- The leaf claim: `H(lane, step, io)` — the reference leaf attestation
of `pcd.rs`'s `leaf_claim`. -/
def leafClaim (h : Hash) (lane step io : Nat) : Nat := h [lane, step, io]

/-- The fold challenge: `H(left segment's fields and claim, right
segment's fields and claim)` — `fold_challenge`. -/
def foldChallenge (h : Hash) (l0 l1 l2 r0 r1 r2 : Nat) : Nat :=
  h [l0, l1, l2, r0, r1, r2]

/-- The parent claim: `H(left claim, right claim, challenge)` —
`fold_claim`. -/
def foldParent (h : Hash) (l r c : Nat) : Nat := h [l, r, c]

/-! ### The binding the injective hash carries -/

/-- **The leaf attestation binds the statement**: an agreeing leaf claim
pins the lane, the step and the io digest. -/
theorem leaf_binding (hinj : ∀ a b, h a = h b → a = b)
    (lane step io lane' step' io' : Nat)
    (eq : leafClaim h lane step io = leafClaim h lane' step' io') :
    lane = lane' ∧ step = step' ∧ io = io' := by
  simp only [leafClaim] at eq
  have listEq : [lane, step, io] = [lane', step', io'] := hinj _ _ eq
  simp only [List.cons_eq_cons] at listEq
  obtain ⟨hl, hr⟩ := listEq
  obtain ⟨hs, hi⟩ := hr
  exact ⟨hl, hs, hi.1⟩

/-- **The fold challenge binds the fold's inputs**: an agreeing
challenge pins both segments' fields and both child claims. -/
theorem challenge_binding (hinj : ∀ a b, h a = h b → a = b)
    (l0 l1 l2 r0 r1 r2 l0' l1' l2' r0' r1' r2' : Nat)
    (eq : foldChallenge h l0 l1 l2 r0 r1 r2
        = foldChallenge h l0' l1' l2' r0' r1' r2') :
    l0 = l0' ∧ l1 = l1' ∧ l2 = l2' ∧ r0 = r0' ∧ r1 = r1' ∧ r2 = r2' := by
  simp only [foldChallenge] at eq
  have listEq : [l0, l1, l2, r0, r1, r2] = [l0', l1', l2', r0', r1', r2'] :=
    hinj _ _ eq
  simp only [List.cons_eq_cons] at listEq
  obtain ⟨e1, rest1⟩ := listEq
  obtain ⟨e2, rest2⟩ := rest1
  obtain ⟨e3, rest3⟩ := rest2
  obtain ⟨e4, rest4⟩ := rest3
  obtain ⟨e5, e6⟩ := rest4
  exact ⟨e1, e2, e3, e4, e5, e6.1⟩

/-- **The parent claim determines the fold**: an agreeing parent claim
pins the two child claims and the challenge — the composition's public
digests bind their inputs as strongly as the hash resists collisions. -/
theorem parent_binding (hinj : ∀ a b, h a = h b → a = b)
    (l r c l' r' c' : Nat)
    (eq : foldParent h l r c = foldParent h l' r' c') :
    l = l' ∧ r = r' ∧ c = c' := by
  simp only [foldParent] at eq
  have listEq : [l, r, c] = [l', r', c'] := hinj _ _ eq
  rcases List.cons_eq_cons.mp listEq with ⟨hl, tailEq⟩
  rcases List.cons_eq_cons.mp tailEq with ⟨hr, tailEq2⟩
  rcases List.cons_eq_cons.mp tailEq2 with ⟨hc, _⟩
  exact ⟨hl, hr, hc⟩

end BinaryJoltQed.Guan.Proofs.Soundness
