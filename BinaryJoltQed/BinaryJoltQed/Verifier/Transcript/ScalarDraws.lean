import BinaryJoltQed.Verifier.Transcript.Program

/-!
# Scalar draws against one vector draw

Some Rust phases draw a group of coordinates with one scalar call each. `PhaseDraws::point_scalars`
draws a point that way, and `PhaseDraws::gather_lambdas` draws the gather coefficients that way.
The Lean exchanges draw each part of such a phase as one vector (`productRegistrationLengths`).
This file states what relates the two.

Two facts are needed, one on prices and one on values.

* **Prices.** Rust prices a phase by its challenge groups, not by its calls. `PhaseDraws::consume`
  checks each group against the plan before any scalar is drawn. The ledger likewise gives each
  part one node (`productRegistration_exactlyPricedBy`, `coordinates_productGatherParts`). So the
  pricing already matches. It counts the same groups whatever the number of calls.
* **Values.** The `n` scalar calls must give the values of one draw of `n` elements. On the
  replay of recorded challenges this holds (`runReplay_scalarDraws_bind`). On the Keccak duplex
  it is `ScalarDrawsMatchVector`, stated here and proved in `ScalarDrawsSplit.lean`
  (`scalarDrawsMatchVector`): a squeeze of `16 (m + n)` bytes is a squeeze of `16 m` bytes, then
  one of `16 n` bytes.

## Main definitions

* `FS.scalarDraws`: `n` draws of one element each.
* `ScalarDrawsMatchVector`: on the duplex, those draws equal one draw of `n` elements.

## Main results

* `FS.runReplay_scalarDraws`: the replay of `n` scalar draws takes the first `n` challenges.
* `FS.runReplay_scalarDraws_bind`: on the replay, `n` scalar draws equal one vector draw.
-/

namespace BinaryJoltQed.Verifier.Transcript

namespace FS

variable {ε α : Type}

/-- **`n` challenges, one call each.** The list holds them in draw order.
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::point_scalars` -/
def scalarDraws : ℕ → FS ε (List F128)
  | 0 => .pure []
  | n + 1 => .draw 1 fun v => (scalarDraws n).bind fun rest => .pure (v[0] :: rest)

/-- `runReplay_bind`, for `FS.bind` written out. -/
private theorem runReplay_bind' {β : Type} (p : FS ε α) (f : α → FS ε β) (cs : List F128) :
    (p.bind f).runReplay cs =
      match p.runReplay cs with
      | .ok (a, rest) => (f a).runReplay rest
      | .error e => .error e :=
  runReplay_bind p f cs

/-- **The replay of `n` scalar draws takes the first `n` challenges.** If fewer than `n` are
left, the replay runs out. -/
theorem runReplay_scalarDraws :
    ∀ (n : ℕ) (cs : List F128), (scalarDraws (ε := ε) n).runReplay cs =
      if n ≤ cs.length then .ok (cs.take n, cs.drop n) else .error (.transcript .replayExhausted)
  | 0, cs => by simp [scalarDraws, runReplay]
  | n + 1, [] => by simp [scalarDraws, runReplay, drawFits, maxChallengeBytes]
  | n + 1, c :: cs => by
    have fits : drawFits 1 := by simp [drawFits, maxChallengeBytes]
    simp only [scalarDraws, runReplay, fits, ite_true, List.take_succ_cons, List.take_zero,
      List.length_singleton, List.drop_succ_cons, List.drop_zero, dite_true]
    rw [runReplay_bind', runReplay_scalarDraws n cs]
    by_cases h : n ≤ cs.length
    · simp [h, runReplay]
    · simp [h]

/-- **On the replay, `n` scalar draws equal one vector draw.** Draw `n` challenges one at a time,
then continue with `k`. The replay gives the same result as one draw of `n` elements, read as a
list, then `k`.

Why `fits`: one draw of `n` elements must fit the transcript's message cap. Scalar draws always
fit it.
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::point_scalars`,
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::gather_lambdas` -/
theorem runReplay_scalarDraws_bind {β : Type} {n : ℕ} (fits : drawFits n)
    (k : List F128 → FS ε β) (cs : List F128) :
    (scalarDraws n >>= k).runReplay cs =
      (drawF n >>= fun v => k v.toList).runReplay cs := by
  rw [runReplay_bind, runReplay_bind, runReplay_scalarDraws]
  by_cases h : n ≤ cs.length
  · have len : (cs.take n).length = n := by simp [h]
    simp [h, drawF, runReplay, fits, len]
  · simp [h, drawF, runReplay, fits]

end FS

/-- **On the duplex, `n` scalar draws equal one vector draw.** From any duplex state and any
earlier draws, running `n` scalar draws and then `k` gives the result, the final state and the
recorded draws of one draw of `n` elements, read as a list, then `k`.

This is what Rust's scalar calls need to match the Lean vector draws on the real transcript.
`scalarDrawsMatchVector` (`ScalarDrawsSplit.lean`) proves it: the duplex squeeze of
`16 (m + n)` bytes splits into a squeeze of `16 m` bytes, then one of `16 n` bytes, and the byte
decoding splits with it.
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::squeeze_scalar`,
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::squeeze` -/
def ScalarDrawsMatchVector : Prop :=
  ∀ {ε β : Type} (n : ℕ), drawFits n →
    ∀ (k : List F128 → FS ε β) (d : Duplex) (acc : Array F128),
    (FS.scalarDraws n >>= k).runDuplexFrom d acc =
      (drawF n >>= fun v => k v.toList).runDuplexFrom d acc

end BinaryJoltQed.Verifier.Transcript
