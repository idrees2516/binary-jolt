import BinaryJoltQed.Piop.Integer.Bridge.Defs.Replay
import BinaryJoltQed.Verifier.Transcript.ScalarDrawsSplit

/-!
# Single draws in a row are one vector draw

Rust draws some coefficient vectors one element at a time. The Xbigint registration draws its
gather coefficients so: one call per endpoint, then one per membership claim. No absorb and no
prover message sits between two of those calls. The ledger and the Lean spec treat the whole
run as one vector draw, with one ledger node.

This file proves that the two readings give the same transcript. On the duplex, `n` single
draws in a row return the same elements, leave the same state and record the same draws as
one draw of `n` elements (`runDuplexFrom_drawScalars_bind`). A squeeze of `a + b` bytes is a
squeeze of `a` bytes, then one of `b` bytes (`Duplex.squeeze_add`, in
`Verifier/Transcript/ScalarDrawsSplit.lean`). So the verifier's wire does not change, and the
spec's one vector challenge, priced by one ledger node (`exactlyPricedBy_vectorDraw`), is exact
for the run.

## Main results

* `runDuplexFrom_drawScalars_bind`: single draws in a row run as one vector draw.
-/

namespace BinaryJoltQed.Verifier.Transcript

/-- **Single draws in a row run as one vector draw.** On every duplex state and every record of
earlier draws, `n` single draws followed by `k` give the same result, state and record as one
draw of `n` elements followed by `k`. The vector must fit one draw (`drawFits`), as the ledger's
one node assumes.

Rust draws the Xbigint gather coefficients one call at a time, with nothing between the calls.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:350` (`RegisteredBigint::register`),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:367` (`RegisteredBigint::register`),
`crates/binary-jolt-verifier/src/bitz/bridge/mod.rs::draw` -/
theorem runDuplexFrom_drawScalars_bind {β : Type} :
    ∀ (n : Nat) (k : (Fin n → F128) → FS String β) (d : Duplex) (acc : Array F128),
      drawFits n →
      FS.runDuplexFrom ((Piop.Integer.Bridge.drawScalars n).bind k) d acc =
        FS.runDuplexFrom ((drawF n).bind fun v => k fun i => v[i]) d acc
  | 0, k, d, acc, fits => by
    simp [Piop.Integer.Bridge.drawScalars, drawF, FS.bind, FS.runDuplexFrom,
      drawDuplex_of_fits d fits, Duplex.squeeze, pure]
    have empty : (decodeFields ByteArray.empty 0).toArray = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp)
    rw [empty, Array.append_empty]
    congr 2
    funext i
    exact i.elim0
  | n + 1, k, d, acc, fits => by
    have one : drawFits 1 := by unfold drawFits maxChallengeBytes; omega
    have rest : drawFits n := by unfold drawFits at fits ⊢; omega
    have lhs : (Piop.Integer.Bridge.drawScalars (n + 1)).bind k = .draw 1 fun v =>
        ((Piop.Integer.Bridge.drawScalars n).bind fun r => FS.pure (Fin.cons v[0] r)).bind k :=
      rfl
    rw [lhs]
    simp only [FS.bind_assoc, FS.pure_bind]
    simp only [FS.runDuplexFrom, drawDuplex_of_fits d one]
    rw [runDuplexFrom_drawScalars_bind n _ _ _ rest]
    simp only [drawF, FS.bind, FS.runDuplexFrom, drawDuplex_of_fits _ rest,
      drawDuplex_of_fits d fits, squeeze_sixteen_succ d n, Nat.mul_one]
    have hx : (d.squeeze 16).1.size = 16 := Duplex.squeeze_size d 16
    rw [decodeFields_append_toArray hx, Array.append_assoc]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (decodeFields_append_zero hx n).symm
    · simpa using (decodeFields_append_succ hx n j j.2).symm

end BinaryJoltQed.Verifier.Transcript
