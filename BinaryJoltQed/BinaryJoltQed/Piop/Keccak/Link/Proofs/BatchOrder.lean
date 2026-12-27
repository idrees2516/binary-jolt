import BinaryJoltQed.Piop.Keccak.Link.Proofs.Batch

/-!
# Why the Keccak RAM endpoints are fixed before their coefficients

The `1/q` bound of `registerGathers_batch` needs the endpoints, the committed data and the
added residual `other` fixed before the coefficient draw. Rust's transcript order gives the
first two. It does not give a nonzero `other`, so the bound applies with `other = 0`.

## The transcript order

Paths are under `crates/binary-jolt-verifier/src/`.

1. The trace commitments are absorbed. They fix the RAM sources
   (`stages/link/keccak.rs:144`, `Routing`).
2. The verifier draws the `KeccakLow` point (`stages/link/keccak.rs:539`, `Routing::joint`).
3. It absorbs the output lanes and flags, then draws the `KeccakTop` point when both partitions
   are occupied (`stages/link/keccak.rs:208`, `Routing::native_statement`).
4. The GKR runs on its own messages and challenges. It ends with the three openings.
5. The verifier absorbs every split value (`stages/link/keccak.rs:400-402`, `Routing::finish`). The
   endpoints' points, weights and values are now functions of absorbed messages and draws.
6. It registers the RAM endpoints at once (`verifier/commitments/stream.rs:181`). It draws one
   coefficient per endpoint, endpoint by endpoint, and reads no message in between
   (`bitz/bridge/ports.rs:192-197`, `register_port_gathers_with`).

So every endpoint and the committed data are fixed when the first coefficient is drawn.

## Why `other` is zero

Later stages register more gathers, such as the products and the integer coverage, and draw their
values after step 6. Each gather is its own claim in the list the slot stage checks
(`verifier/commitments/stream.rs:224-226,251-264`). The slot stage draws its mixing coefficients
after every gather is registered (`stages/engine.rs::verify`, `stages/engine/prefix.rs::reduce`).
Its own soundness covers a false gather. So the Keccak draw must make one event unlikely: that both
Keccak gathers close. `registerGathers_batch_each` bounds it with `other = 0`.

## Main statements

* `registerGathers_batch_each`: a false endpoint lets both gathers close with probability at
  most `1/q`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open OracleComp
open scoped ENNReal
open Verifier.Transcript (F128)
open Router.Slots.Virtual (RamSources)

variable {bundle : Interactive.OracleBundle}

/-- **Soundness of the Keccak RAM gathers as the slot stage checks them.** Suppose some endpoint
does not close. Draw one uniform coefficient per endpoint. Then every gather closes with
probability at most `1/q`.

The endpoints and the data are fixed before the draw, by the transcript order in the module
introduction. Each gather is checked as its own claim, so no residual of a later gather enters.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:192-197`, `register_port_gathers_with` -/
theorem registerGathers_batch_each (logT : ℕ) (sources : RamSources bundle) (data : bundle.Data)
    (endpoints : List Endpoint) (bad : ∃ e ∈ endpoints, e.residual sources data ≠ 0) :
    Pr{let c ← $ᵗ (Fin endpoints.length → F128)}[
      ∀ g ∈ registerGathers sources endpoints c, g.residual logT data = 0] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  refine (prEvent_mono _ _ _ fun c hc => ?_).trans
    (registerGathers_batch logT sources data endpoints 0 bad)
  rw [add_zero]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  exact hc g hg

end BinaryJoltQed.Piop.Keccak.Link
