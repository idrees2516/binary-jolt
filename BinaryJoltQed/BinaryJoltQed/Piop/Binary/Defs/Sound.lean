import BinaryJoltQed.Piop.Binary.Defs.Packed
import BinaryJoltQed.Piop.Binary.Defs.Gather

/-!
# The binary component: honest data and its soundness error

This file names what an honest prover's data satisfies and the error the component adds.

Honest data satisfies three facts. Every record satisfies its product equation. The committed
pointers name trace cycles. Every live record's row is an advice row of the record's class.

Rust draws five challenges for the component, in this order. Each one fails only on a small
set.

* The zero-check point $\tau$, over $m$ record coordinates, before the outer batch: $m/q$.
* The $m$ rounds of the product zero-check, each of degree 3: $3/q$ each, from the host batch's
  round-by-round theorem. They end at the product endpoint $\rho$.
* The membership point $\sigma$ of the `BinaryGather` phase, a fresh point of $m$ coordinates:
  $m/q$, with the tables fixed before the draw.
* The five gather coefficients $\lambda$ of the same phase: $1/q$.
* The record draw of the `BinaryRecords` phase: $(m + 1)/q$.

Here $q = 2^{128}$ is the field size. The total covers these draws only. It leaves out the
rounds of the record member in the `memory.bytecode` batch, $\max(d + 1, 3)/q$ each for $d$
pointer digits, and the openings.

## Main definitions

* `BinaryView.Honest`: the three facts of honest data.
* `binaryError`: the error $(6m + 2)/q$ of the five draws.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript

variable {O : OracleBundle}

/-- **Honest data**: every record satisfies its product equation, the pointer table `pointer`
is the committed one and names trace cycles, and every live row is an advice row of the record's
class. Completeness needs exactly these three facts. -/
def BinaryView.Honest (view : BinaryView O) (data : O.Data) (pointer : ℕ → ℕ) : Prop :=
  view.RolesHold data ∧ view.PointersAgree data pointer ∧ view.MembershipHolds data

/-- **The soundness error of the binary component's draws**: $(6m + 2)/q$ for $m$ record
coordinates and $q$ field elements.

It is the sum of five parts: $m/q$ for the zero-check point, $3m/q$ for the product rounds,
$m/q$ for the membership point, $1/q$ for the gather coefficients and $(m + 1)/q$ for the
record draw. It leaves out the record member's rounds and the openings.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::degrees`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
def binaryError (logRecords : ℕ) : ℚ :=
  (6 * logRecords + 2 : ℚ) / Fintype.card F128

end BinaryJoltQed.Piop.Binary
