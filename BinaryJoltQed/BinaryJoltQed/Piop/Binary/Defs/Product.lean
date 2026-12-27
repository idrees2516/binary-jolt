import BinaryJoltQed.Piop.Binary.Defs.Roles

/-!
# The product zero-check

Each binary product proves its record relation with one zero-check, a hosted member of
`spartan.outer`. The verifier first draws a point $\tau$ of $m$ coordinates, where $2^m$ is the
size of the record table. The member then runs $m$ Sum-check rounds of degree three on
$$\sum_{i \in \{0,1\}^m} \mathrm{eq}(\tau, i) \bigl(A(i) B(i) + V(i) + H(i)\bigr) = 0,$$
where $A, B, V, H$ are the multilinear extensions of the record tables of `Defs/Roles.lean`.
Its input claim is zero, and it does not absorb it into the transcript.

At the final point $\rho$ the prover sends four values $a, b, v, h$: the claimed values of
$A, B, V, H$ at $\rho$. The terminal check computes $\mathrm{eq}(\tau, \rho)(a b + v + h)$.
The first three values go to the gather registration (`Defs/Gather.lean`). The last one opens
the committed part through the packed claim (`Defs/Packed.lean`).

If some record has a nonzero residual, the sum is a nonzero multilinear polynomial in $\tau$.
A random $\tau$ is then a root with probability at most $m / |\mathbb{F}|$.

## Main definitions

* `BinaryView.recordTable`: a record function as a table on the $2^m$ slots.
* `equalityExtension`: the polynomial $\mathrm{eq}(\tau, X)$.
* `productPolynomial`: the summand of the zero-check.
* `productShape`, `productOutputs`, `productTerminal`, `productMember`: the hosted member.

## Main statements

None here. `Proofs/Product.lean` proves the degree bound, the terminal agreement and the zero
sum when the roles hold.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript Piop.Hosted
open Integer (cubeWeight multilinearAt)
open Integer.Records (pointEq)
open Integer.Bridge (tableExtension boundedPolynomial degreeOf_boundedPolynomial_le)

variable {O : OracleBundle}

/-- **A record function as a table** on the $2^m$ slots of the record table. -/
def BinaryView.recordTable (view : BinaryView O) (f : ℕ → F128) :
    Fin (2 ^ view.logRecords) → F128 :=
  fun record => f record

/-- **The equality polynomial** $\mathrm{eq}(\tau, X) = \sum_i \mathrm{eq}(\tau, i)\,
\mathrm{eq}(X, i)$, the multilinear extension of the equality weights of $\tau$. At a Boolean
point $i$ it is $\mathrm{eq}(\tau, i)$. -/
def equalityExtension {m : ℕ} (tau : Fin m → F128) : MvPolynomial (Fin m) F128 :=
  tableExtension fun record : Fin (2 ^ m) => cubeWeight tau record

/-- **The summand of the zero-check**:
$\mathrm{eq}(\tau, X) \bigl(\tilde A(X) \tilde B(X) + \tilde V(X) + \tilde H(X)\bigr)$ over the
$m$ record variables, least significant bit first.

How to read it: `tableExtension` is the multilinear extension of a table on the Boolean cube.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
def productPolynomial (view : BinaryView O) (tau : Fin view.logRecords → F128)
    (data : O.Data) : MvPolynomial (Fin view.logRecords) F128 :=
  equalityExtension tau *
    (tableExtension (view.recordTable (view.left data)) *
        tableExtension (view.recordTable (view.right data)) +
      tableExtension (view.recordTable (view.virtualPart data)) +
      tableExtension (view.recordTable (view.high data)))

/-- **The shape of the product member**: `rounds` rounds of degree three, four output values,
and no deferral.

The number of rounds is the record dimension $m$. Rust computes it as the bit width of
`capacity - 1`, so the table has $2^m \geq$ `capacity` slots.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds`,
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::degrees` -/
def productShape (rounds : ℕ) : MemberShape where
  windowLength := rounds
  degrees := fun _ => 3
  degrees_pos := fun _ => by decide
  outputCount := 4
  defers := false

/-- **The honest output values** at the final point $\rho$: $\tilde A(\rho)$, $\tilde B(\rho)$,
$\tilde V(\rho)$ and $\tilde H(\rho)$, in this order.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::ProductEndpoint` -/
def productOutputs (view : BinaryView O) (data : O.Data) (point : Fin view.logRecords → F128) :
    Fin 4 → F128 :=
  ![multilinearAt point (view.recordTable (view.left data)),
    multilinearAt point (view.recordTable (view.right data)),
    multilinearAt point (view.recordTable (view.virtualPart data)),
    multilinearAt point (view.recordTable (view.high data))]

/-- **The terminal value of the product member**: $\mathrm{eq}(\tau, \rho)(a b + v + h)$ from
the final point $\rho$ and the four reported values $a, b, v, h$.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
def productTerminal {m : ℕ} (tau point : Fin m → F128) (values : Fin 4 → F128) : F128 :=
  pointEq tau point * (values 0 * values 1 + values 2 + values 3)

/-- **The product zero-check as a hosted member** of `spartan.outer`, for the point $\tau$ that
the verifier drew before the batch.

The summand is `productPolynomial`, cut at degree three; `Proofs/Product.lean` shows that the
cut never applies. The host supplies the input claim as a fixed zero target, for every
witness, as Rust does. Only honest completeness uses that the true sum is zero
(`cubeSum_productPolynomial_eq_zero`).
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::ProductHost`,
`crates/binary-jolt-verifier/src/verifier/outer.rs::Outer::hosted` -/
def productMember (view : BinaryView O) (tau : Fin view.logRecords → F128) :
    HostedMember O (productShape view.logRecords) where
  summand data := boundedPolynomial 3 (productPolynomial view tau data)
  degreeOf_summand_le data round :=
    degreeOf_boundedPolynomial_le 3 (productPolynomial view tau data) round
  outputs := productOutputs view
  expectedFinalClaim host := productTerminal tau host.windowPoint host.ownOutputs

end BinaryJoltQed.Piop.Binary
