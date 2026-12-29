# The channel theorem in Lean: the pairing-loss law and the closed-form projection

| Field | Value |
| --- | --- |
| Created | 2026-12-28 |
| Scope | the Omelette channel theorem in Lean — the pairing-loss law, the normalizing corollary, the moment-projection sum-swap that produces the g-vector (round 2), and the concrete `F_2^128` construction — core-Lean modules in the PqSig lane |
| Modules | `BinaryJoltQed/PqSig/Omelette/Channel.lean`, `BinaryJoltQed/PqSig/Omelette/Projection.lean`, `BinaryJoltQed/PqSig/Omelette/F128.lean` |
| Toolchain | Lean 4.36.0, core only — no Mathlib, no dependencies, verified standalone (`lean <file>`) |
| Axioms | the proved theorems: `propext`/`propext, Quot.sound` only; the ring's additive laws and the defining relation: none at all; the brute-force grids: the per-declaration `native_decide` axiom, the Ternary lane's discipline |

## 1. What is proved

**The pairing-loss law** (`Channel.lean`, `channel_count`). The paper's statement:
a column of `2m` positions halves by uniform random pairing, `r` positions marked before
the pairing; `J`, the number of pairs with both positions marked, obeys

```
Pr[J = u] = C(m, u) · C(m-u, r-2u) · 2^(r-2u) / C(2m, r)     (out-of-range binomial: 0)
```

The Lean statement is the integer-exact numerator-denominator pair:

- `channelCount m r u` is *literally* the number of `r`-row markings of the `2m` rows
  that lose exactly `u` pairs — a count over an enumerated selection space (`List PairPick`,
  one pick per pair: `none`, `one false`, `one true`, `both`), no definitional shortcut;
- `channel_count : channelCount m r u = pairLaw m r u` proves the count equals the
  closed form `C(m,u)·C(m-u, r-2u)·2^(r-2u)` (guard `2u ≤ r`, out-of-range zero);
- `channel_total : channelTotal m r = choose (2*m) r` proves the sample space is
  `C(2m, r)` — the denominator. The uniform probability is the count over the total;
  the paper's fraction is the odds form, and the law normalizes.

The model is made exact for the proof: the pairing is uniform and the marking fixed in
the paper; by the two-sided symmetry of the uniform measure the same law arises with
the pairs fixed and the marking uniform. `matchings_check` verifies that equivalence
numerically — the double-counting identity
`#matchings · #{markings : J = u} = C(2m,r) · #{matchings : J = u}` over all perfect
matchings, `m ≤ 4` (105 matchings at `m = 4`), exactly the Rust round 1's differential
"over all markings and all perfect matchings."

**The projection identity** (`Projection.lean`, `add_one_mul_geomSum`). The round-2
statement: the verifier's per-position projection weight `g[i] = Σ_{j<t} (α·ξ_i)^j`
closed as `(q^t + 1)/(q + 1)` at `q = α·ξ_i`. The Lean theorems:

- `add_one_mul_geomSum : (q + 1) * geomSum t q = q ^ t + 1` — the multiplicative heart,
  proved for **every commutative ring of characteristic two** (`CharTwoRing`: comm, assoc,
  distrib, `a + a = 0` — the minimal algebra the telescoping needs), so it holds for
  `F_2^128` in whatever polynomial basis;
- `geomSum_eq_inv : geomSum t q = (q ^ t + 1) * (q + 1)⁻¹` for `q ≠ 1` — the division
  reading, one structure up (`CharTwoField`), the literal closed form;
- `geomSum_one_even` / `geomSum_one_odd` — the degenerate position `q = 1` reads its
  `t` ones as `t mod 2`;
- `geom_nat` — the integer shadow: over `ℕ` the same telescoping overshoots by exactly
  `2 · geomSumNat` — the term characteristic two absorbs — the identity the two worlds
  share, and the reason the characteristic-two statement is not arbitrary.

`add_one_ne_zero` pins the only degeneracy: `q + 1 = 0` forces `q = 1`, so the closed
form's denominator vanishes exactly at the parity-covered position.

## 2. Proof architecture

`Channel.lean` — the count by contraction. The one bridge is `countP_map_congr`
(counting a predicate after a map counts the pulled-back predicate); the six
constructor bridges (`channelCount_succ_*`) are the paper's pairing dynamics as list
algebra: `none` leaves `(r, u)` alone, a one-row pick moves `r` down one, a `both` pick
moves `r` down two and `u` down one. The closed form then falls to induction on `m`
with two Pascal steps (the hand-rolled `choose` is Pascal's recursion, so each step is
`rfl`), the boundary `r = 2u` where the one-row term dies, and the out-of-range half
(`u ≥ m`) where every binomial is zero. No truncated subtraction survives a proof:
every radius case is a constructor pattern.

`Projection.lean` — the ring from six equations. `CharTwoRing` is declared, `add_zero`,
`mul_one`, `add_left_comm`, `right_distrib` and `mul_zero` are derived, and the identity
is a three-line induction: distribute, use the hypothesis, cancel `q^t + q^t = 0` —
the AC shuffle closed deterministically by a final `← add_assoc; add_self; zero_add`.
The two-element model (`Bool` with xor and and) instantiates the class with every axiom
`decide`d, which is what makes the differential grids possible.

## 3. The verification profile

The `#print axioms` audit from the build:

| Theorem | Axioms |
| --- | --- |
| `channel_count`, `channel_total`, `pairLaw_sum` | `propext, Quot.sound` |
| `add_one_mul_geomSum`, `geomSum_eq_inv` | none |
| `moment_swap`, `gvec_closed`, `moment_projection_closed` | `propext` |
| `geomSum_one_even/odd`, `geom_nat` | `propext, Quot.sound` |
| `padd_comm`, `padd_assoc`, `mod_defining` (F128) | none |
| `pmul_comm`, `pmul_cons_left` (F128) | `propext` |
| `grid_check`, `matchings_check`, `norm_check`, `proj_check`, `nat_shadow_check`, `swap_check`, `gvec_check`, `law_check`, `id_check` | `propext` where present, plus the per-declaration `native_decide` axiom |

`propext` and `Quot.sound` are Lean's foundational axioms (function extensionality and
quotient soundness) — the standard floor for any proof touching `simp`'s congruence
lemmas. The *proved* content — the law, the total, the identity, the closed form, the
parity, the shadow — carries no `sorry` and no computation-based trust. The four grids
are the differential discipline: `grid_check` (the closed form against the brute count,
every `m ≤ 6`, `r ≤ 2m`, `u ≤ r`), `matchings_check` (the two uniform models against
each other over all perfect matchings, `m ≤ 4`, plus the `105`-matchings census),
`proj_check` (the identity and the parity over the two-element ring, `t ≤ 20`), and
`nat_shadow_check` (the integer shadow, `q ≤ 9`, `t ≤ 39`). They trust the native
evaluator, not the kernel — the same trade the QUASI Ternary lane documents.

## 4. Reproducing

```
$LEAN_HOME/bin/lean BinaryJoltQed/PqSig/Omelette/Channel.lean
$LEAN_HOME/bin/lean BinaryJoltQed/PqSig/Omelette/Projection.lean
$LEAN_HOME/bin/lean -o build/oleans/BinaryJoltQed/PqSig/Omelette/Projection.olean \
    BinaryJoltQed/PqSig/Omelette/Projection.lean
LEAN_PATH=build/oleans $LEAN_HOME/bin/lean BinaryJoltQed/PqSig/Omelette/F128.lean
```

All exit zero; the `#eval`s print `105`, `120`, `120`, `true`, `true`, `true`, `792`,
`792` (Channel — the matchings census, the count/law agreement, the grids, the
normalizing sum), `true`, `true`, `true`, `true` (Projection — the identity grids and
the swap/composed grids), and `true`, `true`, `true` (F128 — the law grid, the identity
grid, the defining relation).

## 5. The normalizing corollary (`Channel.lean`, `pairLaw_sum`)

The law's own denominator is the sum of its numerators: summing the closed form over every
`u ≤ r` returns exactly `C(2m, r)` —

```
sum_{u ≤ r} C(m,u)·C(m-u,r-2u)·2^(r-2u) = C(2m, r),
```

so `Pr[J = u] = pairLaw / C(2m, r)` really is a distribution on `J`. The proof is the
partition: the events `J = u` (each a count over the enumerated marking space) partition
the whole `C(2m, r)`-sized sample space, read through three lemmas — the support bound
`2·lost ≤ rowsOf` (every `both` pick carries two rows), the indicator sum (exactly one
`u ≤ r` fires per selection), and the list-level partition of `countP` under
`List.countP_cons`. Composed with the two proved halves (the law, the total) it closes the
measure: the counts are the numerators, the space the denominator. The normalizing grid
(`norm_check`) replays it natively over the full `m ≤ 6` grid; the Rust cross-table
(`schedule.rs`'s `pair_law` closed form) agrees cell for cell, and the headline sum
`Σ_u pairLaw 6 7 u = 792 = C(12,7)` on both sides.

## 6. The moment-projection sum-swap and the g-vector (`Projection.lean`, `moment_swap`)

Round 2's composition: the verifier's projection of the moment vector onto the row
`(1, alpha, ..., alpha^{t-1})` — `sum_{j<t} alpha^j M_j` with the power moments
`M_j = sum_i v_i xi_i^j` — equals the value-weighted g-vector sum `sum_i v_i g[i]` with
`g[i] = geomSum (alpha·xi_i) t`: the swap exchanges the two summation orders, and the
g-vector the closed form replaces is exactly what the sum-swap produces. The proof rides
one uniform channel: the prefix sum `psum` (`geomSum` is one, `geomSum_eq_psum`), the
power-splitting `pow_mul_pow` (`(a·b)^j = a^j·b^j`, which carries the alpha-weight into
the per-position chain), and the per-element distributivity of the ring. Over the field
(`gvec_closed`, one structure up) the composed statement `moment_projection_closed` reads:
the whole moment projection equals the O(m log t) closed-form evaluation
`sum_i v_i (q_i^t + 1)(q_i+1)^-1` in one identity — the verifier's substitution as a
theorem. The degenerate positions are excluded by hypothesis; the parity reading covers
them (`geomSum_one_even/odd`). Two grids: `swap_check` (the swap against the naive walk,
every list up to length two, every `t ≤ 20`, both alphas) and `gvec_check` (the composed
form on the non-degenerate population), both over the two-element field
(`CharTwoField Bool`, identity inverse, every law decided).

## 7. The concrete `F_2^128` (`F128.lean`)

The field the protocol runs on, built from scratch: polynomials over `GF(2)` as
little-endian `Bool` lists, pointwise-xor addition, the carry-less schoolbook
multiplication, and the paper's TLS-basis modulus `f = X^128 + X^7 + X^2 + X + 1`
(bits 128, 7, 2, 1, 0). Every law runs through one uniform channel — the coefficient
function `coeff`, reading the `i`-th bit: addition is exact (associativity, commutativity
proved structurally, no axioms at all), multiplication's identities hold as `polyEq` (the
xor of the sides is the zero polynomial — the padding noise the quotient swallows), and
the chains close by congruence steps over the schoolbook's peel lemmas. Proved so far:
the whole additive ring, the shift laws, the unit, the scalar, and **multiplication's
commutativity** (`pmul_comm`, `propext` only), plus the defining relation
`X^128 + X^7 + X^2 + X + 1 = f` itself as a decided theorem (`mod_defining`, no axioms).
The law grid (`law_check`) verifies the full set — associativity of both operations,
multiplicational commutativity, distributivity — over every triple of lists up to length
three; the identity grid (`id_check`) replays the geometric telescoping
`(q+1)·geomSum q t = q^t + 1` on concrete representatives. Marked out: the
kernel-proofs of `mul_assoc` and `left_distrib`, the quotient by `f` and the
`CharTwoRing F128` instance that lifts `add_one_mul_geomSum` and `moment_swap` to the
concrete classes, and the inverse structure (`CharTwoField`, Rabin irreducibility) —
the next candidates.

## 8. What stays out

The scheduler's side — the per-stage `loss_j` search, the hypergeometric terminal-sample
condition `C(m-r,q)/C(m,q) ≤ 2^-κ`, the adaptive planner — remains Rust-side (the round-1
crate); the Lean law is the exact statement that search reads. The F128 items above
(mul_assoc/distrib kernel proofs, the quotient + instance, the field inverse) are the
next candidates, as is wiring the modules into the lake-built library once the lane's
build path settles. The paper's §4.7–4.8 reading is the round-2 harness's marked
territory and is not touched here.
