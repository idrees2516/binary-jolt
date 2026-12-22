# BEEP, microlotus and the Falcon netlist: the week's integration research

| Field | Value |
|---|---|
| Created | 2026-12-22 |
| Scope | worldfnd/BEEP (the paper, the Lean formalization, the BEEP-Ligerito reference), microlotus's Falcon lane, and the two crates the integration landed: `binary-jolt-beep` and `binary-jolt-falcon-gkr` |

## 1. What was studied and why

Two systems and one direction. **BEEP** (World Foundation; Bloemen and
Garreta, November 2026, `worldfnd/BEEP`) is the newest fold-round
soundness result for exactly our regime — code-based IOPPs over
`GF(2^128)` — and its authors' own framing is that it "circumvents a
major obstacle in binary fields": the binary tower's codes are not known
to have mutual correlated agreement past the 1.5-Johnson bound, but they
are `(delta, L)`-list decodable up to Johnson like every linear code.
**Microlotus** (the research of the previous report's section 3) proves
Falcon natively over `F_12289`; this week we built the complementary
lane: the same statement on the binary tower's integer constraints. The
third input — "yakon.research" — does not resolve from this network (no
DNS entry; a typo or a not-yet-live domain); the latest developments it
was to stand for were taken instead from the BEEP paper's own citation
web (better.codes and the Proximity Prize's tracker, the DKT26 and
CWYZ26 improvements, Zeilberger's Khatam).

## 2. BEEP: the technique, in the exact terms the integration needs

### 2.1 The theorem

The DEEP technique (BGKS19) pins the two halves of a folded word by
evaluating them at out-of-domain points before the fold challenge. Its
original error bound was unusable in practice — for `2^-128` it needs
`|F|` above `2^900`. BEEP's analysis, after one modification — `m`
DEEP sample points instead of one — gives, for a code of block length
`n`, dimension `ell`, at proximity `delta` with list size `L`:

- the DEEP error `epsilon_BEEP,1 = (M L)^3 epsilon_evader / (t (t-1)
  (t - delta n - 1))`, with `M` either `|F|` (no MCA error known — our
  case) or `epsilon_MCA |F|`, and the multilinear evader's
  `epsilon_evader = (mu/|F|)^m` for `mu` message variables — a
  Schwartz-Zippel bound, exponential decay in `m`;
- the folding error `epsilon_BEEP,2 = (delta n + 1)/|F|`.

Theorem 3.4's Lean formalization in the BEEP repository (scalar and
affine variants, Mathlib, `check.sh`-gated) is the exact statement our
Lean obligation mirrors.

### 2.2 The round, from the reference implementation

BEEP-Ligerito (`beep-ligerito/flock`, the World repository's vendored
experiment over Flock's Ligerito) fixes the shape our crate adopts: the
verifier samples `m` points in `F^(dim-1)`; the prover answers the two
halves' MLEs at each point and sends `h(X) = <f_0 + X (f_0 + f_1), W_0
+ X (W_0 + W_1)>` as `[h(0), h_2]` (the claim gives the middle
coefficient, `v + h_2` in characteristic two); the fold challenge and
the batching coefficients come from one squeeze behind fold grinding;
the state moves to `f' = f_0 + r (f_0 + f_1)`, `W' = W_0 + r (W_0 +
W_1) + sum zeta_i eq(z_i)`, `v' = h(r) + sum zeta_i (b_{i,0} + r
(b_{i,0} + b_{i,1}))`.

The error accounting that governs the parameters, from the reference's
`beep_params.py`: per level at agreement `s = ceil((sqrt(rho) + eta) n)`,
list `L = floor(1/(2 eta sqrt(rho)))`, `N = max(n - s + 1, 2)`:

| term | bound | who covers it |
|---|---|---|
| the DEEP points | `(M L)^3 (mu/|F|)^m / (t (t-1) (t-N))` | the `m` selection, no grinding |
| the fold squeeze `(r, zeta)` | `(t - 1 + 3L)/|F|` | grinding, numerator `t + 3L` |
| the claim batching | `(L + 2)/|F|` | grinding, numerator `L + 2` |
| the query batching | `L' ceil(log2 Q)/|F|` | grinding, numerator `L' ceil(log2 Q)` |

The selection rule (`select_fold`): per `m` the least threshold `t`
whose DEEP error reaches the target, then the least grinding, then the
fewest samples. At the reference parameters — `2^20` words, rate `1/2`,
slack `0.001` — the paper's rule of thumb reproduces: five samples when
`M = |F|`, two with a DKT-style MCA `M`. Our `budget` module reproduces
both numbers.

### 2.3 What it changes for us

Our ladder's folding soundness rests on the binary tower's codes' MCA
bounds — the 1.5-Johnson ceiling of the general results. BEEP replaces
that dependence with list decodability, available at the full Johnson
radius for every linear code. The integration's placement: the fold
rounds (`rounds.rs`'s `AffineLevel` is the current arm); the ABI is
`specs/beep-fold-rounds.md`, the crate `binary-jolt-beep`, and the
Lean obligation `BinaryJoltQed.Piop.Beep.beep_fold_sound` carries
Theorem 3.4's statement into our ledger.

## 3. Microlotus's Falcon, mirrored on the binary tower

Microlotus proves the Falcon-512 verification statement natively over
`F_12289`: `s1 = t - h*s2` in `Z_q[x]/(x^N + 1)` with the norm bound,
through NTT-domain decomposition, LogUp* lookups for the base-`9`
digit tables, a CRT bridge and a range stage. Our mirror —
`binary-jolt-falcon-gkr` — pays the bit-level price instead, so the
same proof rides the zkVM's one commitment:

- the negacyclic NTT over `q = 12289` (the twist `x_j zeta^j` then the
  cyclic Cooley-Tukey transform; `zeta = 10302` at `N = 512`,
  microlotus's own constant, which our root derivation reproduces
  exactly from `g = 11^3`, the primitive `2^12`-th root of `q - 1 =
  2^12 · 3`);
- the pointwise identity `N(s1)_i + N(h)_i N(s2)_i = N(t)_i + kappa q`
  with committed integer representatives;
- the norm chain with top-bit-checked intermediates and the `sum + d =
  S` close.

Every product folds its partials through carry-checked sums with
committed running sums; the constant-twiddle partials are linear
(shifts), the data partials are AND-masked shifts, and the folds
replace the carry-save trees — a lesson the week's debugging wrote
into the crate: a carry-save `v`-word carries weight two, so a reduction
that re-feeds `v` as a weight-one operand loses the sum; the checked
fold is exact by construction. The measured shape: `N = 16` — `259,024`
AND gates, depth 3; `N = 32` — `597,072`; the Falcon-512 instantiation
by that scaling is about `4.8M` AND gates.

The two lanes are complementary, and the zoo map
(`specs/signature-zoo.md`) records which lane every scheme takes:
Ed25519 as the commonware guest with real fixtures, ECDSA-secp256k1
through the ecrecover guest and the modular precompiles, Falcon-512 on
the netlist, and the tiny-field lane as microlotus's own direction.

## 4. Direction

1. **Bind the BEEP round into the production ladder** — the
   `binary-jolt-pcs` levels' fold rounds against the spec's ABI, with
   the one-squeeze challenge order and the position grinding, measured
   against the current affine arm.
2. **The Falcon-512 measurements** — the `N = 512` netlist's four
   metrics on a real batch, and the port-call ABI for a `falcon`
   precompile family.
3. **The Lean obligations** — `beep_fold_sound` (Theorem 3.4), the
   Falcon NTT-domain decomposition and the norm chain's exactness, all
   in `BinaryJoltQed/owed-proofs.txt`.
4. **The tiny-field lane** — microlotus's odd-characteristic towers and
   BaseFold codes as the native lane for lattice primitives, the
   research partnership the mirror keeps open.
