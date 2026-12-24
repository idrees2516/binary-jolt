//! BEEP fold rounds for the binary-field ladder: `m` DEEP samples before every
//! fold challenge, the list-decoding soundness of the World Foundation's BEEP.
//!
//! This crate integrates the fold-round reduction of BEEP ("Better Elimination
//! of Pretenders", Bloemen and Garreta, World Foundation, November 2026) with
//! Binary Jolt's WHIR ladder over `F_2^128`: the modification of the DEEP
//! technique in which the verifier draws `m` DEEP sample points per level —
//! not one — so that the DEEP sampling error decays exponentially in `m` and
//! the fold needs only the list decodability of the underlying linear code at
//! the Johnson radius, never mutual correlated agreement. Over the binary
//! fields this is the obstacle the technique lifts: the binary tower's codes
//! are not known to have MCA past the 1.5-Johnson bound, but they are
//! `(delta, L)`-list decodable up to Johnson like every linear code.
//!
//! # The round
//!
//! A level holds a table `f` of `2^d` words, a weight `W` of `2^d` words and
//! the claim `v = <f, W>`. The round folds the lowest variable, pairing the
//! adjacent lanes `2q` and `2q + 1` into the halves `f_0[q] = f[2q]` and
//! `f_1[q] = f[2q+1]`, and the weight likewise:
//!
//! 1. the verifier samples `m` DEEP points `z_1, …, z_m`, each in
//!    `F^(d-1)` — the multilinear evader on the message space of the halves;
//! 2. the prover answers `b_{i,g} = <f_g, eq(z_i)>`, the multilinear
//!    extensions of the two halves at `z_i`;
//! 3. the prover sends the round polynomial
//!    `h(X) = <f_0 + X (f_0 + f_1), W_0 + X (W_0 + W_1)>` as the pair
//!    `[h(0), h_2]` of its constant and quadratic coefficients — the claim
//!    `v = h(0) + h(1)` gives the middle coefficient `v + h_2`;
//! 4. the verifier samples the fold challenge `r` and the batching
//!    coefficients `zeta_1, …, zeta_m` from one squeeze, behind the fold
//!    grinding;
//! 5. both move to `f' = f_0 + r (f_0 + f_1)`, `W' = W_0 + r (W_0 + W_1) +
//!    sum_i zeta_i eq(z_i)` and `v' = h(r) + sum_i zeta_i ((1+r) b_{i,0} +
//!    r b_{i,1})`.
//!
//! After `d` rounds the table is one word and the claim reads
//! `v_final = f_final · W_final`: the caller authenticates the final word
//! against its commitment, the check that Theorem 3.4 of the BEEP paper
//! soundness argument reduces to — for all but an `epsilon_BEEP,1` fraction
//! of DEEP sample tuples, at most an `epsilon_BEEP,2` fraction of fold
//! challenges admit a pretender word consistent with the prover's answers.
//!
//! # The budget
//!
//! [`budget`] carries the error accounting of the BEEP-Ligerito reference
//! run (the paper's Experiments section, `beep-ligerito` of the BEEP
//! repository): per level with block length `n`, agreement
//! `s = ceil((sqrt(rho) + eta) n)`, list size `L = floor(1 / (2 eta
//! sqrt(rho)))` and `N = max(n - s + 1, 2)`, the errors are
//!
//! * the DEEP points: `(M L)^3 (mu / |F|)^m / (t (t-1) (t-N))` for the
//!   threshold `t = N + 1`, with `M` either `|F|` or the MCA error times
//!   `|F|` when one is known, and `mu` the message variables of the level;
//! * the fold squeeze `(r, zeta)`: `(t - 1 + 3 L) / |F|`, ground by a proof
//!   of work of numerator `t + 3 L`;
//! * the claim batching: `(L + 2) / |F|`;
//! * the query batching: `L' ceil(log2 Q) / |F|`, with `L'` the list bound of
//!   the next level.
//!
//! # The v2 lane
//!
//! [`deep2`] and [`profiles`] are the BEEP update's lanes — "DEEP
//! Revisited": the pinned order, in which the `m` DEEP sample points of a
//! stage are drawn once and serve every fold of the stage — the DEEP
//! claims traveling through the rounds by the zero-evader link checks,
//! all other linear claims batched at the stage boundaries — and the
//! parameterized query-and-folding profiles of the paper's example
//! instantiations, with the strict unique-decoding-radius Ligerito
//! profile alongside the Johnson and beyond-Johnson ones. The v1 lane
//! above and the v2 lane coexist: the first draws fresh points every
//! round and folds the DEEP answers' claims into the sumcheck with
//! `zeta` coefficients, the second pins the points and keeps the DEEP
//! claims separate, `m (log k + 1)` evaluations for an arity-`k` stage.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`Challenger`] contract is the caller's, as in
//! the GKR crates. The returned [`FinalWord`] is the ladder's folded word
//! with the weight side the caller must authenticate against its commitment;
//! the soundness bound is the paper's Theorem 3.4, whose statement the Lean
//! development owes (`BinaryJoltQed/Piop/Beep.lean`).

#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

pub mod attest;
pub mod budget;
pub mod deep2;
pub mod evader;
pub mod profiles;
pub mod round;

pub use attest::{fold_qattest, qattest_table, verify_qattest, QAttestFold, QATTEST_DOMAIN};
pub use binary_jolt_sha256_gkr::{ProveError, ShapeError, VerifierError, F128, MAX_LOG_INSTANCES};
pub use budget::{deep_error_bits, level_list_bound, LadderBudget, LevelParams};
pub use deep2::{deep_evals, Deep2Ladder, Deep2Proof, FinalWord as Deep2FinalWord};
pub use evader::{eq_table, eq_tensor};
pub use profiles::{
    best_split, dkt_count, fold_error_bits, fold_grinding_bits, select_threshold, Deep2Profile,
    Eta, EvaderChain, Regime, SecurityBasis, Setting, SplitPlan, StagePlan,
};
pub use round::{
    folded_answer, round_value, BeepLevel, BeepProof, Challenger, FinalWord, RoundRecord,
};

/// The transcript domain label of the BEEP ladder.
pub const BEEP_DOMAIN: &[u8] = b"binary-jolt-beep-v1";

/// The transcript domain label of the BEEP v2 ladder.
pub const BEEP2_DOMAIN: &[u8] = b"binary-jolt-beep-v2";
