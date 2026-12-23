//! The scope wall between IVC for P and streaming NP (Part 2C).
//!
//! Guan's Theorem 2 (ePrint 2026/3552): assuming one-way functions, there
//! is no IVC for NP with black-box knowledge soundness in the ROM, with
//! the quantitative bound `S(q + 1) = Ω(T·m)` — configuration size times
//! verifier queries versus steps and witness bits per step. The compiler
//! of Theorem 5.1 therefore only emits IVC claims for *deterministic*
//! computations, where the interval prover recomputes `(u, v]` from `z_u`
//! and retains no per-step witnesses.
//!
//! This module enforces that boundary in the API's type structure (and in
//! the soundness tier tags of guardrail G2):
//!
//! * [`IvcForP`] — the deterministic scope. Witness retention and
//!   recomputation hold; the interval scheduler's claims are knowledge
//!   sound at the SNARG's own error. The compile-time gate:
//!   [`Scope::ivc_claim`] exists only on this marker.
//! * [`StreamingNp`] — the one-pass prover for NP relations. Sound and
//!   useful (it is a SNARG with a streaming prover), but the black-box
//!   knowledge-sound IVC claim is exactly what Theorem 2 rules out; the
//!   scope exposes only a streamed statement tagged with its reduced
//!   guarantee.
//!
//! Scope proofs certify the premise, not the conclusion: a scope upgrade
//! requires a certificate that the prover actually satisfies the
//! retention/determinism boundary, and no such certificate exists for
//! the NP side — [`Scope::upgrade`] returns `None` there by construction.

/// A scope marker for proof-emitting APIs.
pub trait Scope {
    /// The scope's soundness-tier tag, carried by every artifact.
    fn tier(&self) -> &'static str;
}

/// The deterministic scope: IVC for P.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IvcForP;

/// The one-pass NP scope: streaming proofs without IVC claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamingNp;

impl Scope for IvcForP {
    fn tier(&self) -> &'static str {
        "ivc-for-p"
    }
}

impl Scope for StreamingNp {
    fn tier(&self) -> &'static str {
        "streaming-np"
    }
}

/// A proof-emitting handle bound to a scope.
///
/// The scope parameter is part of the type, so `ivc_claim` calls are
/// compile-time impossible on the streaming scope.
pub struct Scoped<S> {
    scope: S,
    /// The tier tag the artifact carries (guardrail G2).
    pub tier: &'static str,
}

impl<S: Scope> Scoped<S> {
    /// A handle in the given scope.
    pub fn new(scope: S) -> Self {
        Self {
            tier: scope.tier(),
            scope,
        }
    }
}

impl Scoped<IvcForP> {
    /// Emits an incremental-knowledge-soundness claim: available only on
    /// the deterministic scope.
    pub fn ivc_claim(&self) -> IvcClaim {
        IvcClaim {
            tier: self.tier,
            basis: "black-box knowledge sound in the ROM at the SNARG's error",
        }
    }
}

impl Scoped<StreamingNp> {
    /// Emits the streamed statement with its reduced guarantee tag.
    pub fn streamed_statement(&self) -> StreamedStatement {
        StreamedStatement {
            tier: self.tier,
            basis: "ordinary soundness of a one-pass streamed argument",
        }
    }

    /// No upgrade: the knowledge-sound IVC claim is what Theorem 2 rules
    /// out for NP scopes.
    pub fn upgrade(self) -> Option<Scoped<IvcForP>> {
        None
    }
}

/// An incremental verifiable-computation claim.
#[derive(Clone, Debug)]
pub struct IvcClaim {
    /// The soundness-tier tag.
    pub tier: &'static str,
    /// The claim's security basis.
    pub basis: &'static str,
}

/// A streamed NP statement.
#[derive(Clone, Debug)]
pub struct StreamedStatement {
    /// The soundness-tier tag.
    pub tier: &'static str,
    /// The claim's security basis.
    pub basis: &'static str,
}

#[cfg(test)]
mod tests {
    use super::{IvcForP, Scoped, StreamingNp};

    #[test]
    fn the_ivc_claim_exists_only_on_the_deterministic_scope() {
        let scoped = Scoped::new(IvcForP);
        assert_eq!(scoped.tier, "ivc-for-p");
        let claim = scoped.ivc_claim();
        assert!(claim.basis.contains("knowledge sound"));
    }

    #[test]
    fn the_streaming_scope_tags_its_reduced_guarantee() {
        let scoped = Scoped::new(StreamingNp);
        assert_eq!(scoped.tier, "streaming-np");
        let statement = scoped.streamed_statement();
        assert!(statement.basis.contains("ordinary soundness"));
        // And no scope upgrade exists on the NP side.
        assert!(scoped.upgrade().is_none());
    }
}
