//! Declarative sumcheck batch model ([`BatchDecl`], [`MemberDecl`], [`PhaseDecl`], [`Expr`]).
//!
//! Each batch declares its members, phase schedule, per-round algebraic expression,
//! and terminal output counts. The planner validates and lowers these declarations
//! into one device launch sequence without per-stage transcript runners.

use std::iter::repeat_n;

use jolt_field::F128;

use super::error::EngineError;

/// Maximum per-member or native joint polynomial degree supported by the engine.
pub const MAX_DEGREE: usize = 5;

/// Wire buffer capacity in `bje::BatchState::wire` (compressed terms + omitted linear slot).
pub const WIRE_SLOTS: usize = 8;

const _: () = assert!(MAX_DEGREE < WIRE_SLOTS);

fn require(cond: bool, msg: &'static str) -> Result<(), EngineError> {
    if cond {
        Ok(())
    } else {
        Err(EngineError::InvalidDecl(msg))
    }
}

/// Identifies an input or intermediate column table in an [`Expr`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TableRef {
    pub id: u16,
    pub name: &'static str,
}

/// Identifies a verifier equality point (`tau`, `r_cycle`, `a_ram`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PointRef {
    pub id: u16,
    pub name: &'static str,
}

/// Identifies a runtime scalar (batching coefficient, challenge, or constant).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ScalarRef {
    pub id: u16,
    pub name: &'static str,
}

/// Codegen summand family matching `cuda/engine/round.cu::SummandKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum SummandKind {
    /// `eq(tau) * (A * B + C)` (degree 2 inner product, degree 3 with Gruen `eq`).
    SpartanOuter = 0,
    /// `eq(tau) * (X * Y)` (degree 2 inner product, degree 3 with Gruen `eq`).
    PairQuad = 1,
    /// `X * Y` without Gruen `eq` (degree 2 bilinear sum routed through `kSinkDeg2Direct`).
    PlainQuad = 2,
}

impl SummandKind {
    /// Number of dense columns stored in each bank for this summand.
    pub const fn cols(self) -> usize {
        match self {
            Self::SpartanOuter => 3,
            Self::PairQuad | Self::PlainQuad => 2,
        }
    }

    /// Univariate round polynomial degree emitted by this summand.
    pub const fn degree(self) -> u8 {
        match self {
            Self::SpartanOuter | Self::PairQuad => 3,
            Self::PlainQuad => 2,
        }
    }

    /// Whether this summand uses Gruen equality factoring (`eq(tau) * q`).
    pub const fn is_gruen(self) -> bool {
        match self {
            Self::SpartanOuter | Self::PairQuad => true,
            Self::PlainQuad => false,
        }
    }
}

/// Algebraic expression tree for a phase's per-entry summand.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Table(TableRef),
    Eq(PointRef),
    Scalar(ScalarRef),
    Const(F128),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
}

impl Expr {
    pub fn table(id: u16, name: &'static str) -> Self {
        Self::Table(TableRef { id, name })
    }

    pub fn eq_point(id: u16, name: &'static str) -> Self {
        Self::Eq(PointRef { id, name })
    }

    pub fn scalar(id: u16, name: &'static str) -> Self {
        Self::Scalar(ScalarRef { id, name })
    }

    #[expect(
        clippy::should_implement_trait,
        reason = "AST builder constructors paired with Expr::Add and Expr::Mul"
    )]
    pub fn add(lhs: Self, rhs: Self) -> Self {
        Self::Add(Box::new(lhs), Box::new(rhs))
    }

    #[expect(
        clippy::should_implement_trait,
        reason = "AST builder constructors paired with Expr::Add and Expr::Mul"
    )]
    pub fn mul(lhs: Self, rhs: Self) -> Self {
        Self::Mul(Box::new(lhs), Box::new(rhs))
    }

    /// Maximum univariate degree in a single bound sumcheck variable.
    pub fn univariate_degree(&self) -> u8 {
        match self {
            Self::Table(_) | Self::Eq(_) => 1,
            Self::Scalar(_) | Self::Const(_) => 0,
            Self::Add(a, b) => a.univariate_degree().max(b.univariate_degree()),
            Self::Mul(a, b) => a.univariate_degree().saturating_add(b.univariate_degree()),
        }
    }

    /// Infers the generated CUDA summand recipe for a Gruen phase `eq(tau) * inner`.
    pub fn gruen_summand(&self) -> Option<SummandKind> {
        let Self::Mul(lhs, rhs) = self else {
            return None;
        };
        let inner = match (lhs.as_ref(), rhs.as_ref()) {
            (Self::Eq(_), inner) | (inner, Self::Eq(_)) => inner,
            _ => return None,
        };
        match inner {
            Self::Add(a, b) => match (a.as_ref(), b.as_ref()) {
                (Self::Mul(x, y), Self::Table(_)) | (Self::Table(_), Self::Mul(x, y))
                    if matches!((x.as_ref(), y.as_ref()), (Self::Table(_), Self::Table(_))) =>
                {
                    Some(SummandKind::SpartanOuter)
                }
                _ => None,
            },
            Self::Mul(x, y)
                if matches!((x.as_ref(), y.as_ref()), (Self::Table(_), Self::Table(_))) =>
            {
                Some(SummandKind::PairQuad)
            }
            _ => None,
        }
    }

    /// Infers the non-Gruen banked summand recipe when this expression is `X * Y`.
    pub fn plain_summand(&self) -> Option<SummandKind> {
        match self {
            Self::Mul(x, y)
                if matches!((x.as_ref(), y.as_ref()), (Self::Table(_), Self::Table(_))) =>
            {
                Some(SummandKind::PlainQuad)
            }
            _ => None,
        }
    }
}

/// Kind of phase within a [`MemberDecl`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseKind {
    /// Non-Gruen rounds of degree `1..=MAX_DEGREE`: either backed by a banked
    /// non-Gruen summand (`Some(SummandKind::PlainQuad)`) or fed directly as
    /// monomials or degree-2 sums (`None`).
    Plain { summand: Option<SummandKind> },
    /// Gruen-factored equality rounds (`eq(tau, X) * q(X)`) with running-claim recovery.
    Gruen { summand: SummandKind },
}

/// One contiguous phase of a sumcheck member.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhaseDecl {
    pub name: &'static str,
    pub rounds: usize,
    pub degree: u8,
    pub kind: PhaseKind,
    pub expr: Option<Expr>,
}

/// Terminal or exit output count emitted by a member.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvalDecl {
    pub name: &'static str,
    pub count: usize,
}

/// Declaration of one sumcheck member inside a batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemberDecl {
    pub name: &'static str,
    /// Batch round at which this member starts (`total_rounds` for a zero-round scalar).
    pub offset: usize,
    /// Ordered phases; empty for a zero-round scalar member.
    pub phases: Vec<PhaseDecl>,
    pub eval: EvalDecl,
    /// Whether the honest initial claim is known to the device at round 0.
    pub initial_claim_known: bool,
}

impl MemberDecl {
    pub fn is_scalar(&self) -> bool {
        self.phases.is_empty()
    }

    pub fn total_rounds(&self) -> usize {
        self.phases.iter().map(|p| p.rounds).sum()
    }

    pub fn end(&self) -> usize {
        self.offset + self.total_rounds()
    }

    pub fn degrees(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.total_rounds());
        for phase in &self.phases {
            out.extend(repeat_n(phase.degree, phase.rounds));
        }
        out
    }

    pub fn phase_at(&self, mut local_round: usize) -> Option<&PhaseDecl> {
        for phase in &self.phases {
            if local_round < phase.rounds {
                return Some(phase);
            }
            local_round -= phase.rounds;
        }
        None
    }

    pub fn gruen_start(&self) -> usize {
        let mut idx = 0;
        for phase in &self.phases {
            if matches!(phase.kind, PhaseKind::Gruen { .. }) {
                return idx;
            }
            idx += phase.rounds;
        }
        idx
    }

    pub fn gruen_summand(&self) -> Option<SummandKind> {
        self.phases.iter().find_map(|p| match p.kind {
            PhaseKind::Gruen { summand } => Some(summand),
            PhaseKind::Plain { .. } => None,
        })
    }

    pub fn banked_summand(&self) -> Option<SummandKind> {
        self.phases.iter().find_map(|p| match p.kind {
            PhaseKind::Gruen { summand } => Some(summand),
            PhaseKind::Plain { summand } => summand,
        })
    }
}

/// Declaration of a full sumcheck batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchDecl {
    pub name: &'static str,
    pub members: Vec<MemberDecl>,
}

impl BatchDecl {
    pub fn total_rounds(&self) -> usize {
        self.members
            .iter()
            .filter(|m| !m.is_scalar())
            .map(MemberDecl::end)
            .max()
            .unwrap_or(0)
    }

    pub fn total_outputs(&self) -> usize {
        self.members.iter().map(|m| m.eval.count).sum()
    }

    /// Native joint degree of batch round `round`.
    pub fn joint_degree(&self, round: usize) -> u8 {
        self.members
            .iter()
            .filter_map(|m| m.phase_at(round.checked_sub(m.offset)?).map(|p| p.degree))
            .max()
            .unwrap_or(1)
    }

    /// Validates structural and algebraic invariants of the batch declaration.
    pub fn validate(&self) -> Result<(), EngineError> {
        require(
            !self.members.is_empty() && u32::try_from(self.members.len()).is_ok(),
            "batch must contain at least one member",
        )?;
        let total = self.total_rounds();
        require(
            total > 0 && u32::try_from(total).is_ok(),
            "batch must contain at least one round",
        )?;
        for member in &self.members {
            let end = member
                .offset
                .checked_add(member.total_rounds())
                .ok_or(EngineError::InvalidDecl("member round range overflows"))?;
            if member.is_scalar() {
                require(
                    member.offset == total,
                    "scalar member offset must equal batch total rounds",
                )?;
                require(
                    member.eval.count > 0,
                    "scalar member must emit at least one output",
                )?;
                continue;
            }
            let mut saw_gruen = false;
            for phase in &member.phases {
                require(phase.rounds > 0, "phase must declare at least one round")?;
                require(
                    phase.degree > 0 && usize::from(phase.degree) <= MAX_DEGREE,
                    "phase degree must be in 1..=MAX_DEGREE",
                )?;
                if let Some(expr) = &phase.expr {
                    require(
                        expr.univariate_degree() <= phase.degree,
                        "expression univariate degree exceeds declared phase degree",
                    )?;
                }
                match phase.kind {
                    PhaseKind::Plain { summand } => {
                        require(!saw_gruen, "plain phase cannot follow a Gruen phase")?;
                        if let Some(kind) = summand {
                            require(!kind.is_gruen(), "plain phase cannot use a Gruen summand")?;
                            require(
                                phase.degree == kind.degree(),
                                "plain phase degree does not match summand recipe",
                            )?;
                            if let Some(expr) = &phase.expr {
                                require(
                                    expr.plain_summand() == Some(kind),
                                    "plain phase expression does not match summand recipe",
                                )?;
                            }
                        }
                    }
                    PhaseKind::Gruen { summand } => {
                        saw_gruen = true;
                        require(summand.is_gruen(), "Gruen phase requires a Gruen summand")?;
                        require(
                            phase.degree == summand.degree(),
                            "Gruen phase degree does not match summand recipe",
                        )?;
                        require(
                            phase.expr.as_ref().and_then(Expr::gruen_summand) == Some(summand),
                            "Gruen phase expression does not match summand recipe",
                        )?;
                    }
                }
            }
            require(end <= total, "member end exceeds batch round count")?;
        }
        for round in 0..total {
            require(
                self.members
                    .iter()
                    .any(|m| round >= m.offset && round < m.end()),
                "every batch round must have at least one active member",
            )?;
            let jd = self.joint_degree(round);
            require(
                jd > 0 && usize::from(jd) <= MAX_DEGREE && usize::from(jd) < WIRE_SLOTS,
                "batch round native degree exceeds wire capacity",
            )?;
        }
        Ok(())
    }
}
