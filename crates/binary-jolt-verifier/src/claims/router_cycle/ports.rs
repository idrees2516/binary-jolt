//! Output claims and terminal formulas of the trace-side port links.
//!
//! A flag member over flavours `f` proves
//! `z_{link,P} = Σ_j Σ_f W_f(j) T_f(j)` with
//! `T_f = Σ_{π∈J_f} α^A_π Reg_π + α_keep Inc + α_lane Advice + α_code (Imm + ĉ_f)`,
//! and a class member `z_{link,c} = Σ_j W_c(j) (Σ_π α_{c,π} Reg_π + α_{c,inc} Inc)`.
//! Each summand is a weight times a multilinear cycle form, so every round has
//! degree 2, and the terminal value at `r_3` reads only the output claims.

use crate::domain::{Pairs, StageDomain};
use crate::points::{lift, PointsError};
use binary_jolt_isa::PortCall;
use jolt_field::F128;
#[cfg(any(test, feature = "test-utils"))]
use jolt_transcript::ClearDomain;
use jolt_verifier::VerifierError;

/// A per-cycle source of a link term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkSource {
    /// The indicator of the cycles that fetched an `ADVICE` row.
    Advice,
    Inc,
    Register(PortRegister),
    Imm,
    /// The straddle code `ĉ_k` of the fetched row.
    Code,
    /// The RAM address `(ram_index << 3) ^ (pos & 7)`.
    Address,
}

/// `coefficient · Σ_j W(j) S(j)` with `W` the group's weight `weight` and
/// `S` the source, or `S = 1` without one.
#[derive(Clone, Copy, Debug)]
pub struct LinkTerm {
    pub coefficient: F128,
    pub weight: usize,
    pub source: Option<LinkSource>,
}

/// A value the member reports at the cycle endpoint.
#[derive(Clone, Copy, Debug)]
pub enum LinkOutput {
    Weight(usize),
    Source(LinkSource),
}

impl LinkTerm {
    pub(crate) fn with_source(coefficient: F128, weight: usize, source: LinkSource) -> Self {
        Self {
            coefficient,
            weight,
            source: Some(source),
        }
    }
}

/// Each weight group's weight and its affine form `Σ coefficient · source`;
/// the link's terminal is the sum of their products.
pub(crate) fn link_pairs<D: StageDomain>(
    domain: &D,
    terms: &[LinkTerm],
    weights: &[D::Value],
    source: impl Fn(LinkSource) -> Option<D::Value>,
) -> Result<Pairs<D::Value>, VerifierError> {
    terms
        .chunk_by(|left, right| left.weight == right.weight)
        .map(|group| {
            let weight = group
                .first()
                .and_then(|first| weights.get(first.weight))
                .ok_or_else(|| shape("missing link weight"))?;
            let mut value = domain.constant(F128::default());
            for term in group {
                value = match term.source {
                    Some(cell) => {
                        let cell = source(cell).ok_or_else(|| shape("missing link source"))?;
                        domain.add_scaled(&value, &cell, term.coefficient)
                    }
                    None => domain.add(&value, &domain.constant(term.coefficient)),
                };
            }
            Ok((weight.clone(), value))
        })
        .collect()
}

#[cfg(any(test, feature = "test-utils"))]
pub(crate) fn evaluate_link(
    terms: &[LinkTerm],
    weights: &[F128],
    source: impl Fn(LinkSource) -> Option<F128>,
) -> Result<F128, VerifierError> {
    let pairs = link_pairs(&ClearDomain, terms, weights, source)?;
    Ok(pairs
        .into_iter()
        .map(|(weight, value)| weight * value)
        .sum())
}

#[cfg(any(test, feature = "test-utils"))]
pub(crate) fn evaluate_slots(
    slots: Vec<LinkOutput>,
    weights: &[F128],
    source: impl Fn(LinkSource) -> Option<F128>,
) -> Result<Vec<F128>, VerifierError> {
    slots
        .into_iter()
        .map(|slot| {
            match slot {
                LinkOutput::Weight(weight) => weights.get(weight).copied(),
                LinkOutput::Source(cell) => source(cell),
            }
            .ok_or_else(|| shape("missing link output"))
        })
        .collect()
}

/// The register, `Inc`, `Advice` and `Imm` cells at `r_bit ++ r_3` (`Advice`
/// at `r_3`) that every port member reads. Each aliases the router's cell; the
/// increment is the one `inc_link` cell.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PortCells<V = F128> {
    pub inc_link: V,
    pub rs1_value: V,
    pub rs2_value: V,
    pub rd_pre_value: V,
    pub advice: V,
    pub imm: V,
}

impl<V: Clone> PortCells<V> {
    pub fn register(&self, register: PortRegister) -> V {
        match register {
            PortRegister::Rs1 => self.rs1_value.clone(),
            PortRegister::Rs2 => self.rs2_value.clone(),
            PortRegister::RdPre => self.rd_pre_value.clone(),
        }
    }

    pub(crate) fn source(&self, source: LinkSource) -> Option<V> {
        Some(match source {
            LinkSource::Inc => self.inc_link.clone(),
            LinkSource::Register(register) => self.register(register),
            LinkSource::Advice => self.advice.clone(),
            LinkSource::Imm => self.imm.clone(),
            LinkSource::Code | LinkSource::Address => return None,
        })
    }
}

pub(crate) fn shape(reason: &str) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: "router.cycles:ports".to_owned(),
        reason: reason.to_owned(),
    }
}

/// A flag member's output claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlagLinkClaims {
    /// `W_f(r_3)` in flavour order, slots `0..F`.
    pub weights: Vec<F128>,
    pub cells: PortCells,
    /// `count_P(r_3)`, a wire value outside the summand.
    pub count: F128,
}

impl FlagLinkClaims {
    #[cfg(any(test, feature = "test-utils"))]
    /// The weights, `inc_link` at slot `F`, the shared registers in register
    /// order, `Advice`, `Imm` and `count_P`.
    pub fn outputs(&self, link: &FlagLink) -> Result<Vec<F128>, VerifierError> {
        if self.weights.len() != link.flavours.len() {
            return Err(shape("one weight per flavour"));
        }
        let weights = self
            .weights
            .iter()
            .copied()
            .chain([self.count])
            .collect::<Vec<_>>();
        evaluate_slots(link.output_slots(), &weights, |source| {
            self.cells.source(source)
        })
    }

    #[cfg(any(test, feature = "test-utils"))]
    /// `Σ_f W_f(r_3) T_f(r_3)`, with `codes[f] = ĉ_f(r_bit)`.
    pub fn final_claim(
        &self,
        link: &FlagLink,
        draw: &FlagLinkDraw,
        codes: &[F128],
    ) -> Result<F128, VerifierError> {
        if self.weights.len() != link.flavours.len() {
            return Err(shape("one weight per flavour"));
        }
        evaluate_link(&link.terms(draw, codes)?, &self.weights, |source| {
            self.cells.source(source)
        })
    }
}

/// A class member's output claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassLinkClaims {
    /// `w_c = W_c(r_3)`, slot 0.
    pub weight: F128,
    pub cells: PortCells,
}

impl ClassLinkClaims {
    #[cfg(any(test, feature = "test-utils"))]
    /// The weight, `inc_link` at slot 1, then the used registers.
    pub fn outputs(&self, link: &ClassLink) -> Result<Vec<F128>, VerifierError> {
        evaluate_slots(link.output_slots(), &[self.weight], |source| {
            self.cells.source(source)
        })
    }

    #[cfg(any(test, feature = "test-utils"))]
    /// `w_c (Σ_π α_{c,π} Reg_π(r_3) + α_{c,inc} Inc(r_3))`.
    pub fn final_claim(
        &self,
        link: &ClassLink,
        draw: &ClassLinkDraw,
    ) -> Result<F128, VerifierError> {
        evaluate_link(&link.terms(draw)?, &[self.weight], |source| {
            self.cells.source(source)
        })
    }
}

/// The router cell a register-rooted port reads at its call cycle: the row
/// lowers the port's base register `x10`, `x11` or `x12` as `rs1`, `rs2` or
/// `rd` (`PortCall::ROW_OPERANDS`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PortRegister {
    Rs1,
    Rs2,
    RdPre,
}

impl PortRegister {
    pub(crate) fn of_base(base_register: u8) -> Option<Self> {
        let (rs1, rs2, rd) = PortCall::ROW_OPERANDS;
        [(rs1, Self::Rs1), (rs2, Self::Rs2), (rd, Self::RdPre)]
            .into_iter()
            .find_map(|(base, register)| (base == base_register).then_some(register))
    }
}

/// One flavour of a flag family.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkFlavour {
    /// The advice code its `ADVICE` row carries in `Imm`; `ĉ_f` is its bit
    /// polynomial at `r_bit`.
    pub code: u32,
    /// `J_f`: the flavour's register-rooted ports as indices into
    /// [`FlagLink::ports`], in descriptor order.
    pub ports: Vec<usize>,
}

/// An advice port flag family: flavour `f` has basis weight `W_f`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlagLink {
    /// `256 · kind + class`, as in `RamPortPlan::family`.
    pub family: usize,
    /// The register of each family port, by descriptor index. Every flavour
    /// using an index roots it at the same register.
    pub ports: Vec<PortRegister>,
    pub flavours: Vec<LinkFlavour>,
    /// The coordinates of `r_link,P`.
    pub record_bits: usize,
}

impl FlagLink {
    /// The family over `calls`, its flavours in admitted order. `None` when a
    /// port is not register-rooted or two flavours root one index differently.
    pub fn new(family: usize, calls: &[PortCall], record_bits: usize) -> Option<Self> {
        let mut ports = Vec::new();
        let mut flavours = Vec::with_capacity(calls.len());
        for call in calls {
            let mut used = Vec::new();
            for (index, port) in call.ports().enumerate() {
                let register = PortRegister::of_base(port.base_register)?;
                match ports.get(index) {
                    Some(&existing) if existing != register => return None,
                    Some(_) => {}
                    None => ports.push(register),
                }
                used.push(index);
            }
            flavours.push(LinkFlavour {
                code: call.advice_code(),
                ports: used,
            });
        }
        Some(Self {
            family,
            ports,
            flavours,
            record_bits,
        })
    }

    /// The registers of the shared register outputs, in register order.
    pub fn registers(&self) -> Vec<PortRegister> {
        let mut registers = self.ports.clone();
        registers.sort_unstable();
        registers.dedup();
        registers
    }

    pub fn output_slots(&self) -> Vec<LinkOutput> {
        let flavours = self.flavours.len();
        (0..flavours)
            .map(LinkOutput::Weight)
            .chain([LinkOutput::Source(LinkSource::Inc)])
            .chain(
                self.registers()
                    .into_iter()
                    .map(|reg| LinkOutput::Source(LinkSource::Register(reg))),
            )
            .chain([
                LinkOutput::Source(LinkSource::Advice),
                LinkOutput::Source(LinkSource::Imm),
                LinkOutput::Weight(flavours),
            ])
            .collect()
    }

    pub fn codes(&self, r_bit: &[F128]) -> Result<Vec<F128>, PointsError> {
        self.flavours
            .iter()
            .map(|flavour| lift(u64::from(flavour.code), r_bit))
            .collect()
    }

    pub fn terms(
        &self,
        draw: &FlagLinkDraw,
        codes: &[F128],
    ) -> Result<Vec<LinkTerm>, VerifierError> {
        if codes.len() != self.flavours.len() {
            return Err(shape("one code per flavour"));
        }
        let mut terms = Vec::new();
        for (weight, (flavour, &code)) in self.flavours.iter().zip(codes).enumerate() {
            for &port in &flavour.ports {
                let (Some(&alpha), Some(&register)) = (draw.ports.get(port), self.ports.get(port))
                else {
                    return Err(shape("one coefficient per family port"));
                };
                terms.push(LinkTerm::with_source(
                    alpha,
                    weight,
                    LinkSource::Register(register),
                ));
            }
            terms.extend([
                LinkTerm::with_source(draw.keep, weight, LinkSource::Inc),
                LinkTerm::with_source(draw.lane, weight, LinkSource::Advice),
                LinkTerm::with_source(draw.code, weight, LinkSource::Imm),
                LinkTerm {
                    coefficient: draw.code * code,
                    weight,
                    source: None,
                },
            ]);
        }
        Ok(terms)
    }
}

/// An Xbigint class: one basis weight and its used registers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassLink {
    pub family: usize,
    /// The used registers in port order, which is register order.
    pub registers: Vec<PortRegister>,
    /// `m_c`, the coordinates of `r_{link,c}`.
    pub record_bits: usize,
}

impl ClassLink {
    pub fn output_slots(&self) -> Vec<LinkOutput> {
        [LinkOutput::Weight(0), LinkOutput::Source(LinkSource::Inc)]
            .into_iter()
            .chain(
                self.registers
                    .iter()
                    .map(|&reg| LinkOutput::Source(LinkSource::Register(reg))),
            )
            .collect()
    }

    pub fn terms(&self, draw: &ClassLinkDraw) -> Result<Vec<LinkTerm>, VerifierError> {
        if draw.registers.len() != self.registers.len() {
            return Err(shape("one coefficient per used register"));
        }
        Ok(
            std::iter::once(LinkTerm::with_source(draw.inc, 0, LinkSource::Inc))
                .chain(
                    draw.registers
                        .iter()
                        .zip(&self.registers)
                        .map(|(&alpha, &register)| {
                            LinkTerm::with_source(alpha, 0, LinkSource::Register(register))
                        }),
                )
                .collect(),
        )
    }
}

/// A flag family's coefficients, shared by its flavours, and `r_{link,P}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlagLinkDraw {
    /// `α^A_π`, one per family port in descriptor order.
    pub ports: Vec<F128>,
    /// `α_keep`, on `Inc`.
    pub keep: F128,
    /// `α_lane`, on `Advice`.
    pub lane: F128,
    /// `α_code`, on `Imm + ĉ_f`.
    pub code: F128,
    /// Record coordinates, low first.
    pub r_link: Vec<F128>,
}

/// A class's coefficients and `r_{link,c}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassLinkDraw {
    /// `α_{c,π}`, one per used register in port order.
    pub registers: Vec<F128>,
    /// `α_{c,inc}`.
    pub inc: F128,
    pub r_link: Vec<F128>,
}
