//! A member's terminal over any value domain, as one sum of monomials
//! factored by their shared leading factors.

use super::super::family::{Functional, PortError};
use super::super::members::PortColumn;
use super::{CarryEnd, MemberPlan, Product};
use crate::domain::{StageDomain, Sum, Tally};
use crate::error::BinaryJoltVerifierError;
use crate::stages::link::record::RecordCheckError;
use jolt_field::{One, Zero, F128};
use std::cmp::Reverse;
use std::ops::Range;

type Read<T> = Result<T, BinaryJoltVerifierError>;

/// A private factor of a monomial.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Factor {
    /// A port's head after its carry-matrix pass.
    Head(usize),
    /// A run's cycle sum, by its index among the member's distinct sums.
    Cycles(usize),
    /// The carry into a chunk of one of the member's chains.
    Carry(CarryEnd),
    /// A sent read, by its column.
    Read(usize),
}

/// A run's cycle products by their columns, each with the compact
/// coefficient it carries, or `None` when the monomial's weight carries it.
type CycleSum = Vec<(Option<usize>, Vec<usize>)>;

/// A factor after its rank from [`MemberPlan::ranked`], distinct per factor.
type Ranked = ((u8, usize, Reverse<usize>), Factor);

type Monomials = (Vec<(F128, Vec<Ranked>)>, Vec<CycleSum>);

/// A sum of monomials factored by leading factor: `constant + Σ lead · child`,
/// with the children in rank order.
pub(crate) struct Node<F> {
    constant: F128,
    children: Vec<(F, Node<F>)>,
}

/// The products one family's members share, each keyed by the sent values
/// it reads: each port's head, each cycle product and each chain's carries.
pub(in crate::stages::reduce::ports) struct Shared<V> {
    heads: Vec<(Vec<Option<usize>>, V)>,
    cycles: Vec<(Vec<usize>, V)>,
    carries: Vec<((Vec<usize>, usize), V)>,
}

impl<V> Default for Shared<V> {
    fn default() -> Self {
        Self {
            heads: Vec::new(),
            cycles: Vec::new(),
            carries: Vec::new(),
        }
    }
}

fn size() -> BinaryJoltVerifierError {
    PortError::from(RecordCheckError::Size).into()
}

fn find<K: PartialEq, V: Clone>(known: &[(K, V)], key: &K) -> Option<V> {
    let found = known.iter().find(|(seen, _)| seen == key);
    found.map(|(_, value)| value.clone())
}

impl MemberPlan {
    /// Each column's index among the family's sent values, for a read.
    fn sent_indices(&self) -> Vec<Option<usize>> {
        let mut openings = self.openings.iter();
        (self.columns.iter())
            .map(|column| {
                let read = matches!(column, PortColumn::Read(_));
                read.then(|| openings.next().copied().flatten().map(|i| i.get() - 1)).flatten()
            })
            .collect()
    }

    /// The factor order: shared products first, then reads with flags last,
    /// later columns first. It puts the factors most monomials share first.
    fn ranked(&self, factor: Factor) -> Ranked {
        let rank = match factor {
            Factor::Head(port) => (0, port, Reverse(0)),
            Factor::Cycles(index) => (1, index, Reverse(0)),
            Factor::Carry(end) => (2, end.chain, Reverse(end.end)),
            Factor::Read(column) => {
                let flag = matches!(
                    self.columns.get(column),
                    Some(PortColumn::Read(Functional::Flag(_)))
                );
                (3 + u8::from(flag), 0, Reverse(column))
            }
        };
        (rank, factor)
    }

    /// Each monomial's weight and private factors, and the distinct cycle sums they name.
    fn monomials(
        &self,
        weight: impl Fn(Option<usize>, &[usize]) -> Read<F128>,
    ) -> Read<Monomials> {
        let column = |index: usize| self.columns.get(index).ok_or_else(size);
        let factors = |range: &Range<usize>| self.factors.get(range.clone()).ok_or_else(size);
        let cycle =
            |index| matches!(self.columns.get(index), Some(PortColumn::Read(Functional::Cycle { .. })));
        let (mut terms, mut sums) = (Vec::with_capacity(self.terms.len()), Vec::new());
        let mut next = 0;
        for term in &self.terms {
            let first = next;
            next += 1;
            let (mut coefficient, mut public, mut private) = (Some(first), Vec::new(), Vec::new());
            let (range, run) = match term {
                Product::Single(_, range) => (range, None),
                Product::Carry(_, range, end) => {
                    private.push(self.ranked(Factor::Carry(*end)));
                    (range, None)
                }
                Product::Run(index) => {
                    let run = self.runs.get(*index).ok_or_else(size)?;
                    (&run.prefix, Some(run))
                }
            };
            let (mut cycles, mut prefix) = (Vec::new(), Vec::new());
            let protected = run.is_some_and(|run| run.protected.is_some());
            for &index in factors(range)? {
                if run.is_some() && cycle(index) {
                    cycles.push(index);
                    continue;
                }
                if protected {
                    prefix.push(index);
                }
                if matches!(column(index)?, PortColumn::Read(_)) {
                    private.push(self.ranked(Factor::Read(index)));
                } else {
                    public.push(index);
                }
            }
            if let Some(run) = run {
                let sum = if let Some(protected) = &run.protected {
                    let (other, rest): (Vec<usize>, Vec<_>) =
                        factors(protected)?.iter().copied().partition(|&index| cycle(index));
                    // The protected path differs from the prefix only in its
                    // cycle point.
                    if prefix != rest {
                        return Err(size());
                    }
                    coefficient = None;
                    next += 1;
                    vec![(Some(first), cycles), (Some(first + 1), other)]
                } else {
                    vec![(None, cycles)]
                };
                let index = sums.iter().position(|known| *known == sum).unwrap_or(sums.len());
                if index == sums.len() {
                    sums.push(sum);
                }
                let shared = [Factor::Head(run.port), Factor::Cycles(index)];
                private.extend(shared.map(|factor| self.ranked(factor)));
            }
            terms.push((weight(coefficient, &public)?, private));
        }
        Ok((terms, sums))
    }

    /// The products that the terminals of one family's members define over
    /// an opaque domain, from the plans alone, in member order.
    pub(in crate::stages::reduce::ports) fn auxiliary_products<'a>(
        members: impl IntoIterator<Item = &'a Self>,
    ) -> Read<usize> {
        let (mut tally, mut shared) = (Tally(0), Shared::default());
        for member in members {
            let public = vec![F128::zero(); member.columns.len()];
            let opened = member.openings.iter().flatten().map(|index| index.get());
            let sent = vec![(); opened.max().unwrap_or(0)];
            let coefficients = vec![F128::zero(); member.compact_term_count()];
            let _: Sum<()> = member.evaluate_in((&public, &sent), &coefficients, &mut shared, &mut tally)?;
        }
        Ok(tally.0)
    }

    /// The member's terminal over `domain`: `public` holds each public
    /// column's value, `sent` the family's endpoint values and `shared` the
    /// products its earlier members defined.
    pub(in crate::stages::reduce::ports) fn evaluate_in<D: StageDomain>(
        &self,
        (public, sent): (&[F128], &[D::Value]),
        coefficients: &[F128],
        shared: &mut Shared<D::Value>,
        domain: &mut D,
    ) -> Read<Sum<D::Value>> {
        let indices = self.sent_indices();
        let index = |column: usize| indices.get(column).copied().flatten().ok_or_else(size);
        let read = |column: usize| sent.get(index(column)?).cloned().ok_or_else(size);
        let (expected, actual) = (self.compact_term_count(), coefficients.len());
        if expected != actual {
            return Err(PortError::from(RecordCheckError::Terms { expected, actual }).into());
        }
        let coefficient = |index: usize| coefficients.get(index).copied().ok_or_else(size);
        let (terms, sums) = self.monomials(|recipe, columns| {
            let weight = recipe.map_or(Ok(F128::one()), coefficient)?;
            let mut values = columns.iter().map(|&column| public.get(column).ok_or_else(size));
            values.try_fold(weight, |weight, value| Ok(weight * *value?))
        })?;
        let trie = Node::new(terms);
        let (mut leads, mut values) = (Vec::new(), Vec::new());
        trie.leads(&mut leads);
        for factor in leads {
            let value = match factor {
                Factor::Read(column) => read(column)?,
                Factor::Head(port) => self.head(port, (&index, &read), shared, domain)?,
                Factor::Carry(end) => self.carry(end, (&index, &read), shared, domain)?,
                Factor::Cycles(sum) => {
                    let mut total = domain.constant(F128::zero());
                    for (weight, columns) in sums.get(sum).ok_or_else(size)? {
                        let key = columns.iter().map(|&c| index(c)).collect::<Read<Vec<_>>>()?;
                        let product = cycle_product(key, sent, shared, domain)?;
                        total = match *weight {
                            Some(weight) => domain.add_scaled(&total, &product, coefficient(weight)?),
                            None => domain.add(&total, &product),
                        };
                    }
                    total
                }
            };
            values.push((factor, value));
        }
        trie.evaluate(&values, true, domain)
    }

    /// A port's head from its carry-matrix pass, once per family.
    fn head<D: StageDomain>(
        &self,
        port: usize,
        (index, read): (&impl Fn(usize) -> Read<usize>, &impl Fn(usize) -> Read<D::Value>),
        shared: &mut Shared<D::Value>,
        domain: &mut D,
    ) -> Read<D::Value> {
        let matrices = self.head_matrices.get(port).map_or(&[][..], Vec::as_slice);
        let entries = matrices.iter().flatten().flatten();
        let key = entries.map(|entry| entry.map(index).transpose());
        let key = key.collect::<Read<Vec<_>>>()?;
        if let Some(head) = find(&shared.heads, &key) {
            return Ok(head);
        }
        // `None` is a structural zero; the first chunk's input is the public one.
        let mut state: [Option<D::Value>; 2] = [None, None];
        for (chunk, entries) in matrices.iter().enumerate() {
            let outputs = if chunk + 1 == matrices.len() { 1 } else { 2 };
            let mut next: [Option<D::Value>; 2] = [None, None];
            for (input, (value, row)) in state.iter().zip(entries).enumerate() {
                if chunk == 0 && input != 0 || chunk > 0 && value.is_none() {
                    continue;
                }
                for (output, entry) in next.iter_mut().zip(row).take(outputs) {
                    let Some(column) = *entry else { continue };
                    let mut term = read(column)?;
                    if let Some(value) = value.as_ref().filter(|_| chunk > 0) {
                        term = product(domain, value.clone(), term)?;
                    }
                    *output = Some(match output.take() {
                        Some(known) => domain.add(&known, &term),
                        None => term,
                    });
                }
            }
            state = next;
        }
        let [head, _] = state;
        let head = head.unwrap_or_else(|| domain.constant(F128::zero()));
        shared.heads.push((key, head.clone()));
        Ok(head)
    }

    /// The carry into chunk `end.end` by the recurrence
    /// `C_{c+1} = G_c + P_c · C_c` from the chain's first generating chunk,
    /// each carry once per family.
    fn carry<D: StageDomain>(
        &self,
        end: CarryEnd,
        (index, read): (&impl Fn(usize) -> Read<usize>, &impl Fn(usize) -> Read<D::Value>),
        shared: &mut Shared<D::Value>,
        domain: &mut D,
    ) -> Read<D::Value> {
        let chain = self.chains.get(end.chain).ok_or_else(size)?;
        let mut key = Vec::new();
        for (start, factors) in chain {
            key.extend([*start, factors.len()]);
            for &column in self.factors.get(factors.clone()).ok_or_else(size)? {
                key.push(index(column)?);
            }
        }
        // `factor(s, c)` is the read of chunk `c` on the path from start `s`.
        let factor = |(start, factors): &(usize, Range<usize>), chunk: usize| {
            let factors = self.factors.get(factors.clone());
            let offset = chunk.checked_sub(*start);
            offset.and_then(|offset| factors?.get(offset).copied())
        };
        let first = chain.iter().map(|(start, _)| *start).min().ok_or_else(size)?;
        let mut carry = None;
        for chunk in first..end.end {
            let cached = shared.carries.iter().find(|((known, c), _)| *c == chunk + 1 && *known == key);
            if let Some((_, known)) = cached {
                carry = Some(known.clone());
                continue;
            }
            let generate = chain.iter().find(|(start, _)| *start == chunk);
            let generate = generate.map(|start| factor(start, chunk).ok_or_else(size));
            let mut next = generate.map(|column| read(column?)).transpose()?;
            if let Some(carry) = carry {
                let before = chain.iter().filter(|(start, _)| *start < chunk);
                let mut columns = before.map(|start| factor(start, chunk));
                let propagate = columns.next().flatten().ok_or_else(size)?;
                if !columns.all(|column| column == Some(propagate)) {
                    return Err(size());
                }
                let term = product(domain, read(propagate)?, carry)?;
                next = Some(next.map_or(term.clone(), |generate| domain.add(&generate, &term)));
            }
            let next = next.ok_or_else(size)?;
            shared.carries.push(((key.clone(), chunk + 1), next.clone()));
            carry = Some(next);
        }
        carry.ok_or_else(size)
    }
}

fn product<D: StageDomain>(domain: &mut D, x: D::Value, y: D::Value) -> Read<D::Value> {
    domain.product(x, y).map_err(|error| D::error(error, size))
}

fn cycle_product<D: StageDomain>(
    key: Vec<usize>,
    sent: &[D::Value],
    shared: &mut Shared<D::Value>,
    domain: &mut D,
) -> Read<D::Value> {
    if let Some(value) = find(&shared.cycles, &key) {
        return Ok(value);
    }
    let mut values = key.iter().map(|&index| sent.get(index).cloned().ok_or_else(size));
    let mut total = values.next().ok_or_else(size)??;
    for value in values {
        total = product(domain, total, value?)?;
    }
    shared.cycles.push((key, total.clone()));
    Ok(total)
}

impl<F: Copy + Ord> Node<F> {
    /// Files each monomial under its lowest-ranked factor, then the rest of
    /// its factors below it.
    pub(crate) fn new<K: Copy + Ord>(monomials: Vec<(F128, Vec<(K, F)>)>) -> Self {
        let (constants, mut rest): (Vec<_>, _) =
            monomials.into_iter().partition(|(_, factors)| factors.is_empty());
        let constant = constants.iter().fold(F128::zero(), |total, (weight, _)| total + *weight);
        let mut node = Self { constant, children: Vec::new() };
        while let Some(&lead) = rest.iter().filter_map(|(_, factors)| factors.iter().min()).min() {
            let leads = |(_, factors): &(F128, Vec<(K, F)>)| factors.iter().min() == Some(&lead);
            let (group, others): (Vec<_>, _) = rest.into_iter().partition(leads);
            rest = others;
            let group = group.into_iter().map(|(weight, mut factors)| {
                let mut removed = false;
                factors.retain(|factor| *factor != lead || std::mem::replace(&mut removed, true));
                (weight, factors)
            });
            node.children.push((lead.1, Self::new(group.collect())));
        }
        node
    }

    /// The distinct leading factors in traversal order.
    pub(crate) fn leads(&self, out: &mut Vec<F>) {
        for (lead, child) in &self.children {
            if !out.contains(lead) {
                out.push(*lead);
            }
            child.leads(out);
        }
    }

    /// Each leading factor times the sum below it: a product below the
    /// root, a final pair at it.
    pub(crate) fn evaluate<D: StageDomain>(
        &self,
        values: &[(F, D::Value)],
        root: bool,
        domain: &mut D,
    ) -> Read<Sum<D::Value>> {
        let mut sum = Sum::new(domain.constant(self.constant));
        for (lead, child) in &self.children {
            let lead = find(values, lead).ok_or_else(size)?;
            if child.children.is_empty() {
                sum.add_scaled(domain, &lead, child.constant);
                continue;
            }
            let inner = child.evaluate(values, false, domain)?.affine;
            if root {
                sum.add_product(domain, lead, inner)?;
            } else {
                let product = product(domain, lead, inner)?;
                sum.affine = domain.add(&sum.affine, &product);
            }
        }
        Ok(sum)
    }
}
