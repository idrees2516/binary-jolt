//! Port link wire values, the owner of the one `inc_link` cell and the
//! port-aware `Advice(r_3)` presence. The codec is in `proof::router_cycle::ports`.

use super::{ClassLink, FlagLink, PortLinks};
use crate::points::PointsError;
use crate::claims::router_cycle::ports::{LinkOutput, LinkSource};
use crate::proof::LinkPresence;
use crate::stages::router::cycles::RouterCyclesBatchSumchecks;
use crate::statement::FamilyDescriptor;
use binary_jolt_arith::Layout;
use binary_jolt_transcript::event::Action;
use jolt_field::{JoltField, F128};

/// A flag family's sent input and cells.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlagLinkValues<V = F128> {
    /// `z_{link,P}`, sent before the batch's rounds.
    pub z_link: V,
    /// `W_f(r_3)` in flavour order.
    pub weights: Vec<V>,
    /// `count_P(r_3)`, its term of the advice coverage equation.
    pub count: V,
}

/// A class's sent input and its one weight.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassLinkValues<V = F128> {
    pub z_link: V,
    pub weight: V,
}

/// The port links' wire values: flag families in key order, then classes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PortLinkValues<V = F128> {
    pub flags: Vec<FlagLinkValues<V>>,
    pub classes: Vec<ClassLinkValues<V>>,
    /// `Inc(r_bit, r_3)`, present exactly when a port member owns the cell.
    pub inc_link: Option<V>,
}


/// The one link that writes `inc_link`; every other link pulling `Inc` aliases it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IncOwner {
    /// The native Zicclsm RAM router.
    Existing,
    /// The first flag family in key order.
    Flag,
    /// The first class, when the key has no flag family.
    Class,
}

impl PortLinks {
    /// The first present link pulling `Inc`: the existing members in
    /// framework order, then flag families in key order, then classes in
    /// class order. Every port link pulls `Inc`.
    pub fn inc_owner(&self, existing: LinkPresence) -> Option<IncOwner> {
        if existing.zicclsm {
            Some(IncOwner::Existing)
        } else if !self.flags.is_empty() {
            Some(IncOwner::Flag)
        } else if !self.classes.is_empty() {
            Some(IncOwner::Class)
        } else {
            None
        }
    }

    /// Each link's output slot actions in member order: weights are sent, the
    /// first link's `Inc` when a link owns it, and every other source reuses
    /// a router cell.
    pub fn actions(&self, owns_inc: bool) -> Vec<Vec<Action>> {
        let flags = self.flags.iter().map(FlagLink::output_slots);
        let classes = self.classes.iter().map(ClassLink::output_slots);
        (flags.chain(classes).enumerate())
            .map(|(member, slots)| {
                (slots.into_iter())
                    .map(|slot| match slot {
                        LinkOutput::Weight(_) => Action::Send,
                        LinkOutput::Source(LinkSource::Inc) if owns_inc && member == 0 => {
                            Action::Send
                        }
                        LinkOutput::Source(_) => Action::Skip,
                    })
                    .collect()
            })
            .collect()
    }
}

impl<F: JoltField> RouterCyclesBatchSumchecks<F> {
    /// [`Self::with_families`], sending `Advice(r_3)` also when a port family
    /// of `links` is occupied. Empty links build the same batch.
    pub fn with_port_families(
        layout: &Layout,
        r_1: Vec<F>,
        x: Vec<F>,
        descriptor: &FamilyDescriptor,
        links: &PortLinks,
    ) -> Result<Self, PointsError> {
        let mut batch = Self::with_families(layout, r_1, x, descriptor)?;
        if links.sends_advice() {
            batch.variant.set_advice();
        }
        Ok(batch)
    }
}
