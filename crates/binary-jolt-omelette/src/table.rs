//! The table: the verification unrolled into rows, its public wiring, the
//! witness words, and the closure machinery.
//!
//! The paper's Section 4.2: a row holds the two words of one compression
//! call, and the row is valid when hashing it gives its target — the target
//! being either public or a word of the row that consumes the output, so
//! each retained local relation only needs its dependency closure. The
//! layout — the row count, the wiring, the tags and the public constants —
//! is a pure function of the statement (the list with its slot indices and
//! the digest-derived selections), so the verifier reconstructs it without
//! any witness: the opening walk below runs twice, once with the
//! signature's words for the prover's table and once with placeholders for
//! the verifier's wiring. Rows are laid out per pair, subtree-consecutive,
//! and padded to a power of two with zero words whose checks pass
//! trivially.

use crate::field::F128;
use crate::hash::{compress, Tag};
use crate::signature::{selected_indices, Policy, Signature};

/// Where a row's output lands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// A word of the row that consumes this output.
    Parent(usize, u8),
    /// A public value: the public key or a padding zero.
    Public(F128),
}

/// One row's public metadata.
#[derive(Clone, Debug)]
pub struct RowMeta {
    /// The compression tag of the row.
    pub tag: Tag,
    /// The u-side constant `k0`.
    pub k0: F128,
    /// The v-side constant `k1`, with any public word folded in.
    pub k1: F128,
    /// The w-side constant `k2`.
    pub k2: F128,
    /// Where the row's output lands.
    pub target: Target,
    /// True when the row's second word is zero padding: the v-side is a
    /// public word folded into `k1`, and the padding tests enforce the zero.
    pub v_public: bool,
}

impl RowMeta {
    /// A trivially-passing padding row: zero words, zero target.
    pub fn padding() -> RowMeta {
        RowMeta {
            tag: Tag::SlotNode(0),
            k0: F128::ZERO,
            k1: F128::ZERO,
            k2: F128::ZERO,
            target: Target::Public(F128::ZERO),
            v_public: true,
        }
    }
}

/// The table: the wiring over the real rows plus the padded words.
#[derive(Clone)]
pub struct Table {
    /// The padded height, a power of two.
    pub m: usize,
    /// The real row count before padding.
    pub real: usize,
    /// The per-row metadata, padding rows carrying the trivial check.
    pub meta: Vec<RowMeta>,
    /// The words: `col0[r]` and `col1[r]` of row `r`.
    pub col0: Vec<F128>,
    pub col1: Vec<F128>,
}

impl Table {
    /// The row's output value: the hash of its words under its constants.
    pub fn row_output(&self, r: usize) -> F128 {
        let meta = &self.meta[r];
        self.col0[r]
            .add(meta.k0)
            .mul(self.col1[r].add(meta.k1))
            .add(meta.k2)
    }

    /// The target value the row's output must match.
    pub fn target_value(&self, r: usize) -> F128 {
        match self.meta[r].target {
            Target::Parent(p, c) => {
                if c == 0 {
                    self.col0[p]
                } else {
                    self.col1[p]
                }
            }
            Target::Public(y) => y,
        }
    }

    /// Check every real row's relation directly.
    pub fn check(&self) -> bool {
        for r in 0..self.real {
            if self.row_output(r) != self.target_value(r) {
                return false;
            }
        }
        true
    }

    /// The transitive dependency closure of a row set: every ancestor
    /// holding a target of a retained row.
    pub fn closure(&self, rows: &[usize]) -> Vec<usize> {
        let mut in_set = vec![false; self.real];
        let mut stack: Vec<usize> = Vec::new();
        for &r in rows {
            if r < self.real && !in_set[r] {
                in_set[r] = true;
                stack.push(r);
            }
        }
        while let Some(r) = stack.pop() {
            if let Target::Parent(p, _) = self.meta[r].target {
                if p < self.real && !in_set[p] {
                    in_set[p] = true;
                    stack.push(p);
                }
            }
        }
        (0..self.real).filter(|&r| in_set[r]).collect()
    }

    /// A linear claim on the flat table: coefficients over the interleaved
    /// layout `flat[2r] = col0[r]`, `flat[2r+1] = col1[r]`.
    pub fn flat_dot(&self, a: &[F128]) -> F128 {
        debug_assert_eq!(a.len(), 2 * self.m);
        (0..self.m)
            .map(|r| a[2 * r].mul(self.col0[r]).add(a[2 * r + 1].mul(self.col1[r])))
            .fold(F128::ZERO, |x, y| x.add(y))
    }
}

/// The leaf node of a location under the leaf row's constants.
fn leaf_node(location: F128) -> F128 {
    let (c0, c1, c2) = Tag::LocationLeaf(0).constants();
    location.add(c0).mul(F128(0xA0).add(c1)).add(c2)
}

fn slot_node(level: u8, left: F128, right: F128) -> F128 {
    compress(&Tag::SlotNode(level), left, right)
}

fn pk_node(level: u8, left: F128, right: F128) -> F128 {
    compress(&Tag::PkNode(level), left, right)
}

/// One pair's opening walk: the row metadata in order, plus the words the
/// rows carry. With `signature` present the words are the witness; without
/// it the words are placeholders and only the wiring is meaningful — the
/// walk is deterministic in the digest-derived indices and the slot, so
/// both passes produce the same structure.
fn pair_walk(
    digest: &[u8; 32],
    slot: usize,
    policy: Policy,
    pk: F128,
    signature: Option<&Signature>,
    base: usize,
) -> (Vec<RowMeta>, Vec<[F128; 2]>) {
    let indices = selected_indices(digest, policy);
    let (leaf_c0, leaf_c1, leaf_c2) = Tag::LocationLeaf(0).constants();
    let mut meta: Vec<RowMeta> = Vec::new();
    let mut words: Vec<[F128; 2]> = Vec::new();
    // The leaf rows.
    let location = |i: usize| -> F128 {
        match signature {
            Some(sig) => sig.locations[i],
            None => F128::ZERO,
        }
    };
    let leaf_values: Vec<F128> = indices
        .iter()
        .enumerate()
        .map(|(i, &j)| leaf_node(location(i)))
        .collect();
    let mut leaf_row_ids: Vec<usize> = Vec::new();
    for i in 0..indices.len() {
        meta.push(RowMeta {
            tag: Tag::LocationLeaf(0),
            k0: leaf_c0,
            k1: leaf_c1.add(F128(0xA0)),
            k2: leaf_c2,
            target: Target::Public(F128::ZERO),
            v_public: true,
        });
        words.push([location(i), F128::ZERO]);
        leaf_row_ids.push(base + meta.len() - 1);
    }
    // The multi-leaf opening: level by level.
    let mut on_path: Vec<(usize, F128, Option<usize>)> = indices
        .iter()
        .zip(leaf_values.iter())
        .zip(leaf_row_ids.iter())
        .map(|((&i, &v), &r)| (i, v, Some(r)))
        .collect();
    debug_assert!(leaf_row_ids.iter().all(|&r| r >= base));
    for l in 0..policy.slot_levels() {
        let sibling = |cursor: usize| -> F128 {
            match signature {
                Some(sig) => sig.slot_siblings[l][cursor],
                None => F128::ZERO,
            }
        };
        let mut next: Vec<(usize, F128, Option<usize>)> = Vec::new();
        let mut sibling_cursor = 0_usize;
        on_path.sort_by_key(|(i, _, _)| *i);
        let mut cursor = 0;
        while cursor < on_path.len() {
            let (i, v, producer) = on_path[cursor];
            let parent = i / 2;
            let left: F128;
            let right: F128;
            let left_producer: Option<usize>;
            let right_producer: Option<usize>;
            if cursor + 1 < on_path.len() && on_path[cursor + 1].0 / 2 == parent {
                let (_, v2, producer2) = on_path[cursor + 1];
                left = v;
                right = v2;
                left_producer = producer;
                right_producer = producer2;
                cursor += 2;
            } else {
                let sib = sibling(sibling_cursor);
                sibling_cursor += 1;
                if i % 2 == 0 {
                    left = v;
                    right = sib;
                    left_producer = producer;
                    right_producer = None;
                } else {
                    left = sib;
                    right = v;
                    left_producer = None;
                    right_producer = producer;
                }
                cursor += 1;
            }
            let node = slot_node(l as u8 + 1, left, right);
            let (k0, k1, k2) = Tag::SlotNode(l as u8 + 1).constants();
            meta.push(RowMeta {
                tag: Tag::SlotNode(l as u8 + 1),
                k0,
                k1,
                k2,
                target: Target::Public(F128::ZERO),
                v_public: false,
            });
            words.push([left, right]);
            let row_id = base + meta.len() - 1;
            if let Some(p) = left_producer {
                meta[p - base].target = Target::Parent(row_id, 0);
            }
            if let Some(p) = right_producer {
                meta[p - base].target = Target::Parent(row_id, 1);
            }
            next.push((parent, node, Some(row_id)));
        }
        on_path = next;
    }
    // The public-key path.
    let pk_sibling = |l: usize| -> F128 {
        match signature {
            Some(sig) => sig.pk_siblings[l],
            None => F128::ZERO,
        }
    };
    let mut current = on_path[0].1;
    let mut current_producer = on_path[0].2;
    let mut index = slot;
    for l in 0..policy.pk_levels() {
        let sib = pk_sibling(l);
        let left: F128;
        let right: F128;
        let left_producer: Option<usize>;
        let right_producer: Option<usize>;
        if index % 2 == 0 {
            left = current;
            right = sib;
            left_producer = current_producer;
            right_producer = None;
        } else {
            left = sib;
            right = current;
            left_producer = None;
            right_producer = current_producer;
        }
        let node = pk_node(l as u8 + 1, left, right);
        let (k0, k1, k2) = Tag::PkNode(l as u8 + 1).constants();
        meta.push(RowMeta {
            tag: Tag::PkNode(l as u8 + 1),
            k0,
            k1,
            k2,
            target: Target::Public(F128::ZERO),
            v_public: false,
        });
        words.push([left, right]);
        let row_id = base + meta.len() - 1;
        if let Some(p) = left_producer {
            meta[p - base].target = Target::Parent(row_id, 0);
        }
        if let Some(p) = right_producer {
            meta[p - base].target = Target::Parent(row_id, 1);
        }
        current = node;
        current_producer = Some(row_id);
        index /= 2;
    }
    if let Some(p) = current_producer {
        meta[p - base].target = Target::Public(pk);
    }
    (meta, words)
}

/// The verifier's wiring: the row metadata with placeholder words.
pub fn layout(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    policy: Policy,
) -> (Vec<RowMeta>, usize) {
    let mut meta: Vec<RowMeta> = Vec::new();
    let mut base = 0_usize;
    for ((pk, digest), &slot) in list.iter().zip(slots.iter()) {
        let (pair_meta, _) = pair_walk(digest, slot, policy, *pk, None, base);
        base += pair_meta.len();
        meta.extend(pair_meta);
    }
    let real = meta.len();
    let mut m = real.next_power_of_two().max(2);
    if m == real && real > 0 {
        m *= 2;
    }
    while meta.len() < m {
        meta.push(RowMeta::padding());
    }
    (meta, real)
}

/// The padded height the layout produces.
pub fn padded_height(real: usize) -> usize {
    let mut m = real.next_power_of_two().max(2);
    if m == real && real > 0 {
        m *= 2;
    }
    m
}

/// Build the whole table: the wiring plus the witness words.
pub fn build(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    signatures: &[Signature],
    policy: Policy,
) -> Table {
    debug_assert_eq!(list.len(), slots.len());
    let mut meta: Vec<RowMeta> = Vec::new();
    let mut col0: Vec<F128> = Vec::new();
    let mut col1: Vec<F128> = Vec::new();
    let mut base = 0_usize;
    for (i, ((pk, digest), sig)) in list.iter().zip(signatures.iter()).enumerate() {
        let (pair_meta, words) = pair_walk(digest, slots[i], policy, *pk, Some(sig), base);
        base += pair_meta.len();
        for (m, w) in pair_meta.into_iter().zip(words.into_iter()) {
            meta.push(m);
            col0.push(w[0]);
            col1.push(w[1]);
        }
    }
    let real = meta.len();
    let m = padded_height(real);
    while meta.len() < m {
        meta.push(RowMeta::padding());
        col0.push(F128::ZERO);
        col1.push(F128::ZERO);
    }
    Table {
        m,
        real,
        meta,
        col0,
        col1,
    }
}

/// The canonical statement bytes the Fiat-Shamir stream opens over.
pub fn statement_bytes(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    policy: Policy,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(64 + list.len() * 56);
    out.extend_from_slice(b"omelette/statement-v1");
    out.extend_from_slice(&(policy.slots as u64).to_le_bytes());
    out.extend_from_slice(&(policy.locations as u64).to_le_bytes());
    out.extend_from_slice(&(policy.subset as u64).to_le_bytes());
    out.extend_from_slice(&(list.len() as u64).to_le_bytes());
    for ((pk, digest), slot) in list.iter().zip(slots.iter()) {
        out.extend_from_slice(&pk.to_le());
        out.extend_from_slice(digest);
        out.extend_from_slice(&(*slot as u64).to_le_bytes());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::message_digest;
    use crate::signature::{keygen, sign};

    fn build_test_table(pairs: usize) -> Table {
        let policy = Policy::TEST;
        let mut list = Vec::new();
        let mut slots = Vec::new();
        let mut signatures = Vec::new();
        for k in 0..pairs {
            let seed = [k as u8; 32];
            let (pk, mut sk) = keygen(seed, policy);
            for i in 0..policy.slots {
                let message = format!("message {k}/{i}");
                let sig = sign(&mut sk, message.as_bytes(), policy).expect("signs");
                list.push((pk, message_digest(message.as_bytes())));
                slots.push(sig.slot);
                signatures.push(sig);
            }
        }
        build(&list, &slots, &signatures, policy)
    }

    #[test]
    fn the_table_checks_directly() {
        let table = build_test_table(3);
        assert!(table.check(), "every row's relation holds");
    }

    #[test]
    fn the_layout_is_deterministic_in_row_count() {
        let policy = Policy::TEST;
        // The row count depends on the digest-derived merge pattern, which
        // is still a pure function of the statement: building twice gives
        // the same layout, and the padding rule is the power of two.
        let table = build_test_table(5);
        let mut list = Vec::new();
        let mut slots = Vec::new();
        for k in 0..5_usize {
            let seed = [k as u8; 32];
            let (pk, mut sk) = keygen(seed, policy);
            for i in 0..policy.slots {
                let message = format!("message {k}/{i}");
                let sig = sign(&mut sk, message.as_bytes(), policy).expect("signs");
                list.push((pk, message_digest(message.as_bytes())));
                slots.push(sig.slot);
            }
        }
        let (wiring, wiring_real) = layout(&list, &slots, policy);
        assert_eq!(wiring.len(), table.m);
        assert_eq!(wiring_real, table.real);
        assert_eq!(padded_height(table.real), table.m);
        assert!(table.m.is_power_of_two());
        assert!(table.m >= table.real);
    }

    #[test]
    fn the_wiring_matches_the_witness_walk() {
        // The verifier's placeholder walk must reproduce the prover's
        // wiring exactly: the same targets, the same flags.
        let policy = Policy::TEST;
        let table = build_test_table(3);
        let mut list = Vec::new();
        let mut slots = Vec::new();
        // Rebuild the statement pieces from the same messages.
        for k in 0..3_usize {
            let seed = [k as u8; 32];
            let (pk, mut sk) = keygen(seed, policy);
            for i in 0..policy.slots {
                let message = format!("message {k}/{i}");
                let sig = sign(&mut sk, message.as_bytes(), policy).expect("signs");
                list.push((pk, message_digest(message.as_bytes())));
                slots.push(sig.slot);
            }
        }
        let (wiring, wiring_real) = layout(&list, &slots, policy);
        assert_eq!(wiring.len(), table.meta.len());
        for (w, t) in wiring.iter().zip(table.meta.iter()) {
            assert_eq!(w.target, t.target);
            assert_eq!(w.v_public, t.v_public);
            assert_eq!(w.k0, t.k0);
            assert_eq!(w.k1, t.k1);
            assert_eq!(w.k2, t.k2);
        }
    }

    #[test]
    fn a_tampered_word_breaks_the_table() {
        let mut table = build_test_table(3);
        table.col0[0] = table.col0[0].add(F128(1));
        assert!(!table.check());
    }

    #[test]
    fn the_closure_covers_the_ancestor_chain() {
        let table = build_test_table(3);
        let closure = table.closure(&[0]);
        // The leaf row's chain: the slot-tree path rows above it plus the
        // public-key path rows.
        let policy = Policy::TEST;
        assert!(closure.len() >= policy.slot_levels() + policy.pk_levels());
        assert!(closure.iter().all(|&r| r < table.real));
    }

    #[test]
    fn the_statement_bytes_bind_the_whole_list() {
        let policy = Policy::TEST;
        let list = vec![(F128(7), message_digest(b"m"))];
        let slots = vec![1_usize];
        let a = statement_bytes(&list, &slots, policy);
        assert_eq!(a, statement_bytes(&list, &slots, policy));
        let slots2 = vec![2_usize];
        assert_ne!(a, statement_bytes(&list, &slots2, policy));
        let list2 = vec![(F128(8), message_digest(b"m"))];
        assert_ne!(a, statement_bytes(&list2, &slots, policy));
    }
}
