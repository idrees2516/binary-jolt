//! The stateful hash-based signing layer.
//!
//! The paper's Section 5 instantiation: a key holds `B` slots, each slot a
//! hash tree over `a` secret locations; the message digest selects `d` of
//! them, and the raw signature reveals the selected secrets with the sibling
//! node values up to the public key. The lane's compression is the tagged
//! word multiplication of `hash.rs` (the "modified compression function"
//! the paper's benchmark configuration also marks). `Sign` is stateful:
//! each new message takes the next unused slot, a repeated message returns
//! its recorded signature, and the budget is the slot count.
//!
//! The paper's Section 5.4 (outside the provided excerpt) binds the slot
//! choices through a counter tree whose root opens the aggregate; this lane
//! publishes the slot indices in the statement instead — the same
//! one-to-one correspondence between valid tables and valid raw signature
//! vectors, achieved without the multiplicative selection tree. The
//! divergence is deliberate and marked in the lane's report.

use crate::field::F128;
use crate::hash::{compress, message_digest, SelectionStream, Tag};

/// The public signing policy.
#[derive(Clone, Copy, Debug)]
pub struct Policy {
    /// The slots per key, a power of two.
    pub slots: usize,
    /// The secret locations per slot, a power of two.
    pub locations: usize,
    /// The locations a message digest selects.
    pub subset: usize,
}

impl Policy {
    /// The benchmark policy: eight slots of sixty-four locations, four
    /// selected by the digest.
    pub const BENCH: Policy = Policy {
        slots: 8,
        locations: 64,
        subset: 4,
    };

    /// The small policy the test battery runs.
    pub const TEST: Policy = Policy {
        slots: 4,
        locations: 16,
        subset: 2,
    };

    pub fn slot_levels(&self) -> usize {
        self.locations.trailing_zeros() as usize
    }

    pub fn pk_levels(&self) -> usize {
        self.slots.trailing_zeros() as usize
    }
}

/// The secret key: the seed and the signing state.
pub struct SecretKey {
    seed: [u8; 32],
    /// The next unassigned slot.
    next_slot: usize,
    /// The message digests already signed, with their slots, so a repeated
    /// message returns its recorded signature.
    assigned: Vec<([u8; 32], usize)>,
}

/// The raw signature on one message.
#[derive(Clone, Debug)]
pub struct Signature {
    /// The slot the message occupies; published in the statement.
    pub slot: usize,
    /// The selected location words, in index order.
    pub locations: Vec<F128>,
    /// The selected location indices.
    pub indices: Vec<usize>,
    /// The sibling node values up the slot tree, level by level.
    pub slot_siblings: Vec<Vec<F128>>,
    /// The sibling slot-root values up the public-key tree.
    pub pk_siblings: Vec<F128>,
}

/// The public key: the root word of the key tree over the slot roots.
pub type PublicKey = F128;

/// One slot's tree over its locations, all levels' node values cached.
struct SlotTree {
    levels: Vec<Vec<F128>>,
}

impl SlotTree {
    fn build(locations: &[F128]) -> SlotTree {
        let mut levels = Vec::new();
        let mut current: Vec<F128> = locations.iter().map(|l| leaf_node(*l)).collect();
        levels.push(current.clone());
        for l in 1..current.len().trailing_zeros() as usize + 1 {
            let mut next = Vec::with_capacity(current.len() / 2);
            for pair in current.chunks(2) {
                next.push(slot_node(l as u8, pair[0], pair[1]));
            }
            current = next;
            levels.push(current.clone());
        }
        SlotTree { levels }
    }

    fn node(&self, level: usize, index: usize) -> F128 {
        self.levels[level][index]
    }

    fn root(&self) -> F128 {
        self.levels[self.levels.len() - 1][0]
    }
}


/// The public-key tree over the slot roots, all levels cached.
struct PkTree {
    /// Level 0 holds the slot roots; the last level holds the key.
    levels: Vec<Vec<F128>>,
}

impl PkTree {
    fn build(seed: &[u8; 32], policy: Policy) -> PkTree {
        let mut levels: Vec<Vec<F128>> = Vec::new();
        let slot_roots: Vec<F128> = (0..policy.slots)
            .map(|slot| slot_root(seed, slot, policy))
            .collect();
        levels.push(slot_roots.clone());
        let mut current = slot_roots;
        for l in 1..policy.pk_levels() + 1 {
            let mut next = Vec::with_capacity(current.len() / 2);
            for pair in current.chunks(2) {
                next.push(pk_node(l as u8, pair[0], pair[1]));
            }
            current = next;
            levels.push(current.clone());
        }
        PkTree { levels }
    }
}

/// The location words of one slot, from the domain-separated stream.
pub fn slot_locations(seed: &[u8; 32], slot: usize, policy: Policy) -> Vec<F128> {
    use shake::digest::{ExtendableOutput, Update, XofReader};
    (0..policy.locations)
        .map(|i| {
            let mut sponge = shake::Shake256::default();
            sponge.update(b"omelette/loc-v1");
            sponge.update(seed);
            sponge.update(&slot.to_le_bytes());
            sponge.update(&i.to_le_bytes());
            let mut reader = sponge.finalize_xof();
            let mut bytes = [0_u8; 16];
            reader.read(&mut bytes);
            F128::from_le(bytes)
        })
        .collect()
}

/// The slot-tree leaf node of a location: the leaf row hashes the location
/// against the public level word.
fn leaf_node(location: F128) -> F128 {
    let (c0, c1, c2) = Tag::LocationLeaf(0).constants();
    location.add(c0).mul(F128(0xA0).add(c1)).add(c2)
}

/// The internal slot-tree node at a level.
fn slot_node(level: u8, left: F128, right: F128) -> F128 {
    compress(&Tag::SlotNode(level), left, right)
}

/// The public-key tree node at a level.
fn pk_node(level: u8, left: F128, right: F128) -> F128 {
    compress(&Tag::PkNode(level), left, right)
}

/// The slot root of one slot.
fn slot_root(seed: &[u8; 32], slot: usize, policy: Policy) -> F128 {
    SlotTree::build(&slot_locations(seed, slot, policy)).root()
}

/// The public key: the root of the tree over the slot roots.
fn pk_root(seed: &[u8; 32], policy: Policy) -> F128 {
    PkTree::build(seed, policy).levels[policy.pk_levels()][0]
}

/// The digest's selected location indices: `d` distinct positions.
pub fn selected_indices(digest: &[u8; 32], policy: Policy) -> Vec<usize> {
    let mut stream = SelectionStream::over(digest);
    let mut out: Vec<usize> = Vec::with_capacity(policy.subset);
    while out.len() < policy.subset {
        let candidate = stream.next_below(policy.locations);
        if !out.contains(&candidate) {
            out.push(candidate);
        }
    }
    out.sort_unstable();
    out
}

/// Generate a key pair from a seed.
pub fn keygen(seed: [u8; 32], policy: Policy) -> (PublicKey, SecretKey) {
    (
        pk_root(&seed, policy),
        SecretKey {
            seed,
            next_slot: 0,
            assigned: Vec::new(),
        },
    )
}

/// Sign a message, statefully.
pub fn sign(key: &mut SecretKey, message: &[u8], policy: Policy) -> Result<Signature, String> {
    let digest = message_digest(message);
    if let Some(&(_, slot)) = key.assigned.iter().find(|(d, _)| d == &digest) {
        return sign_at(key.seed, slot, &digest, policy);
    }
    if key.next_slot >= policy.slots {
        return Err("the slot budget is exhausted".into());
    }
    let slot = key.next_slot;
    key.next_slot += 1;
    key.assigned.push((digest, slot));
    sign_at(key.seed, slot, &digest, policy)
}

/// Build the signature for a fixed slot and pair position.
fn sign_at(
    seed: [u8; 32],
    slot: usize,
    digest: &[u8; 32],
    policy: Policy,
) -> Result<Signature, String> {
    let indices = selected_indices(digest, policy);
    let locations = slot_locations(&seed, slot, policy);
    let tree = SlotTree::build(&locations);
    // The multi-leaf opening: level by level, the on-path nodes computed,
    // the co-path siblings collected from the cached tree.
    let mut on_path: Vec<(usize, F128)> = indices
        .iter()
        .map(|&i| (i, tree.node(0, i)))
        .collect();
    let mut slot_siblings: Vec<Vec<F128>> = Vec::new();
    for l in 0..policy.slot_levels() {
        let mut next: Vec<(usize, F128)> = Vec::new();
        let mut siblings: Vec<F128> = Vec::new();
        let mut cursor = 0;
        while cursor < on_path.len() {
            let (i, v) = on_path[cursor];
            let parent = i / 2;
            if cursor + 1 < on_path.len() && on_path[cursor + 1].0 / 2 == parent {
                next.push((parent, slot_node(l as u8 + 1, v, on_path[cursor + 1].1)));
                cursor += 2;
            } else {
                let other = if i % 2 == 0 { i + 1 } else { i - 1 };
                let sibling = tree.node(l, other);
                siblings.push(sibling);
                let left = if i % 2 == 0 { v } else { sibling };
                let right = if i % 2 == 0 { sibling } else { v };
                next.push((parent, slot_node(l as u8 + 1, left, right)));
                cursor += 1;
            }
        }
        slot_siblings.push(siblings);
        on_path = next;
    }
    // The slot root feeds the public-key path; the siblings are the
    // subtree roots at the neighbor positions, from the cached tree.
    let pk_tree = PkTree::build(&seed, policy);
    let mut current = on_path[0].1;
    let mut pk_siblings = Vec::new();
    let mut index = slot;
    for l in 0..policy.pk_levels() {
        let neighbor = if index % 2 == 0 { index + 1 } else { index - 1 };
        let sibling = pk_tree.levels[l][neighbor];
        let left = if index % 2 == 0 { current } else { sibling };
        let right = if index % 2 == 0 { sibling } else { current };
        pk_siblings.push(sibling);
        current = pk_node(l as u8 + 1, left, right);
        index /= 2;
    }
    Ok(Signature {
        slot,
        locations: indices.iter().map(|&i| locations[i]).collect(),
        indices,
        slot_siblings,
        pk_siblings,
    })
}

/// Verify one raw signature against a public key.
pub fn verify(pk: PublicKey, message: &[u8], signature: &Signature, policy: Policy) -> bool {
    let digest = message_digest(message);
    let selected = selected_indices(&digest, policy);
    if selected != signature.indices {
        return false;
    }
    if signature.slot >= policy.slots {
        return false;
    }
    let mut on_path: Vec<(usize, F128)> = signature
        .indices
        .iter()
        .zip(signature.locations.iter())
        .map(|(&i, &l)| (i, leaf_node(l)))
        .collect();
    for (l, siblings) in signature.slot_siblings.iter().enumerate() {
        let mut next = Vec::new();
        let mut sibling_cursor = 0;
        let mut cursor = 0;
        on_path.sort_by_key(|(i, _)| *i);
        while cursor < on_path.len() {
            let (i, v) = on_path[cursor];
            let parent = i / 2;
            if cursor + 1 < on_path.len() && on_path[cursor + 1].0 / 2 == parent {
                next.push((parent, slot_node(l as u8 + 1, v, on_path[cursor + 1].1)));
                cursor += 2;
            } else {
                if sibling_cursor >= siblings.len() {
                    return false;
                }
                let sibling = siblings[sibling_cursor];
                sibling_cursor += 1;
                let left = if i % 2 == 0 { v } else { sibling };
                let right = if i % 2 == 0 { sibling } else { v };
                next.push((parent, slot_node(l as u8 + 1, left, right)));
                cursor += 1;
            }
        }
        if sibling_cursor != siblings.len() {
            return false;
        }
        on_path = next;
    }
    if on_path.len() != 1 {
        return false;
    }
    let mut current = on_path[0].1;
    let mut index = signature.slot;
    for (l, sibling) in signature.pk_siblings.iter().enumerate() {
        if l >= policy.pk_levels() {
            return false;
        }
        let left = if index % 2 == 0 { current } else { *sibling };
        let right = if index % 2 == 0 { *sibling } else { current };
        current = pk_node(l as u8 + 1, left, right);
        index /= 2;
    }
    current == pk
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seed(i: u64) -> [u8; 32] {
        let mut out = [0_u8; 32];
        out[..8].copy_from_slice(&i.to_le_bytes());
        out
    }

    #[test]
    fn sign_and_verify_round_trip() {
        let policy = Policy::TEST;
        let (pk, mut sk) = keygen(seed(1), policy);
        let sig = sign(&mut sk, b"message one", policy).expect("signs");
        assert!(verify(pk, b"message one", &sig, policy));
        assert!(!verify(pk, b"message two", &sig, policy));
        assert!(!verify(pk.add(F128(1)), b"message one", &sig, policy));
    }

    #[test]
    fn tampered_signature_rejects() {
        let policy = Policy::TEST;
        let (pk, mut sk) = keygen(seed(2), policy);
        let sig = sign(&mut sk, b"tamper target", policy).expect("signs");
        let mut bad = sig.clone();
        bad.locations[0] = bad.locations[0].add(F128(1));
        assert!(!verify(pk, b"tamper target", &bad, policy));
        let mut bad2 = sig.clone();
        bad2.slot_siblings[0][0] = bad2.slot_siblings[0][0].add(F128(1));
        assert!(!verify(pk, b"tamper target", &bad2, policy));
        let mut bad3 = sig.clone();
        bad3.pk_siblings[0] = bad3.pk_siblings[0].add(F128(1));
        assert!(!verify(pk, b"tamper target", &bad3, policy));
    }

    #[test]
    fn signing_is_stateful_and_bounded() {
        let policy = Policy::TEST;
        let (pk, mut sk) = keygen(seed(3), policy);
        let a = sign(&mut sk, b"same message", policy).expect("signs");
        let b = sign(&mut sk, b"same message", policy).expect("signs");
        assert_eq!(a.slot, b.slot);
        assert!(verify(pk, b"same message", &a, policy));
        let mut slots = vec![a.slot];
        for i in 0..policy.slots - 1 {
            let sig = sign(&mut sk, format!("fresh {i}").as_bytes(), policy);
            match sig {
                Ok(s) => slots.push(s.slot),
                Err(_) => panic!("the budget should not be exhausted yet"),
            }
        }
        assert_eq!(slots.len(), policy.slots);
        assert!(sign(&mut sk, b"one too many", policy).is_err());
    }

    #[test]
    fn distinct_digests_select_distinct_sets() {
        let policy = Policy::TEST;
        let s1 = selected_indices(&message_digest(b"alpha"), policy);
        let s2 = selected_indices(&message_digest(b"beta"), policy);
        assert_eq!(s1.len(), policy.subset);
        assert_ne!(s1, s2);
    }

    #[test]
    fn keys_are_seed_separated() {
        let policy = Policy::TEST;
        let (pk1, _) = keygen(seed(4), policy);
        let (pk2, _) = keygen(seed(5), policy);
        assert_ne!(pk1, pk2);
    }
}
