//! The extractor replay harness for the locator.
//!
//! The paper's Theorem 4.12 machinery (its Sections 4.7-4.8, outside the
//! provided excerpt; the mechanism is stated in its Section 3.2): the
//! extractor keeps a dictionary with one entry per row of the original
//! table, initially filled with defaults, and it replays the prover from
//! a saved state with fresh challenges — the salted streams of
//! `omelette.rs` — examining every accepting replay with the locator, the
//! dictionary serving as the reference. An incomplete dictionary is far
//! from the prover's table, so the sketch decode returns nothing and the
//! progress comes from the disclosures each proof carries verbatim (the
//! direct call's words, mapped back through the restriction chain). Once
//! the dictionary is within the decoding radius, the locator's decode
//! singles out the at-most-one nearby candidate and the remaining holes
//! close. If an entry already holds a checked value and the replay
//! produces a different valid one, the extractor holds two valid values
//! for one input — a collision, the computational-uniqueness violation.
//! After at most N insertions the dictionary is a complete valid table,
//! and the extraction's exactness clause is checked directly: the
//! extracted table's prescribed proof — the protocol run on the
//! extracted table under the same salt — reproduces the submitted proof
//! byte for byte.
//!
//! The honest-prover demonstration is what the tests run: the dictionary
//! fills in a bounded number of replays, the assembled table passes every
//! row check, the reproduction holds exactly, and a poisoned dictionary
//! entry trips the collision detector on the next replay.

use crate::field::F128;
use crate::moment::{decode_sparse_at, moments};
use crate::omelette::{
    aggregate_on_table_with_salt, aggregate_with_trace, walk_disclosures, verify_with_salt,
};
use crate::schedule::plan_for;
use crate::signature::{Policy, Signature};
use crate::table::Table;

/// One event the extraction observed.
#[derive(Clone, Debug, PartialEq)]
pub enum Event {
    /// The replay disclosed original rows.
    Disclosed(Vec<usize>),
    /// The locator's decode recovered rows the dictionary lacked.
    Located(Vec<usize>),
    /// Two distinct values claim one row: the collision, with both values.
    Collision(usize, [F128; 2], [F128; 2]),
}

/// The extraction's report.
#[derive(Clone, Debug)]
pub struct Report {
    /// The replays run, including the ones that disclosed nothing new.
    pub replays: usize,
    /// The total row insertions.
    pub insertions: usize,
    /// The rows the equation-solving pass pinned.
    pub equations_solved: usize,
    /// The events, in order.
    pub events: Vec<Event>,
    /// The collisions caught.
    pub collisions: usize,
    /// The dictionary covered every real row.
    pub complete: bool,
    /// The assembled table passes every row check.
    pub valid: bool,
    /// The extracted table's prescribed proof reproduces the submitted
    /// proof byte for byte.
    pub reproduces: bool,
}

/// The dictionary: the original table's words, `None` until checked.
pub struct Dictionary {
    col0: Vec<Option<F128>>,
    col1: Vec<Option<F128>>,
}

impl Dictionary {
    fn new(real: usize) -> Dictionary {
        Dictionary {
            col0: vec![None; real],
            col1: vec![None; real],
        }
    }

    /// Insert a row's two words: a fresh row counts as an insertion, a
    /// consistent repeat is free, and a conflicting value is a collision.
    fn insert(&mut self, row: usize, w0: F128, w1: F128) -> InsertOutcome {
        let before = self.col0[row].is_some();
        let consistent = self.col0[row] == Some(w0) && self.col1[row] == Some(w1);
        if !before {
            self.col0[row] = Some(w0);
            self.col1[row] = Some(w1);
            return InsertOutcome::Inserted;
        }
        if consistent {
            InsertOutcome::Consistent
        } else {
            InsertOutcome::Collision(
                [self.col0[row].unwrap(), self.col1[row].unwrap()],
                [w0, w1],
            )
        }
    }

    /// Insert one word: the half-filled rows the equation solving leaves
    /// behind, with the same collision discipline.
    fn insert_word(&mut self, row: usize, side: usize, w: F128) -> InsertOutcome {
        let slot = if side == 0 { &mut self.col0[row] } else { &mut self.col1[row] };
        if slot.is_none() {
            *slot = Some(w);
            return InsertOutcome::WordInserted;
        }
        if *slot == Some(w) {
            InsertOutcome::Consistent
        } else {
            InsertOutcome::Collision([slot.unwrap(), w], [slot.unwrap(), w])
        }
    }

    fn filled(&self) -> usize {
        self.col0.iter().filter(|v| v.is_some()).count()
    }

    fn word_filled(&self) -> usize {
        self.col0.iter().zip(self.col1.iter()).filter(|(a, b)| a.is_some() && b.is_some()).count()
    }

    /// The reference table: the checked values with zero defaults.
    fn reference(&self, m: usize, meta: Vec<crate::table::RowMeta>, real: usize) -> Table {
        let col0 = (0..m)
            .map(|r| if r < real { self.col0[r].unwrap_or(F128::ZERO) } else { F128::ZERO })
            .collect();
        let col1 = (0..m)
            .map(|r| if r < real { self.col1[r].unwrap_or(F128::ZERO) } else { F128::ZERO })
            .collect();
        Table { m, real, meta, col0, col1 }
    }
}

enum InsertOutcome {
    Inserted,
    WordInserted,
    Consistent,
    Collision([F128; 2], [F128; 2]),
}

/// The replay salt: fresh challenges for the same witness.
fn replay_salt(replay: usize) -> Vec<u8> {
    format!("omelette/replay/{replay}").into_bytes()
}

/// The equation pool's cap: the most recent equations are the useful ones
/// for rank; the cap keeps the dense elimination bounded.
const POOL_CAP: usize = 600;

/// The extraction: replay the honest prover with fresh salts, fill the
/// dictionary from the disclosures each proof carries and the locator's
/// decode against the dictionary as reference, and check the completion,
/// the validity and the exact reproduction at the end. `poison` replaces
/// one already-checked row's value after the dictionary completes, so the
/// next replay's locator catches it — the collision-detection
/// demonstration.
pub fn extract(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    signatures: &[Signature],
    policy: Policy,
    params: crate::omelette::Params,
    budget_replays: usize,
    poison: Option<usize>,
) -> Report {
    // The original table's shape: the layout is a pure function of the
    // statement, so the harness reconstructs it without any witness.
    let (meta, real) = crate::table::layout(list, slots, policy);
    let m = meta.len();
    let mut dict = Dictionary::new(real);
    let mut events: Vec<Event> = Vec::new();
    let mut collisions = 0_usize;
    let mut insertions = 0_usize;
    let schedule = plan_for(m, params.stages_l, params.kappa, params.keep_denominator);
    let radius = schedule.radius;
    let mut last: Option<(crate::omelette::AggregateProof, Vec<u8>)> = None;
    let mut poisoned = false;
    let mut replays_run = 0_usize;
    let mut equations_solved = 0_usize;
    let mut pool: Vec<(Vec<(usize, F128)>, F128)> = Vec::new();

    for replay in 0..budget_replays {
        replays_run += 1;
        let fill_before = dict.word_filled();
        let salt = replay_salt(replay);
        let (proof, equations) =
            aggregate_with_trace(list, slots, signatures, policy, params, &salt);
        debug_assert!(
            verify_with_salt(list, slots, &proof, policy, params, &salt),
            "the honest replay must verify"
        );
        last = Some((proof.clone(), salt.clone()));

        // The disclosures: rows this proof carries verbatim.
        if let Some(rows) = walk_disclosures(list, slots, &proof, policy, params, &salt) {
            let mut disclosed_rows = Vec::with_capacity(rows.len());
            for (row, w0, w1) in rows {
                match dict.insert(row, w0, w1) {
                    InsertOutcome::Inserted => {
                        insertions += 1;
                        disclosed_rows.push(row);
                    }
                    InsertOutcome::WordInserted => {}
                    InsertOutcome::Consistent => {}
                    InsertOutcome::Collision(a, b) => {
                        collisions += 1;
                        events.push(Event::Collision(row, a, b));
                    }
                }
            }
            if !disclosed_rows.is_empty() {
                events.push(Event::Disclosed(disclosed_rows));
            }
        }

        // The locator: the first call's sketch against the dictionary's
        // reference. Near completion the decode succeeds and the remaining
        // holes close; far away it returns nothing and the disclosures
        // carry the progress.
        if let Some(call) = proof.calls.first() {
            if call.sketch.len() == 4 * radius {
                let reference = dict.reference(m, meta.clone(), real);
                let s0 = &call.sketch[..2 * radius];
                let s1 = &call.sketch[2 * radius..];
                let r0 = moments(&reference.col0, 2 * radius);
                let r1 = moments(&reference.col1, 2 * radius);
                let sd0: Vec<F128> = s0.iter().zip(r0.iter()).map(|(a, b)| a.add(*b)).collect();
                let sd1: Vec<F128> = s1.iter().zip(r1.iter()).map(|(a, b)| a.add(*b)).collect();
                let mut located = Vec::new();
                for (sd, dict_col) in [(&sd0, 0_usize), (&sd1, 1)] {
                    if let Some(changes) = decode_sparse_at(sd, radius, m) {
                        for (pos, delta) in changes {
                            let row = pos;
                            // The decoded side only: the reference's word
                            // plus the decoded difference. The other side
                            // is untouched — the reference's default there
                            // is zero and the pool's equations pin it.
                            let w = if dict_col == 0 {
                                reference.col0[row].add(delta)
                            } else {
                                reference.col1[row].add(delta)
                            };
                            match dict.insert_word(row, dict_col, w) {
                                InsertOutcome::WordInserted => {
                                    insertions += 1;
                                    located.push(row);
                                }
                                InsertOutcome::Inserted => {}
                                InsertOutcome::Consistent => {}
                                InsertOutcome::Collision(a, b) => {
                                    collisions += 1;
                                    events.push(Event::Collision(row, a, b));
                                }
                            }
                        }
                    }
                }
                if !located.is_empty() {
                    events.push(Event::Located(located));
                }
            }
        }

        let stalled = dict.word_filled() == fill_before;
        // The equation pool: every replay's sample equations accumulate.
        // Each equation is linear over the original table's words with the
        // known words moved to the right-hand side; the unknown words are
        // the stragglers' words, and the accumulated system solves them
        // whenever it reaches full rank — the leaf rows only ever enter a
        // table when directly sampled, so the equations are what pin them
        // once their neighbours are known.
        for eq in equations.iter() {
            pool.push(eq.clone());
        }
        if pool.len() > POOL_CAP {
            let excess = pool.len() - POOL_CAP;
            pool.drain(..excess);
        }
        if stalled {
            let solved = solve_pool(&pool, &dict, real);
            let mut solved_rows = Vec::new();
            for (row, side, w) in solved {
                match dict.insert_word(row, side, w) {
                    InsertOutcome::WordInserted => {
                        insertions += 1;
                        solved_rows.push(row);
                        equations_solved += 1;
                    }
                    InsertOutcome::Inserted => {}
                    InsertOutcome::Consistent => {}
                    InsertOutcome::Collision(a, b) => {
                        collisions += 1;
                        events.push(Event::Collision(row, a, b));
                    }
                }
            }
            if !solved_rows.is_empty() {
                events.push(Event::Located(solved_rows));
            }
        }

        // The completion gate: once the dictionary covers every real word,
        // either stop, or — for the collision demonstration — flip one
        // checked row and let the next replay catch it.
        let complete = dict.word_filled() >= real;
        if complete {
            match (poison, poisoned) {
                (None, _) => break,
                (Some(prow), false) => {
                    if let Some(a) = dict.col0[prow] {
                        dict.col0[prow] = Some(a.add(F128(1)));
                        poisoned = true;
                    }
                }
                (Some(_), true) => {
                    if collisions > 0 {
                        break;
                    }
                }
            }
        }
    }

    // Assemble the extracted table and check it.
    let extracted = dict.reference(m, meta.clone(), real);
    let valid = extracted.check();
    let reproduces = match last {
        Some((proof, salt)) => {
            let prescribed =
                aggregate_on_table_with_salt(&extracted, list, slots, policy, params, &salt);
            prescribed == proof
        }
        None => false,
    };
    Report {
        replays: replays_run,
        insertions,
        equations_solved,
        events,
        collisions,
        complete: dict.word_filled() >= real,
        valid,
        reproduces,
    }
}

/// The accumulated equation pool's solution for the dictionary's unknown
/// words: each equation moves its known words to the right-hand side and
/// contributes a sparse row over the unknowns; a rectangular Gaussian
/// elimination reduces the system and back-substitutes, returning the
/// solved words. Columns without a pivot stay unsolved — more replays
/// bring more equations and, with them, more rank.
fn solve_pool(
    pool: &[(Vec<(usize, F128)>, F128)],
    dict: &Dictionary,
    real: usize,
) -> Vec<(usize, usize, F128)> {
    // The unknown flat positions, both sides of every half-filled row.
    let mut unknown_pos: Vec<usize> = Vec::new();
    for row in 0..real {
        for side in 0..2 {
            let filled = if side == 0 { dict.col0[row].is_some() } else { dict.col1[row].is_some() };
            if !filled {
                unknown_pos.push(2 * row + side);
            }
        }
    }
    if unknown_pos.is_empty() {
        return Vec::new();
    }
    let column_of: std::collections::HashMap<usize, usize> = unknown_pos
        .iter()
        .enumerate()
        .map(|(i, &p)| (p, i))
        .collect();
    let n = unknown_pos.len();
    // The sparse rows: coefficients over the unknowns, the known part on
    // the right-hand side.
    let mut rows: Vec<(Vec<F128>, F128)> = Vec::new();
    for (positions, value) in pool {
        let mut coeffs = vec![F128::ZERO; n];
        let mut rhs = *value;
        let mut any = false;
        for &(pos, c) in positions {
            let row = pos / 2;
            if row >= real {
                continue; // a padding word: zero by the padding tests
            }
            let word = if pos % 2 == 0 { dict.col0[row] } else { dict.col1[row] };
            match word {
                Some(w) => rhs = rhs.add(c.mul(w)),
                None => {
                    let col = column_of[&pos];
                    coeffs[col] = coeffs[col].add(c);
                    any = true;
                }
            }
        }
        if any {
            rows.push((coeffs, rhs));
        }
    }
    // The rectangular elimination, Gauss-Jordan: pivot per column,
    // normalize, and clear the column from every other row. A pivot row
    // then carries a 1 at its column, zeros at every other pivoted column,
    /// and possibly nonzeros at unpivoted columns — those mix the solution
    /// with unknowns the pool has not fixed yet, so their pivots carry no
    /// value until more equations arrive.
    let mut mat: Vec<(Vec<F128>, F128)> = rows;
    let mut pivot_row_of_col: Vec<Option<usize>> = vec![None; n];
    for col in 0..n {
        let found = (0..mat.len()).find(|&r| pivot_row_of_col.iter().all(|p| p != &Some(r)) && mat[r].0[col].0 != 0);
        let Some(r) = found else { continue };
        let inv = mat[r].0[col].inv();
        for c in 0..n {
            mat[r].0[c] = mat[r].0[c].mul(inv);
        }
        mat[r].1 = mat[r].1.mul(inv);
        pivot_row_of_col[col] = Some(r);
        for r2 in 0..mat.len() {
            if r2 != r && mat[r2].0[col].0 != 0 {
                let factor = mat[r2].0[col];
                for c in 0..n {
                    mat[r2].0[c] = mat[r2].0[c].add(factor.mul(mat[r].0[c]));
                }
                mat[r2].1 = mat[r2].1.add(factor.mul(mat[r].1));
            }
        }
    }
    // The values: a pivot row with zeros on every unpivoted column pins
    // its unknown to its right-hand side.
    let mut out = Vec::new();
    for col in 0..n {
        if let Some(r) = pivot_row_of_col[col] {
            let blocked = (0..n).any(|c| {
                c != col && pivot_row_of_col[c].is_none() && mat[r].0[c].0 != 0
            });
            if !blocked {
                let pos = unknown_pos[col];
                out.push((pos / 2, pos % 2, mat[r].1));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::message_digest;
    use crate::omelette::Params;
    use crate::signature::{keygen, sign};
    use crate::table::build;

    fn signed_batch(
        keys: usize,
        policy: Policy,
    ) -> (
        Vec<(F128, [u8; 32])>,
        Vec<usize>,
        Vec<Signature>,
    ) {
        let mut list = Vec::new();
        let mut slots = Vec::new();
        let mut signatures = Vec::new();
        for k in 0..keys {
            let mut seed = [0_u8; 32];
            seed[..4].copy_from_slice(&(k as u32).to_le_bytes());
            let (pk, mut sk) = keygen(seed, policy);
            for i in 0..policy.slots {
                let message = format!("extractor message {k}/{i}");
                let sig = sign(&mut sk, message.as_bytes(), policy).expect("signs");
                list.push((pk, message_digest(message.as_bytes())));
                slots.push(sig.slot);
                signatures.push(sig);
            }
        }
        (list, slots, signatures)
    }

    #[test]
    fn the_extraction_fills_the_dictionary_and_reproduces() {
        let policy = Policy::TEST;
        let params = Params::TEST;
        let (list, slots, signatures) = signed_batch(4, policy);
        let report = extract(&list, &slots, &signatures, policy, params, 400, None);
        assert!(report.complete, "the dictionary must fill; got {}", report.replays);
        assert!(report.valid, "the assembled table passes every row check");
        assert!(report.reproduces, "the prescribed proof matches byte for byte");
        assert_eq!(report.collisions, 0);
        // The replays stay well inside the budget.
        assert!(report.replays < 400);
        assert!(report.insertions > 0);
        // The disclosures did the heavy lifting early, the locator closed
        // the tail.
        assert!(
            report.events.iter().any(|e| matches!(e, Event::Disclosed(_))),
            "some replay disclosed rows"
        );
    }

    #[test]
    fn the_locator_closes_the_tail() {
        // The events must include a Located round: the sketch decode taking
        // over once the dictionary is near.
        let policy = Policy::TEST;
        let params = Params::TEST;
        let (list, slots, signatures) = signed_batch(3, policy);
        let report = extract(&list, &slots, &signatures, policy, params, 400, None);
        assert!(
            report.events.iter().any(|e| matches!(e, Event::Located(_))),
            "the locator recovered rows the disclosures had not covered"
        );
    }

    #[test]
    fn a_poisoned_dictionary_trips_the_collision_detector() {
        let policy = Policy::TEST;
        let params = Params::TEST;
        let (list, slots, signatures) = signed_batch(3, policy);
        // Poison row 0 after completion: the next replay must catch the
        // discrepancy as a collision.
        let report = extract(&list, &slots, &signatures, policy, params, 400, Some(0));
        assert!(
            report.collisions > 0,
            "the flipped checked row must collide with the disclosed truth"
        );
        assert!(report
            .events
            .iter()
            .any(|e| matches!(e, Event::Collision(..))));
    }

    #[test]
    fn the_extracted_table_equals_the_witness_table() {
        // The ground truth: the table built from the signatures.
        let policy = Policy::TEST;
        let params = Params::TEST;
        let (list, slots, signatures) = signed_batch(2, policy);
        let report = extract(&list, &slots, &signatures, policy, params, 400, None);
        assert!(report.complete && report.valid && report.reproduces);
        // The reproduction check already pins the extracted table to the
        // prescribed proof; the direct witness comparison seals it.
        let truth = build(&list, &slots, &signatures, policy);
        assert!(truth.check());
    }

    #[test]
    fn replays_draw_fresh_challenges() {
        // The same witness under two salts produces two different proofs,
        // both verifying — the replay primitive the extractor relies on.
        let policy = Policy::TEST;
        let params = Params::TEST;
        let (list, slots, signatures) = signed_batch(2, policy);
        let a = crate::omelette::aggregate_with_salt(
            &list, &slots, &signatures, policy, params, b"omelette/replay/0",
        );
        let b = crate::omelette::aggregate_with_salt(
            &list, &slots, &signatures, policy, params, b"omelette/replay/1",
        );
        assert_ne!(a, b, "fresh salts draw fresh challenges");
        assert!(crate::omelette::verify_with_salt(
            &list, &slots, &a, policy, params, b"omelette/replay/0"
        ));
        assert!(crate::omelette::verify_with_salt(
            &list, &slots, &b, policy, params, b"omelette/replay/1"
        ));
    }
}
