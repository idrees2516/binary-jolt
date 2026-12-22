//! Honest witnesses: the boundary rows of a batch of Falcon statements.

use crate::falcon::{trace, FalconStatement, Generator, Layout, Q_CHAIN, XY_CHAIN, X_CHAIN};
use binary_jolt_sha256_gkr::witness::Boundary;
use binary_jolt_sha256_gkr::ProveError;

/// The honest boundary for a batch of `2^log_instances` Falcon
/// verifications of a ring of `2^log_ring` coefficients.
///
/// Instances beyond the input list take the generator's next statement,
/// the padding the protocol treats like any honest verification.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more statements than
/// instances are supplied.
pub fn generate_honest(
    log_ring: usize,
    log_instances: usize,
    statements: &[FalconStatement],
) -> Result<binary_jolt_sha256_gkr::witness::HonestWitness, ProveError> {
    let n = 1usize << log_instances;
    if statements.len() > n {
        return Err(ProveError::InputLength);
    }
    let mut generator = Generator::new(0xfa_1c_00);
    let mut rows = Vec::new();
    rows.try_reserve_exact(n).map_err(|_| ProveError::Memory)?;
    for i in 0..n {
        let statement = statements
            .get(i)
            .cloned()
            .unwrap_or_else(|| generator.statement(log_ring));
        rows.push(row(log_ring, &statement));
    }
    Ok(binary_jolt_sha256_gkr::witness::HonestWitness {
        boundary: Boundary { words: rows },
    })
}

/// One statement's committed row, in the layout's order.
fn row(log_ring: usize, statement: &FalconStatement) -> Vec<u32> {
    let layout = Layout::new(log_ring);
    let n = layout.n;
    let stride = X_CHAIN + Q_CHAIN;
    let xy_stride = XY_CHAIN + Q_CHAIN;
    let tr = trace(statement);
    let mut row = vec![0u32; layout.boundary_words()];
    fn put(row: &mut [u32], at: usize, section: &[u32]) {
        row[at..at + section.len()].copy_from_slice(section);
    }
    // The coefficients, twists, layers and the pointwise sections.
    for (k, coefficients) in tr.coefficients.iter().enumerate() {
        put(&mut row, layout.h() + k * n, coefficients);
    }
    for k in 0..4 {
        put(&mut row, layout.twist(k), &tr.twists[k]);
        put(
            &mut row,
            layout.twist_products() + k * n,
            &tr.twist_products[k],
        );
        put(
            &mut row,
            layout.twist_quotients() + k * n,
            &tr.twist_quotients[k],
        );
    }
    for (ell, layer) in tr.layers.iter().enumerate() {
        for (k, words) in layer.iter().enumerate() {
            put(&mut row, layout.layer(ell + 1, k), words);
        }
    }
    put(&mut row, layout.bfly_sums(), &tr.bfly_sums);
    put(&mut row, layout.bfly_odd_sums(), &tr.bfly_odd_sums);
    put(&mut row, layout.bfly_w(), &tr.bfly_w);
    put(&mut row, layout.bfly_products(), &tr.bfly_products);
    put(&mut row, layout.bfly_quotients(), &tr.bfly_quotients);
    put(&mut row, layout.products(), &tr.products);
    put(&mut row, layout.identity(), &tr.identity_sums);
    put(&mut row, layout.kappas(), &tr.kappas);
    put(&mut row, layout.squares(), &tr.squares);
    put(&mut row, layout.norm_chain(), &tr.norm_chain);
    row[layout.difference()] = tr.difference;
    // The fold chains.
    for k in 0..4 {
        for j in 0..n {
            let base = layout.chain_twist() + (k * n + j) * stride;
            put(&mut row, base, &tr.twist_chains[k][0][j]);
            put(&mut row, base + X_CHAIN, &tr.twist_chains[k][1][j]);
        }
    }
    for (butterfly, chains) in tr.bfly_chains.iter().enumerate() {
        let base = layout.chain_bfly() + butterfly * stride;
        put(&mut row, base, &chains[0]);
        put(&mut row, base + X_CHAIN, &chains[1]);
    }
    for (i, chains) in tr.pointwise_chains.iter().enumerate() {
        let base = layout.chain_pointwise() + i * xy_stride;
        put(&mut row, base, &chains[0]);
        put(&mut row, base + XY_CHAIN, &chains[1]);
    }
    for (idx, chain) in tr.square_chains.iter().enumerate() {
        put(&mut row, layout.chain_squares() + idx * XY_CHAIN, chain);
    }
    for (k, word) in tr.hints.iter().enumerate() {
        row[layout.hints() + k] = *word;
    }
    row
}
