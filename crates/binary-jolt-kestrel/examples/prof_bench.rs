//! The optimization round's profiler: the per-stage breakdown of the commit.
use std::time::Instant;
use binary_jolt_kestrel::flat::{AjtaiParams, AjtaiPublic, ColumnStream, ColumnSource};
use binary_jolt_kestrel::ring::RingElt;

struct Regen { rows: usize, columns: usize, states: Vec<u64>, next: usize }
impl ColumnStream for Regen {
    fn next_column(&mut self) -> Option<Vec<RingElt>> {
        if self.next >= self.columns { return None; }
        let col = self.column_at(self.next); self.next += 1; Some(col)
    }
}
impl ColumnSource for Regen {
    fn column_at(&self, j: usize) -> Vec<RingElt> {
        let mut state = self.states[j];
        (0..self.rows).map(|_| {
            let mut c = [0u64; 128];
            for coeff in c.iter_mut() {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                *coeff = (state >> 44) % 1024;
            }
            RingElt::from_coefficients(c)
        }).collect()
    }
}

fn main() {
    let rings = (1_usize << 20) / 128;
    let rows = (rings as f64).sqrt().round() as usize;
    let columns = rings / rows;
    let params = AjtaiParams { kappa: 5, rows, columns, seed: [0x6B; 32], witness_bound: 1024 };
    let t0 = Instant::now();
    let public = AjtaiPublic::new(&params);
    println!("new (bands, both regimes): {:.1} ms, primes {}", t0.elapsed().as_secs_f64()*1e3, public.prime_count());
    let col = {
        let mut state = 0x5EED_u64;
        (0..rows).map(|_| {
            let mut c = [0u64; 128];
            for coeff in c.iter_mut() {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                *coeff = (state >> 44) % 1024;
            }
            RingElt::from_coefficients(c)
        }).collect::<Vec<_>>()
    };
    let t = Instant::now();
    let _tj = public.commit_column(&col);
    println!("one commit_column: {:.3} ms", t.elapsed().as_secs_f64()*1e3);
    let witness = Regen { rows, columns, states: {
        let mut s = 0x5EED_C0DE_1234_5678_u64; (0..columns).map(|_| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); s
        }).collect()
    }, next: 0 };
    let threads = std::thread::available_parallelism().map(|c| c.get()).unwrap_or(1);
    let t = Instant::now();
    let _commitment = public.commit_from_source(&witness, threads);
    println!("threaded commit ({} threads): {:.1} ms", threads, t.elapsed().as_secs_f64()*1e3);
    let t = Instant::now();
    let mut witness2 = Regen { rows, columns, states: witness.states.clone(), next: 0 };
    let _c2 = public.commit(&mut witness2);
    println!("streaming commit (1 thread): {:.1} ms", t.elapsed().as_secs_f64()*1e3);
}
