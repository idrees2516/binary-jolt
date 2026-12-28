//! The Omelette lane: hash-based aggregate signatures without polynomial
//! commitments (IACR ePrint 2026/1102). The crate carries the batch argument
//! for computationally unique witnesses — the power-sum sketch, the circuit
//! reduction to one linear claim, the column and row contractions, the
//! terminal sample and the recursion — over `F2^128`, with the field
//! multiply on the carry-less kernel and every fast path differential-tested
//! against its scalar reference.

pub mod extractor;
pub mod field;
pub mod hash;
pub mod moment;
pub mod omelette;
pub mod schedule;
pub mod signature;
pub mod sumcheck;
pub mod table;
