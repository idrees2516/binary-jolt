//! Straight-line CUDA codegen for the Phase P2 batch engine summands and Gruen
//! message reconstruction.
//!
//! Generates device-only `__device__ __forceinline__` recipes into
//! `$OUT_DIR/engine_summands.cuh` without host `#ifdef __CUDACC__` guards.

use std::cell::RefCell;
use std::error::Error;
use std::fmt::{Error as FmtError, Write};
use std::fs;
use std::path::Path;

use crate::round_recipe::{Additive, Arithmetic, Constants};

#[derive(Clone, Copy)]
struct Value(usize);

struct Instruction {
    expression: String,
    arguments: Vec<Value>,
}

struct Emitter(RefCell<Vec<Instruction>>);

impl Emitter {
    fn input(&self, expression: &str) -> Value {
        let mut values = self.0.borrow_mut();
        let value = Value(values.len());
        values.push(Instruction {
            expression: expression.to_owned(),
            arguments: Vec::new(),
        });
        value
    }

    fn call(&self, operation: &str, arguments: &[Value]) -> Value {
        let names = arguments
            .iter()
            .map(|value| format!("t{}", value.0))
            .collect::<Vec<_>>()
            .join(", ");
        let mut values = self.0.borrow_mut();
        let value = Value(values.len());
        values.push(Instruction {
            expression: format!("ops.{operation}({names})"),
            arguments: arguments.to_vec(),
        });
        value
    }

    fn function(
        name: &str,
        inputs: &[(&str, usize)],
        expression: impl FnOnce(&Self, &[Vec<Value>]) -> Vec<Value>,
    ) -> Result<String, FmtError> {
        let emitter = Self(RefCell::new(Vec::new()));
        let values = inputs
            .iter()
            .map(|(param, length)| {
                (0..*length)
                    .map(|i| emitter.input(&format!("{param}[{i}]")))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let outputs = expression(&emitter, &values);
        let parameters = inputs
            .iter()
            .map(|(param, _)| format!("const typename Ops::Value* {param}"))
            .collect::<Vec<_>>()
            .join(", ");
        let mut text = format!(
            "template <class Ops>\n\
             __device__ __forceinline__ void {name}(const Ops& ops, {parameters}, typename Ops::Value* out) {{\n"
        );
        let instructions = emitter.0.borrow();
        let mut used = vec![false; instructions.len()];
        let mut pending = outputs.clone();
        while let Some(value) = pending.pop() {
            if !used[value.0] {
                used[value.0] = true;
                pending.extend_from_slice(&instructions[value.0].arguments);
            }
        }
        for (i, instruction) in instructions.iter().enumerate().filter(|(i, _)| used[*i]) {
            writeln!(text, "  const auto t{i} = {};", instruction.expression)?;
        }
        for (i, value) in outputs.into_iter().enumerate() {
            writeln!(text, "  out[{i}] = t{};", value.0)?;
        }
        text.push_str("}\n");
        Ok(text)
    }
}

impl Additive for Emitter {
    type Value = Value;

    fn add(&self, left: Value, right: Value) -> Value {
        self.call("add", &[left, right])
    }

    fn sub(&self, left: Value, right: Value) -> Value {
        // Binary field subtraction equals addition.
        self.call("add", &[left, right])
    }
}

impl Constants for Emitter {
    fn one(&self) -> Value {
        self.call("one", &[])
    }
}

impl Arithmetic for Emitter {
    fn mul(&self, left: Value, right: Value) -> Value {
        self.call("mul", &[left, right])
    }
}

/// `[q(0), leading]` of the Spartan outer relation `A(X) * B(X) + C(X)` without `q(1)`.
fn spartan_outer_moments<O: Arithmetic>(
    ops: &O,
    a: [O::Value; 2],
    b: [O::Value; 2],
    c: [O::Value; 2],
) -> [O::Value; 2] {
    let q0 = ops.add(ops.mul(a[0], b[0]), c[0]);
    let da = ops.add(a[0], a[1]);
    let db = ops.add(b[0], b[1]);
    let lead = ops.mul(da, db);
    [q0, lead]
}

/// `[q(0), leading, q(1)]` of `A(X) * B(X) + C(X)` for the singular `tau == 0` round.
fn spartan_outer_moments_at_one<O: Arithmetic>(
    ops: &O,
    a: [O::Value; 2],
    b: [O::Value; 2],
    c: [O::Value; 2],
) -> [O::Value; 3] {
    let [q0, lead] = spartan_outer_moments(ops, a, b, c);
    let q1 = ops.add(ops.mul(a[1], b[1]), c[1]);
    [q0, lead, q1]
}

/// `[q(0), leading]` of a bilinear product `X(X) * Y(X)` without `q(1)`.
fn pair_quad_moments<O: Arithmetic>(
    ops: &O,
    left: [O::Value; 2],
    right: [O::Value; 2],
) -> [O::Value; 2] {
    let q0 = ops.mul(left[0], right[0]);
    let dx = ops.add(left[0], left[1]);
    let dy = ops.add(right[0], right[1]);
    let lead = ops.mul(dx, dy);
    [q0, lead]
}

/// `[q(0), leading, q(1)]` of `X(X) * Y(X)` for the singular `tau == 0` round.
fn pair_quad_moments_at_one<O: Arithmetic>(
    ops: &O,
    left: [O::Value; 2],
    right: [O::Value; 2],
) -> [O::Value; 3] {
    let [q0, lead] = pair_quad_moments(ops, left, right);
    let q1 = ops.mul(left[1], right[1]);
    [q0, lead, q1]
}

/// Recovers `q(1) = (claim + l0 * q0) * inv_l1` from the running unscaled claim.
fn gruen_recover_q1<O: Arithmetic>(
    ops: &O,
    claim: O::Value,
    l0: O::Value,
    q0: O::Value,
    inv_l1: O::Value,
) -> O::Value {
    let numer = ops.add(claim, ops.mul(l0, q0));
    ops.mul(numer, inv_l1)
}

/// Unscaled monomials `[p0, p1, p2, p3]` of `l(X) * q(X)` where
/// `l(X) = s * (1 + tau) + s * X` and `q(X) = q0 + (q0 + q1 + a) X + a X^2`.
fn gruen_cubic_unscaled<O: Arithmetic + Constants>(
    ops: &O,
    moments: [O::Value; 3],
    scalar: O::Value,
    tau: O::Value,
) -> [O::Value; 4] {
    let [q0, a, q1] = moments;
    let one = ops.one();
    let one_plus_tau = ops.add(one, tau);
    let l0 = ops.mul(scalar, one_plus_tau);
    let b = ops.add(ops.add(q0, q1), a);
    let p0 = ops.mul(l0, q0);
    let p1 = ops.add(ops.mul(l0, b), ops.mul(scalar, q0));
    let p2 = ops.add(ops.mul(l0, a), ops.mul(scalar, b));
    let p3 = ops.mul(scalar, a);
    [p0, p1, p2, p3]
}

/// Prefix-equality padding weight `weight * (1 + challenge)` in characteristic 2.
fn batch_pad_weight<O: Arithmetic + Constants>(ops: &O, weight: O::Value, r: O::Value) -> O::Value {
    ops.mul(weight, ops.add(ops.one(), r))
}

fn header() -> Result<String, Box<dyn Error>> {
    let mut text = String::from(
        "// Generated from the Phase P2 shared recipes by build/engine_codegen.rs.\n\
         #pragma once\n\
         namespace bje_recipe {\n",
    );
    text.push_str(&Emitter::function(
        "spartan_outer_moments",
        &[("a", 2), ("b", 2), ("c", 2)],
        |ops, v| {
            spartan_outer_moments(
                ops,
                [v[0][0], v[0][1]],
                [v[1][0], v[1][1]],
                [v[2][0], v[2][1]],
            )
            .to_vec()
        },
    )?);
    text.push_str(&Emitter::function(
        "spartan_outer_moments_at_one",
        &[("a", 2), ("b", 2), ("c", 2)],
        |ops, v| {
            spartan_outer_moments_at_one(
                ops,
                [v[0][0], v[0][1]],
                [v[1][0], v[1][1]],
                [v[2][0], v[2][1]],
            )
            .to_vec()
        },
    )?);
    text.push_str(&Emitter::function(
        "pair_quad_moments",
        &[("left", 2), ("right", 2)],
        |ops, v| pair_quad_moments(ops, [v[0][0], v[0][1]], [v[1][0], v[1][1]]).to_vec(),
    )?);
    text.push_str(&Emitter::function(
        "pair_quad_moments_at_one",
        &[("left", 2), ("right", 2)],
        |ops, v| pair_quad_moments_at_one(ops, [v[0][0], v[0][1]], [v[1][0], v[1][1]]).to_vec(),
    )?);
    text.push_str(&Emitter::function(
        "gruen_recover_q1",
        &[("claim", 1), ("l0", 1), ("q0", 1), ("inv_l1", 1)],
        |ops, v| vec![gruen_recover_q1(ops, v[0][0], v[1][0], v[2][0], v[3][0])],
    )?);
    text.push_str(&Emitter::function(
        "gruen_cubic_unscaled",
        &[("moments", 3), ("scalar", 1), ("tau", 1)],
        |ops, v| gruen_cubic_unscaled(ops, [v[0][0], v[0][1], v[0][2]], v[1][0], v[2][0]).to_vec(),
    )?);
    text.push_str(&Emitter::function(
        "batch_pad_weight",
        &[("weight", 1), ("r", 1)],
        |ops, v| vec![batch_pad_weight(ops, v[0][0], v[1][0])],
    )?);
    text.push_str("}  // namespace bje_recipe\n");
    Ok(text)
}

pub fn generate(out: &Path) -> Result<(), Box<dyn Error>> {
    fs::write(out.join("engine_summands.cuh"), header()?)?;
    Ok(())
}
