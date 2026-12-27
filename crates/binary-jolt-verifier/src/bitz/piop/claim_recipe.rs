//! Scalar operations for one catalogue slice's contribution to a bit rectangle.

pub fn weight<T>(coefficient: T, lambda: T, mul: impl FnOnce(T, T) -> T) -> T {
    mul(lambda, coefficient)
}

pub fn double<T: Copy>(coefficient: T, add: impl FnOnce(T, T) -> T) -> T {
    add(coefficient, coefficient)
}

/// `sum + eta (ab - c)` for the slot's product `ab = a b`, with no `eta` in slot 0.
pub fn residual<T, S>(
    sum: T,
    [ab, c]: [T; 2],
    eta: Option<S>,
    mul: impl FnOnce(S, T) -> T,
    sub: impl FnOnce(T, T) -> T,
    add: impl FnOnce(T, T) -> T,
) -> T {
    let delta = sub(ab, c);
    add(
        sum,
        match eta {
            Some(e) => mul(e, delta),
            None => delta,
        },
    )
}

pub fn accumulate<T, S>(
    sum: T,
    lambda: S,
    claim: T,
    mul: impl FnOnce(S, T) -> T,
    add: impl FnOnce(T, T) -> T,
) -> T {
    add(sum, mul(lambda, claim))
}

pub fn correct<T, S>(
    sum: T,
    constant: S,
    mass: Option<S>,
    mul: impl FnOnce(S, S) -> S,
    sub: impl FnOnce(T, S) -> T,
) -> T {
    sub(
        sum,
        match mass {
            Some(m) => mul(constant, m),
            None => constant,
        },
    )
}
