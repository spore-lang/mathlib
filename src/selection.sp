@doc.module("Ordered accumulation over a Boolean selection and recovery of a single coefficient.")

import finite;
import monoid;

infixr:30 ">>" = Id.compose;

## An operation with a right identity. Only `read_back` needs the right identity law;
## neither associativity nor commutativity is required.
pub type Scalars {
    ## The type of the coefficients and the accumulated result.
    pub field K: Type@<0>;
    ## The result when no entry is selected.
    pub field zero: K;
    ## Combines the current coefficient on the left with the result for the tail on the right.
    pub field add: (K, K) -> K;
    ## Combining a coefficient with `zero` on its right returns that coefficient.
    pub field right_zero: (x: K) -> (add(x, zero) ~= x);
}

## Keeps the operation, identity, and right identity law of a monoid for use with `mix`.
pub open fn from_monoid[A: Type@<0>](m: monoid.Monoid[A]) -> Scalars {
    Scalars { K: A, zero: m.unit, add: m.join, right_zero: m.right }
}

## Accumulates natural numbers by addition, starting at zero.
pub open static numbers = Scalars { K: Nat, zero: finite.zero, add: Nat.plus, right_zero: n => refl(n) };

## Combines `n` copies of `x`, associating to the right and ending in `k.zero`.
pub fn copies(k: Scalars, n: Nat, x: k.K) -> k.K {
    Nat.induct(_ => k.K, k.zero, (_, tail) => k.add(x, tail), n)
}

## Accumulates `v(x)` for each occurrence where `lit(x)` is true, preserving list order.
pub open fn mix[A: Type@<0>](
    xs: List[A], k: Scalars, v: A -> k.K, lit: A -> Bool
) -> k.K {
    List.induct[A](_ => k.K, k.zero, (x, _, tail) => if lit(x) { k.add(v(x), tail) } else { tail }, xs)
}

## Pointwise equal tests give the same accumulated value on the same list.
pub fn same_mix[A: Type@<0>](
    xs: List[A], k: Scalars, v: A -> k.K, f: A -> Bool, g: A -> Bool,
    equal: (x: A) -> (f(x) ~= g(x))
) -> (mix(xs, k, v, f) ~= mix(xs, k, v, g)) {
    List.induct[A](ys => mix(ys, k, v, f) ~= mix(ys, k, v, g), refl(k.zero),
        (x, tail, ih) =>
            Id.map(bit => if bit { k.add(v(x), mix(tail, k, v, f)) } else { mix(tail, k, v, f) }, equal(x)) >>
            Id.map(y => if g(x) { k.add(v(x), y) } else { y }, ih), xs)
}

fn count_step[A: Type@<0>](
    k: Scalars, v: A -> k.K, i: A, j: A, n: Nat, lit: Bool, only: (lit ~= true) -> (i ~= j)
) -> (
    (if lit { k.add(v(i), copies(k, n, v(j))) } else { copies(k, n, v(j)) }) ~=
        copies(k, if lit { finite.next(n) } else { n }, v(j))
) {
    match lit {
        Bool.False {} => refl(copies(k, n, v(j))),
        Bool.True {} => Id.map(x => k.add(v(x), copies(k, n, v(j))), only(refl(true)))
    }
}

## If only `j` can match, each match contributes one copy of `v(j)`.
## There may be no matches or several.
pub fn read_count[A: Type@<0>](
    xs: List[A], k: Scalars, v: A -> k.K, p: A -> Bool, j: A, only: (i: A) -> (p(i) ~= true) -> (i ~= j)
) -> (mix(xs, k, v, p) ~= copies(k, finite.count(xs, p), v(j))) {
    List.induct[A](ys => mix(ys, k, v, p) ~= copies(k, finite.count(ys, p), v(j)), refl(k.zero),
        (i, tail, ih) => Id.map(x => if p(i) { k.add(v(i), x) } else { x }, ih) >>
            count_step(k, v, i, j, finite.count(tail, p), p(i), only(i)), xs)
}

## Recovers `v(j)` when exactly one occurrence matches and every match identifies `j`.
pub fn read_back[A: Type@<0>](
    xs: List[A], k: Scalars, v: A -> k.K, p: A -> Bool, j: A,
    only: (i: A) -> (p(i) ~= true) -> (i ~= j), once: finite.count(xs, p) ~= finite.one
) -> (mix(xs, k, v, p) ~= v(j)) {
    read_count(xs, k, v, p, j, only) >>
        Id.map(n => copies(k, n, v(j)), once) >> k.right_zero(v(j))
}

fn test_repeated_selection() -> Bool {
    let xs = [true, false, true];
    let n = mix(xs, numbers, _ => finite.next(finite.one), x => x);
    Int.of_nat(n) == 4
}

fn test_empty_selection() -> Bool {
    mix(finite.bits.rows, numbers, _ => finite.one, _ => false) == finite.zero
}
