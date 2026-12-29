@doc.module("Natural-number inequalities, bounds on finite sums, and selection at or below the average.")

import finite;
import monoid;

infixr:30 ">>" = Id.compose;

open static zero = finite.zero;
open static next = finite.next;

## The proposition that the natural-number comparison `a <= b` returns true.
pub open fn at_most(a: Nat, b: Nat) -> Type { (a <= b) ~= true }

fn impossible[A: Type@<0>](p: false ~= true) -> A {
    Id.transport[Bool, false, true](x => if x { A } else { Unit }, p, ())
}

## Every natural number is at most itself.
pub fn reflexive(n: Nat) -> at_most(n, n) { Nat.induct(k => at_most(k, k), refl(true), (_, ih) => ih, n) }

## Combines bounds through a common middle value `b` to prove that `a` is at most `c`.
pub fn trans(a: Nat, b: Nat, c: Nat, ab: at_most(a, b), bc: at_most(b, c)) -> at_most(a, c) {
    match a {
        Nat.Zero {} => refl(true),
        Nat.Succ { previous: let x } => match b {
            Nat.Zero {} => impossible(ab),
            Nat.Succ { previous: let y } => match c {
                Nat.Zero {} => impossible(bc),
                Nat.Succ { previous: let z } => trans(x, y, z, ab, bc)
            }
        }
    }
}

## Weakens an upper bound by increasing it by one.
pub fn grow(a: Nat, b: Nat, ab: at_most(a, b)) -> at_most(a, next(b)) {
    match a {
        Nat.Zero {} => refl(true),
        Nat.Succ { previous: let x } => match b {
            Nat.Zero {} => impossible(ab),
            Nat.Succ { previous: let y } => grow(x, y, ab)
        }
    }
}

## Adds two natural-number inequalities term by term.
pub fn add_bound(a: Nat, b: Nat, c: Nat, d: Nat,
    ab: at_most(a, b), cd: at_most(c, d)
) -> at_most(a + c, b + d) {
    match d {
        Nat.Zero {} => match c { Nat.Zero {} => ab, Nat.Succ { ... } => impossible(cd) },
        Nat.Succ { previous: let y } => match c {
            Nat.Zero {} => grow(a, b + y, add_bound(a, b, zero, y, ab, refl(true))),
            Nat.Succ { previous: let x } => add_bound(a, b, x, y, ab, cd)
        }
    }
}

## Lifts a pointwise bound on weights to a bound on their sums over the same list.
pub fn sum_bound[A: Type@<0>](
    xs: List[A], f: A -> Nat, g: A -> Nat, bound: (i: A) -> at_most(f(i), g(i))
) -> at_most(finite.sum(xs, f), finite.sum(xs, g)) {
    List.induct[A](ys => at_most(finite.sum(ys, f), finite.sum(ys, g)), refl(true),
        (i, tail, ih) => add_bound(finite.sum(tail, f), finite.sum(tail, g), f(i), g(i), ih, bound(i)), xs)
}

fn step(n: Nat, k: Nat, yes: Bool) -> (
    n * (if yes { next(k) } else { k }) ~= n * k + (if yes { n } else { zero })
) {
    match yes { Bool.True {} => refl(n * k + n), Bool.False {} => refl(n * k) }
}

## Giving each match weight `n` and each miss weight zero yields `n` times the number of matches.
pub fn weigh[A: Type@<0>](
    xs: List[A], p: A -> Bool, n: Nat
) -> (n * finite.count(xs, p) ~= finite.sum(xs, i => if p(i) { n } else { zero })) {
    let f = (i: A) => if p(i) { n } else { zero };
    List.induct[A](ys => n * finite.count(ys, p) ~= finite.sum(ys, f), refl(zero),
        (i, tail, ih) => step(n, finite.count(tail, p), p(i)) >> Id.map(x => x + f(i), ih), xs)
}

## Adding zero on the left preserves a natural number.
pub fn zero_left(n: Nat) -> (zero + n ~= n) {
    Nat.induct(k => zero + k ~= k, refl(zero), (_, ih) => Id.map(next, ih), n)
}

fn single(n: Nat, m: Nat, lit: Bool, only: (lit ~= true) -> (n ~= m)) -> at_most(if lit { n } else { zero }, m) {
    match lit {
        Bool.False {} => refl(true),
        Bool.True {} => Id.map(x => n <= x, Id.reverse(only(refl(true)))) >> reflexive(n)
    }
}

## Bounds `f(j)` by the whole sum if a test selects exactly one item and that item is `j`.
## No equality test between arbitrary indices is needed.
pub fn term_bound[A: Type@<0>](
    xs: List[A], f: A -> Nat, j: A, p: A -> Bool,
    once: finite.count(xs, p) ~= finite.one, only: (i: A) -> (p(i) ~= true) -> (i ~= j)
) -> at_most(f(j), finite.sum(xs, f)) {
    let n = f(j);
    let g = (i: A) => if p(i) { n } else { zero };
    let alone = Id.reverse(zero_left(n)) >> Id.map(k => n * k, Id.reverse(once)) >> weigh(xs, p, n);
    Id.map(x => x <= finite.sum(xs, f), alone) >>
        sum_bound(xs, g, f, i => single(n, f(i), p(i), h => Id.map(f, Id.reverse(only(i)(h)))))
}

## A natural number bounded above by zero is zero.
pub fn below_zero(n: Nat, h: at_most(n, zero)) -> (n ~= zero) {
    match n { Nat.Zero {} => refl(zero), Nat.Succ { ... } => impossible(h) }
}

## Two opposite bounds on natural numbers give equality.
pub fn antisymm(a: Nat, b: Nat, forward: at_most(a, b), backward: at_most(b, a)) -> (a ~= b) {
    match a {
        Nat.Zero {} => Id.reverse(below_zero(b, backward)),
        Nat.Succ { previous: let x } => match b {
            Nat.Zero {} => impossible(forward),
            Nat.Succ { previous: let y } => Id.map(next, antisymm(x, y, forward, backward))
        }
    }
}

## Tests whether a natural number is zero.
pub open fn is_zero(n: Nat) -> Bool { n <= zero }

## Moves the successor from the left summand to the whole sum.
pub fn next_left(a: Nat, b: Nat) -> (next(a) + b ~= next(a + b)) {
    Nat.induct(k => next(a) + k ~= next(a + k), refl(next(a)), (_, ih) => Id.map(next, ih), b)
}

fn flip(a: Nat, b: Nat, no: (a <= b) ~= false) -> at_most(b, a) {
    match b {
        Nat.Zero {} => refl(true),
        Nat.Succ { previous: let y } => match a {
            Nat.Zero {} => impossible(Id.reverse(no)),
            Nat.Succ { previous: let x } => flip(x, y, no)
        }
    }
}

## Preserves a bound by multiplying both sides on the right by `n`.
pub fn scale(n: Nat, a: Nat, b: Nat, h: at_most(a, b)) -> at_most(a * n, b * n) {
    Nat.induct(k => at_most(a * k, b * k), refl(true),
        (k, ih) => add_bound(a * k, b * k, a, b, ih, h), n)
}

## A selected item with a division-free average bound and a membership witness for nonempty lists.
pub type Choice[A: Type@<0>, xs: List[A], f: A -> Nat] {
    ## The chosen entry, or a fallback when the list is empty.
    pub field item: A;
    ## The chosen weight times the list length is at most the sum of all weights.
    pub erased field bound: at_most(f(item) * finite.size(xs), finite.sum(xs, f));
    ## Locates the chosen item in the list given a proof that its length is nonzero.
    pub erased field listed: (is_zero(finite.size(xs)) ~= false) -> finite.Member[A, xs, item];
}

fn choose[A: Type@<0>](
    i: A, tail: List[A], f: A -> Nat, rest: Choice[A, tail, f],
    nonempty: is_zero(finite.size(tail)) ~= false, take: Bool, decision: (f(i) <= f(rest.item)) ~= take
) -> Choice[A, List[A].Item { value: i, rest: tail }, f] {
    let xs = List[A].Item { value: i, rest: tail };
    let n = finite.size(tail);
    let s = finite.sum(tail, f);
    let r = f(rest.item);
    match take {
        Bool.True {} => Choice[A, xs, f] {
            item: i,
            listed: _ => finite.here(i, tail),
            bound: add_bound(f(i) * n, s, f(i), f(i),
                trans(f(i) * n, r * n, s, scale(n, f(i), r, decision), rest.bound), reflexive(f(i)))
        },
        Bool.False {} => Choice[A, xs, f] {
            item: rest.item,
            listed: _ => finite.later(i, rest.listed(nonempty)),
            bound: add_bound(r * n, s, r, f(i), rest.bound, flip(f(i), r, decision))
        }
    }
}

fn prepend[A: Type@<0>](
    i: A, tail: List[A], f: A -> Nat, rest: Choice[A, tail, f]
) -> Choice[A, List[A].Item { value: i, rest: tail }, f] {
    match tail {
        List.Empty {} => Choice[A, [i], f] {
            item: i, listed: _ => finite.here(i, []), bound: reflexive(zero + f(i))
        },
        List.Item { ... } => {
            let take = f(i) <= f(rest.item);
            choose(i, tail, f, rest, refl(false), take, refl(take))
        }
    }
}

## Selects a listed item whose weight is at most the average. Uses `fallback` only for an empty list.
pub fn below_average[A: Type@<0>](fallback: A, xs: List[A], f: A -> Nat) -> Choice[A, xs, f] {
    List.induct[A](ys => Choice[A, ys, f],
        Choice[A, [], f] { item: fallback, bound: refl(true), listed: h => impossible(Id.reverse(h)) },
        (i, tail, rest) => prepend(i, tail, f, rest), xs)
}

fn charge(n: Nat, kept: Nat, cost: Nat, w: Nat, ih: at_most(n, kept + cost)) -> at_most(
    next(n), (if is_zero(w) { next(kept) } else { kept }) + (cost + w)
) {
    match w {
        Nat.Zero {} => Id.map(x => next(n) <= x, next_left(kept, cost)) >> ih,
        Nat.Succ { previous: let k } => {
            let more = add_bound(cost, cost, zero, k, reflexive(cost), refl(true));
            trans(n, kept + cost, kept + (cost + k), ih, add_bound(kept, kept, cost, cost + k, reflexive(kept), more))
        }
    }
}

## The list length is at most the number of zero weights plus the sum of all weights.
## Each positive natural weight contributes at least one to the sum.
pub fn zero_budget[A: Type@<0>](xs: List[A], f: A -> Nat) -> at_most(
    finite.size(xs), finite.count(xs, i => is_zero(f(i))) + finite.sum(xs, f)
) {
    let keep = (i: A) => is_zero(f(i));
    List.induct[A](ys => at_most(finite.size(ys), finite.count(ys, keep) + finite.sum(ys, f)), refl(true),
        (i, tail, ih) => charge(finite.size(tail), finite.count(tail, keep), finite.sum(tail, f), f(i), ih), xs)
}

## Reassociates a sum of three natural numbers.
pub fn assoc(a: Nat, b: Nat, c: Nat) -> ((a + b) + c ~= a + (b + c)) {
    Nat.induct(k => (a + b) + k ~= a + (b + k), refl(a + b),
        (_, ih) => Id.map(next, ih), c)
}

## Exchanges the two summands in a natural-number sum.
pub fn swap(a: Nat, b: Nat) -> (a + b ~= b + a) {
    Nat.induct(k => a + k ~= k + a, Id.reverse(zero_left(a)),
        (k, ih) => Id.map(next, ih) >> Id.reverse(next_left(k, a)), b)
}

## Natural addition as a monoid with identity zero. Its commutativity proof is `swap`.
pub open static addition = monoid.Monoid[Nat] {
    unit: zero, join: Nat.plus, left: zero_left, right: x => refl(x), assoc: assoc
};

## Exchanges the middle summands to turn `(a + b) + (c + d)` into `(a + c) + (b + d)`.
pub fn regroup(a: Nat, b: Nat, c: Nat, d: Nat) -> ((a + b) + (c + d) ~= (a + c) + (b + d)) {
    monoid.interchange(addition, swap, a, b, c, d)
}

## The sum of zero weights is zero, including on an empty list.
pub fn sum_zero[A: Type@<0>](xs: List[A]) -> (finite.sum(xs, _ => zero) ~= zero) {
    List.induct[A](ys => finite.sum(ys, _ => zero) ~= zero, refl(zero), (_, _, ih) => ih, xs)
}

## Adding two sums over a common list gives the sum of the pointwise additions.
pub fn sum_add[A: Type@<0>](
    xs: List[A], f: A -> Nat, g: A -> Nat
) -> (finite.sum(xs, f) + finite.sum(xs, g) ~= finite.sum(xs, x => f(x) + g(x))) {
    List.induct[A](ys => finite.sum(ys, f) + finite.sum(ys, g) ~= finite.sum(ys, x => f(x) + g(x)),
        refl(zero),
        (x, tail, ih) => regroup(finite.sum(tail, f), f(x), finite.sum(tail, g), g(x)) >>
            Id.map(n => n + (f(x) + g(x)), ih), xs)
}

## Distributes right multiplication by `n` over a sum of natural numbers.
pub fn distribute(a: Nat, b: Nat, n: Nat) -> ((a + b) * n ~= a * n + b * n) {
    Nat.induct(k => (a + b) * k ~= a * k + b * k, refl(zero),
        (k, ih) => Id.map(x => x + (a + b), ih) >> regroup(a * k, b * k, a, b), n)
}

fn test_below_average() -> Bool {
    let a = finite.one;
    let b = next(a);
    let xs = [b, a, b];
    let best = below_average(zero, xs, n => n);
    if best.item == a { best.item * finite.size(xs) <= finite.sum(xs, n => n) } else { false }
}

fn test_empty_average() -> Bool {
    below_average(finite.one, [], n => n).item == finite.one
}

fn test_singleton_average() -> Bool {
    below_average(zero, [finite.one], n => n).item == finite.one
}

fn test_zero_budget() -> Bool {
    let weights: List[Nat] = [zero, finite.one, zero, next(finite.one)];
    let kept = finite.count(weights, is_zero);
    if kept == next(finite.one) { finite.size(weights) <= kept + finite.sum(weights, n => n) } else { false }
}
