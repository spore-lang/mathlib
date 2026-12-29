@doc.module("Semirings with a multiplicative identity, their homomorphisms, and natural number casts.")

import finite;
import measure;
import monoid;
import power;

infixr:30 ">>" = Id.compose;

## A commutative additive monoid and a multiplicative monoid with distributivity and absorbing zero.
## Multiplication need not commute, and zero may equal one.
pub type Semiring[A: Type@<0>] {
    ## Addition, with zero as its identity.
    pub field add: monoid.Monoid[A];
    ## Finite sums may be reordered.
    pub field comm: monoid.Commutative(add);
    ## Multiplication, with one as its identity.
    pub field mul: monoid.Monoid[A];
    ## Zero on the left annihilates every factor.
    pub field zero_mul: (x: A) -> (mul.join(add.unit, x) ~= add.unit);
    ## Zero on the right annihilates every factor.
    pub field mul_zero: (x: A) -> (mul.join(x, add.unit) ~= add.unit);
    ## Left multiplication distributes over addition.
    pub field mul_add: (x: A, y: A, z: A) ->
        (mul.join(x, add.join(y, z)) ~= add.join(mul.join(x, y), mul.join(x, z)));
    ## Right multiplication distributes over addition.
    pub field add_mul: (x: A, y: A, z: A) ->
        (mul.join(add.join(x, y), z) ~= add.join(mul.join(x, z), mul.join(y, z)));
}

## When multiplication commutes, the two right multiplication laws suffice to build a semiring.
pub open fn from_commutative[A: Type@<0>](
    a: monoid.Monoid[A], plus: monoid.Commutative(a), m: monoid.Monoid[A], times: monoid.Commutative(m),
    zero: (x: A) -> (m.join(a.unit, x) ~= a.unit),
    distribute: (x: A, y: A, z: A) -> (m.join(a.join(x, y), z) ~= a.join(m.join(x, z), m.join(y, z)))
) -> Semiring[A] {
    Semiring[A] {
        add: a, comm: plus, mul: m, zero_mul: zero, mul_zero: x => times(x, a.unit) >> zero(x),
        add_mul: distribute,
        mul_add: (x, y, z) => times(x, a.join(y, z)) >> distribute(y, z, x) >>
            Id.map(t => a.join(t, m.join(z, x)), times(y, x)) >>
            Id.map(t => a.join(m.join(x, y), t), times(z, x))
    }
}

## Left multiplication by `x` as an additive homomorphism. Use `fold.map` to distribute over a sum.
pub open fn left[A: Type@<0>](s: Semiring[A], x: A) -> monoid.Hom[A, A, s.add, s.add] {
    monoid.Hom[A, A, s.add, s.add] {
        apply: y => s.mul.join(x, y), unit: s.mul_zero(x), join: (y, z) => s.mul_add(x, y, z)
    }
}

## Right multiplication by `x` as an additive homomorphism, with no need to commute factors.
pub open fn right[A: Type@<0>](s: Semiring[A], x: A) -> monoid.Hom[A, A, s.add, s.add] {
    monoid.Hom[A, A, s.add, s.add] {
        apply: y => s.mul.join(y, x), unit: s.zero_mul(x), join: (y, z) => s.add_mul(y, z, x)
    }
}

## Multiplying on the right by a Boolean indicator keeps the scalar on a hit and gives zero otherwise.
pub fn mul_indicator[R: Type@<0>](s: Semiring[R], a: R, hit: Bool) -> (
    s.mul.join(a, if hit { s.mul.unit } else { s.add.unit }) ~= (if hit { a } else { s.add.unit })
) {
    match hit { Bool.True {} => s.mul.right(a), Bool.False {} => s.mul_zero(a) }
}

## The sum of two copies of one. This may be zero, as in the two-element field.
pub open fn two[A: Type@<0>](s: Semiring[A]) -> A {
    s.add.join(s.mul.unit, s.mul.unit)
}

## Left multiplication by two doubles the input under addition.
pub fn two_mul[A: Type@<0>](s: Semiring[A], x: A) -> (s.mul.join(two(s), x) ~= s.add.join(x, x)) {
    s.add_mul(s.mul.unit, s.mul.unit, x) >>
        Id.map(t => s.add.join(t, t), s.mul.left(x))
}

## Expands the square of a sum as `x² + 2xy + y²`. Only the two summands need to commute.
pub fn square_add[A: Type@<0>](
    s: Semiring[A], x: A, y: A, swap: s.mul.join(x, y) ~= s.mul.join(y, x)
) -> (
    s.mul.join(s.add.join(x, y), s.add.join(x, y)) ~=
        s.add.join(s.add.join(s.mul.join(x, x), s.mul.join(s.mul.join(two(s), x), y)), s.mul.join(y, y))
) {
    let plus = s.add.join;
    let times = s.mul.join;
    let xx = times(x, x);
    let xy = times(x, y);
    let yy = times(y, y);
    let middle = Id.map(t => times(t, y), two_mul(s, x)) >> s.add_mul(x, x, y);
    let second = s.mul_add(y, x, y) >> Id.map(t => plus(t, yy), Id.reverse(swap));
    s.add_mul(x, y, plus(x, y)) >>
        Id.map(t => plus(t, times(y, plus(x, y))), s.mul_add(x, x, y)) >>
        Id.map(t => plus(plus(xx, xy), t), second) >>
        Id.reverse(s.add.assoc(plus(xx, xy), xy, yy)) >>
        Id.map(t => plus(t, yy), s.add.assoc(xx, xy, xy) >> Id.map(t => plus(xx, t), Id.reverse(middle)))
}

## A single map preserving both monoid structures, including both identities.
pub type Hom[A: Type@<0>, B: Type@<0>, s: Semiring[A], t: Semiring[B]] {
    ## Maps a scalar in the source to a scalar in the target.
    pub field apply: A -> B;
    ## Preserves the empty sum.
    pub field zero: apply(s.add.unit) ~= t.add.unit;
    ## Preserves addition.
    pub field add: (x: A, y: A) -> (apply(s.add.join(x, y)) ~= t.add.join(apply(x), apply(y)));
    ## Preserves the empty product.
    pub field one: apply(s.mul.unit) ~= t.mul.unit;
    ## Preserves multiplication in the original order.
    pub field mul: (x: A, y: A) -> (apply(s.mul.join(x, y)) ~= t.mul.join(apply(x), apply(y)));
}

## Restricts a semiring homomorphism to addition for use with finite sums.
pub open fn additive[A: Type@<0>, B: Type@<0>, s: Semiring[A], t: Semiring[B]](
    h: Hom[A, B, s, t]
) -> monoid.Hom[A, B, s.add, t.add] {
    monoid.Hom[A, B, s.add, t.add] { apply: h.apply, unit: h.zero, join: h.add }
}

## Restricts a semiring homomorphism to multiplication for use with powers and ordered products.
pub open fn multiplicative[A: Type@<0>, B: Type@<0>, s: Semiring[A], t: Semiring[B]](
    h: Hom[A, B, s, t]
) -> monoid.Hom[A, B, s.mul, t.mul] {
    monoid.Hom[A, B, s.mul, t.mul] { apply: h.apply, unit: h.one, join: h.mul }
}

## The identity homomorphism of a semiring.
pub fn identity[A: Type@<0>](s: Semiring[A]) -> Hom[A, A, s, s] {
    Hom[A, A, s, s] {
        apply: x => x, zero: refl(s.add.unit), add: (x, y) => refl(s.add.join(x, y)),
        one: refl(s.mul.unit), mul: (x, y) => refl(s.mul.join(x, y))
    }
}

## Composes semiring homomorphisms by applying `f` first and `g` second.
pub open fn compose[A: Type@<0>, B: Type@<0>, C: Type@<0>, r: Semiring[A], s: Semiring[B], t: Semiring[C]](
    g: Hom[B, C, s, t], f: Hom[A, B, r, s]
) -> Hom[A, C, r, t] {
    let sum = monoid.compose(additive(g), additive(f));
    let prod = monoid.compose(multiplicative(g), multiplicative(f));
    Hom[A, C, r, t] { apply: sum.apply, zero: sum.unit, add: sum.join, one: prod.unit, mul: prod.join }
}

fn zero_mul(n: Nat) -> (finite.zero * n ~= finite.zero) {
    Nat.induct(k => finite.zero * k ~= finite.zero, refl(finite.zero), (_, ih) => ih, n)
}

fn one_mul(n: Nat) -> (finite.one * n ~= n) {
    Nat.induct(k => finite.one * k ~= k, refl(finite.zero), (_, ih) => Id.map(finite.next, ih), n)
}

## Exchanging the factors of a natural number product preserves its value.
pub fn nat_comm(x: Nat, y: Nat) -> (x * y ~= y * x) {
    Nat.induct(k => x * k ~= k * x, Id.reverse(zero_mul(x)),
        (k, ih) => Id.map(t => t + x, ih) >> Id.map(t => k * x + t, Id.reverse(one_mul(x))) >>
            Id.reverse(measure.distribute(k, finite.one, x)), y)
}

## Natural addition and multiplication form a semiring. Multiplication is repeated addition.
pub open static naturals = from_commutative(measure.addition, measure.swap,
    monoid.Monoid[Nat] {
        unit: finite.one, join: Nat.multiply, left: one_mul, right: measure.zero_left,
        assoc: (x, y, z) => Id.reverse(power.mul(measure.addition, x, y, z))
    }, nat_comm, zero_mul, measure.distribute);

## Sends a natural number to that many copies of one added in `s`.
pub open fn cast[A: Type@<0>](s: Semiring[A]) -> Hom[Nat, A, naturals, s] {
    let value = (n: Nat) => power.pow(s.add, s.mul.unit, n);
    Hom[Nat, A, naturals, s] {
        apply: value, zero: refl(s.add.unit), one: s.add.left(s.mul.unit),
        add: (x, y) => power.add(s.add, s.mul.unit, x, y),
        mul: (x, y) => power.mul(s.add, s.mul.unit, x, y) >>
            Id.map(t => power.pow(s.add, t, y), Id.reverse(s.mul.right(value(x)))) >>
            Id.reverse(power.map(left(s, value(x)), s.mul.unit, y))
    }
}

## Every unital semiring homomorphism from the naturals agrees with `cast` at every input.
pub fn cast_unique[A: Type@<0>, s: Semiring[A]](h: Hom[Nat, A, naturals, s], n: Nat) -> (
    h.apply(n) ~= cast(s).apply(n)
) {
    Id.map(h.apply, Id.reverse(one_mul(n))) >> power.map(additive(h), finite.one, n) >>
        Id.map(t => power.pow(s.add, t, n), h.one)
}

fn test_natural_product() -> Bool {
    let two = finite.next(finite.one);
    let triple = left(naturals, finite.next(two));
    if Int.of_nat(triple.apply(two)) == 6 { Int.of_nat(cast(naturals).apply(finite.zero)) == 0 } else { false }
}
