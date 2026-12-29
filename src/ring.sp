@doc.module("Rings, subtraction, the signed integer ring, and canonical maps out of it.")

import int_add;
import integer;
import measure;
import monoid;
import power;
import semiring;

infixr:30 ">>" = Id.compose;

## A semiring with additive inverses. Its multiplication need not commute.
pub type Ring[A: Type@<0>] {
    ## The two monoids and their interaction, shared with semiring constructions.
    pub field base: semiring.Semiring[A];
    ## The chosen additive inverse of each element and its left inverse law.
    pub field negatives: monoid.Inverses[A, base.add];
}

## Subtracts `y` by adding its inverse on the right.
pub open fn sub[A: Type@<0>](r: Ring[A], x: A, y: A) -> A {
    r.base.add.join(x, r.negatives.inv(y))
}

## A zero difference implies equality of the two operands.
pub fn sub_eq_zero[A: Type@<0>](
    r: Ring[A], x: A, y: A, zero: sub(r, x, y) ~= r.base.add.unit
) -> (x ~= y) {
    monoid.cancel_right(r.negatives, r.negatives.inv(y), x, y,
        zero >> Id.reverse(monoid.right_inverse(r.negatives, y)))
}

## Negating the left factor negates the product.
pub fn neg_mul[A: Type@<0>](r: Ring[A], x: A, y: A) -> (
    r.base.mul.join(r.negatives.inv(x), y) ~= r.negatives.inv(r.base.mul.join(x, y))
) {
    monoid.map_inverse(semiring.right(r.base, y), r.negatives, r.negatives, x)
}

## Negating the right factor negates the product.
pub fn mul_neg[A: Type@<0>](r: Ring[A], x: A, y: A) -> (
    r.base.mul.join(x, r.negatives.inv(y)) ~= r.negatives.inv(r.base.mul.join(x, y))
) {
    monoid.map_inverse(semiring.left(r.base, x), r.negatives, r.negatives, y)
}

## Negating both factors preserves the product in any ring.
pub fn neg_mul_neg[A: Type@<0>](r: Ring[A], x: A, y: A) -> (
    r.base.mul.join(r.negatives.inv(x), r.negatives.inv(y)) ~= r.base.mul.join(x, y)
) {
    neg_mul(r, x, r.negatives.inv(y)) >> Id.map(r.negatives.inv, mul_neg(r, x, y)) >>
        monoid.inverse_inverse(r.negatives, r.base.mul.join(x, y))
}

## An additive homomorphism between rings already preserves subtraction.
pub fn map_sub[A: Type@<0>, B: Type@<0>](
    r: Ring[A], s: Ring[B], h: monoid.Hom[A, B, r.base.add, s.base.add], x: A, y: A
) -> (h.apply(sub(r, x, y)) ~= sub(s, h.apply(x), h.apply(y))) {
    h.join(x, r.negatives.inv(y)) >>
        Id.map(t => s.base.add.join(h.apply(x), t), monoid.map_inverse(h, r.negatives, s.negatives, y))
}

# Integer multiplication scales its right operand by a signed number of copies.
fn mul_one(x: Int) -> (x * 1 ~= x) {
    Id.reverse(power.unique(int_add.opposites, monoid.identity(int_add.addition), x))
}

fn times(x: Int) -> monoid.Hom[Int, Int, int_add.addition, int_add.addition] {
    let distribute = (a: Int, b: Int) => power.signed_product(int_add.opposites, a, b, int_add.comm(a, b), x);
    let zero = monoid.cancel_right(int_add.opposites, x * 0, x * 0, 0,
        Id.reverse(distribute(0, 0)) >> Id.reverse(int_add.zero_left(x * 0)));
    monoid.Hom[Int, Int, int_add.addition, int_add.addition] {
        apply: y => x * y, unit: zero, join: distribute
    }
}

## Left and right multiplication agree at the integer one, so they agree everywhere.
pub fn int_comm(x: Int, y: Int) -> (x * y ~= y * x) {
    power.unique(int_add.opposites, times(x), y) >>
        Id.map(t => power.signed(int_add.opposites, t, y), mul_one(x))
}

## The ring of signed integers, using the built-in addition, negation and multiplication.
pub open static integers = Ring[Int] {
    base: semiring.from_commutative(int_add.addition, int_add.comm,
        monoid.Monoid[Int] {
            unit: 1, join: Int.multiply, left: int_add.zero_left, right: mul_one,
            assoc: (x, y, z) => power.signed_mul(int_add.opposites, z, x, y)
        }, int_comm, _ => refl(0), (x, y, z) => power.signed_add(int_add.opposites, z, x, y)),
    negatives: int_add.opposites
};

## Embeds the naturals into the integers by `Int.of_nat`, preserving both operations.
pub open static of_nat = semiring.Hom[Nat, Int, semiring.naturals, integers.base] {
    apply: Int.of_nat, zero: refl(0), one: refl(1),
    add: (x, y) => refl(Int.of_nat(x + y)),
    mul: (x, y) => {
        let inclusion = monoid.Hom[Nat, Int, measure.addition, int_add.addition] {
            apply: Int.of_nat, unit: refl(0), join: (a, b) => refl(Int.of_nat(a + b))
        };
        power.map(inclusion, x, y) >> int_comm(Int.of_nat(y), Int.of_nat(x))
    }
};

## Natural casts into the integer ring are injective. Taking magnitudes recovers both inputs.
pub fn nat_cast_injective(
    a: Nat, b: Nat, same: semiring.cast(integers.base).apply(a) ~= semiring.cast(integers.base).apply(b)
) -> (a ~= b) {
    Id.map(integer.magnitude, semiring.cast_unique(of_nat, a) >> same >> Id.reverse(semiring.cast_unique(of_nat, b)))
}

## Maps integers into any ring by adding or subtracting copies of one.
pub fn cast[A: Type@<0>](r: Ring[A]) -> semiring.Hom[Int, A, integers.base, r.base] {
    let u = r.base.mul.unit;
    let h = power.extend(r.negatives, u);
    semiring.Hom[Int, A, integers.base, r.base] {
        apply: h.apply, zero: h.unit, one: r.base.add.left(u), add: h.join,
        mul: (x, y) => power.signed_mul(r.negatives, u, x, y) >>
            Id.map(t => power.signed(r.negatives, t, x), Id.reverse(r.base.mul.left(h.apply(y)))) >>
            Id.reverse(power.map_signed(semiring.right(r.base, h.apply(y)), r.negatives, r.negatives, u, x))
    }
}

## Every unital ring homomorphism from the integers agrees pointwise with `cast`.
pub fn cast_unique[A: Type@<0>](
    r: Ring[A], h: semiring.Hom[Int, A, integers.base, r.base], n: Int
) -> (h.apply(n) ~= cast(r).apply(n)) {
    power.unique(r.negatives, semiring.additive(h), n) >> Id.map(t => power.signed(r.negatives, t, n), h.one)
}

fn test_mixed_signs() -> Bool {
    let times = integers.base.mul.join;
    if (times(-2, 3) == -6, times(-2, -3) == 6, times(0, -3) == 0) {
        sub(integers, -1, -4) == 3
    } else { false }
}

fn test_integer_cast() -> Bool {
    let embed = cast(integers);
    if (embed.apply(-4) == -4, embed.apply(0) == 0) { embed.apply(3) == 3 } else { false }
}
