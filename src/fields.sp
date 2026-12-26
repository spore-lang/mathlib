@doc.module("Division with nonzero denominators, injective field maps, and the two-element field.")

import equality;
import integer;
import monoid;
import ring;
import semiring;

infixr:30 ">>" = Id.compose;

## Evidence that `x` cannot equal the additive identity of `s`.
pub fn Nonzero[A: Type@<0>](s: semiring.Semiring[A], x: A) -> Type {
    (x ~= s.add.unit) -> Empty
}

## A nontrivial commutative ring with a reciprocal for each nonzero element.
## Division by zero has no assigned value.
pub type Field[A: Type@<0>] {
    ## The underlying ring, including its additive inverses.
    pub field scalars: ring.Ring[A];
    ## Multiplication commutes, so a left inverse also works on the right.
    pub field comm: monoid.Commutative(scalars.base.mul);
    ## One and zero are distinct.
    pub field distinct: Nonzero(scalars.base, scalars.base.mul.unit);
    ## Returns the reciprocal given a proof that the input is nonzero.
    pub field inv: (x: A, nz: Nonzero(scalars.base, x)) -> A;
    ## Multiplying a nonzero element on the left by its reciprocal gives one.
    pub field left: (x: A, nz: Nonzero(scalars.base, x)) ->
        (scalars.base.mul.join(inv(x, nz), x) ~= scalars.base.mul.unit);
}

## Divides `x` by `y` using the supplied proof that the denominator is nonzero.
pub fn div[A: Type@<0>](f: Field[A], x: A, y: A, nz: Nonzero(f.scalars.base, y)) -> A {
    f.scalars.base.mul.join(x, f.inv(y, nz))
}

## Multiplying a quotient by its denominator recovers its numerator.
pub fn div_mul[A: Type@<0>](f: Field[A], x: A, y: A, nz: Nonzero(f.scalars.base, y)) -> (
    f.scalars.base.mul.join(div(f, x, y, nz), y) ~= x
) {
    let m = f.scalars.base.mul;
    m.assoc(x, f.inv(y, nz), y) >> Id.map(t => m.join(x, t), f.left(y, nz)) >> m.right(x)
}

## Cancels a common nonzero right factor. No equality test on the field is needed.
pub fn cancel_right[A: Type@<0>](
    f: Field[A], x: A, y: A, z: A, nz: Nonzero(f.scalars.base, z),
    same: f.scalars.base.mul.join(x, z) ~= f.scalars.base.mul.join(y, z)
) -> (x ~= y) {
    let m = f.scalars.base.mul;
    let a = f.inv(z, nz);
    let undo = (t: A) => m.assoc(t, z, a) >> Id.map(b => m.join(t, b), f.comm(z, a) >> f.left(z, nz)) >> m.right(t);
    Id.reverse(undo(x)) >> Id.map(t => m.join(t, a), same) >> undo(y)
}

## Identifies any solution of `q * y = x` with the quotient by the nonzero denominator `y`.
pub fn div_unique[A: Type@<0>](
    f: Field[A], x: A, y: A, nz: Nonzero(f.scalars.base, y), q: A, solution: f.scalars.base.mul.join(q, y) ~= x
) -> (q ~= div(f, x, y, nz)) {
    cancel_right(f, q, div(f, x, y, nz), y, nz, solution >> Id.reverse(div_mul(f, x, y, nz)))
}

## A product of nonzero elements is nonzero, so it can serve as a common denominator.
pub fn mul_nonzero[A: Type@<0>](
    f: Field[A], x: A, y: A, nx: Nonzero(f.scalars.base, x), ny: Nonzero(f.scalars.base, y)
) -> Nonzero(f.scalars.base, f.scalars.base.mul.join(x, y)) {
    let s = f.scalars.base;
    bad => nx(cancel_right(f, x, s.add.unit, y, ny, bad >> Id.reverse(s.zero_mul(y))))
}

## Multiplies fractions by multiplying their numerators and denominators separately.
pub fn div_mul_div[A: Type@<0>](
    f: Field[A], a: A, b: A, c: A, d: A, nz_b: Nonzero(f.scalars.base, b), nz_d: Nonzero(f.scalars.base, d)
) -> (
    f.scalars.base.mul.join(div(f, a, b, nz_b), div(f, c, d, nz_d)) ~=
        div(f, f.scalars.base.mul.join(a, c), f.scalars.base.mul.join(b, d), mul_nonzero(f, b, d, nz_b, nz_d))
) {
    let m = f.scalars.base.mul;
    let x = div(f, a, b, nz_b);
    let y = div(f, c, d, nz_d);
    let clear = monoid.interchange(m, f.comm, x, y, b, d) >>
        Id.map(t => m.join(t, m.join(y, d)), div_mul(f, a, b, nz_b)) >>
        Id.map(t => m.join(a, t), div_mul(f, c, d, nz_d));
    div_unique(f, m.join(a, c), m.join(b, d), mul_nonzero(f, b, d, nz_b, nz_d), m.join(x, y), clear)
}

## Adds fractions over the common denominator `b * d`, with numerator `a * d + c * b`.
pub fn div_add_div[A: Type@<0>](
    f: Field[A], a: A, b: A, c: A, d: A, nz_b: Nonzero(f.scalars.base, b), nz_d: Nonzero(f.scalars.base, d)
) -> (
    f.scalars.base.add.join(div(f, a, b, nz_b), div(f, c, d, nz_d)) ~=
        div(f, f.scalars.base.add.join(f.scalars.base.mul.join(a, d), f.scalars.base.mul.join(c, b)),
            f.scalars.base.mul.join(b, d), mul_nonzero(f, b, d, nz_b, nz_d))
) {
    let s = f.scalars.base;
    let m = s.mul;
    let x = div(f, a, b, nz_b);
    let y = div(f, c, d, nz_d);
    let first = Id.reverse(m.assoc(x, b, d)) >> Id.map(t => m.join(t, d), div_mul(f, a, b, nz_b));
    let second = Id.map(t => m.join(y, t), f.comm(b, d)) >> Id.reverse(m.assoc(y, d, b)) >>
        Id.map(t => m.join(t, b), div_mul(f, c, d, nz_d));
    let clear = s.add_mul(x, y, m.join(b, d)) >>
        Id.map(t => s.add.join(t, m.join(y, m.join(b, d))), first) >>
        Id.map(t => s.add.join(m.join(a, d), t), second);
    div_unique(f, s.add.join(m.join(a, d), m.join(c, b)), m.join(b, d), mul_nonzero(f, b, d, nz_b, nz_d),
        s.add.join(x, y), clear)
}

## A unital homomorphism from a field to a nontrivial semiring preserves nonzero elements.
pub fn map_nonzero[A: Type@<0>, B: Type@<0>](
    f: Field[A], s: semiring.Semiring[B], h: semiring.Hom[A, B, f.scalars.base, s],
    distinct: Nonzero(s, s.mul.unit), x: A, nz: Nonzero(f.scalars.base, x)
) -> Nonzero(s, h.apply(x)) {
    let a = f.inv(x, nz);
    zero => distinct(Id.reverse(h.one) >> Id.map(h.apply, Id.reverse(f.left(x, nz))) >>
        h.mul(a, x) >> Id.map(t => s.mul.join(h.apply(a), t), zero) >> s.mul_zero(h.apply(a)))
}

## A unital homomorphism into a nontrivial semiring is injective if source field equality is decidable.
## Only the source needs a decision procedure: a nonzero difference cannot map to zero.
pub fn injective[A: Type@<0>, B: Type@<0>](
    f: Field[A], d: equality.Decidable[A], s: semiring.Semiring[B], h: semiring.Hom[A, B, f.scalars.base, s],
    distinct: Nonzero(s, s.mul.unit), x: A, y: A, same: h.apply(x) ~= h.apply(y)
) -> (x ~= y) {
    let r = f.scalars;
    let a = r.negatives.inv(y);
    let zero = h.add(x, a) >> Id.map(t => s.add.join(t, h.apply(a)), same) >>
        Id.reverse(h.add(y, a)) >> Id.map(h.apply, monoid.right_inverse(r.negatives, y)) >> h.zero;
    equality.by_cases(d, x, y, eq => eq, different => {
        let nz = map_nonzero(f, s, h, distinct, ring.sub(r, x, y),
            p => different(ring.sub_eq_zero(r, x, y, p)));
        match nz(zero) {}
    })
}

## A field homomorphism preserves quotients for any proof of nonvanishing in the target.
pub fn map_div[A: Type@<0>, B: Type@<0>](
    f: Field[A], g: Field[B], h: semiring.Hom[A, B, f.scalars.base, g.scalars.base],
    x: A, y: A, nz: Nonzero(f.scalars.base, y), image: Nonzero(g.scalars.base, h.apply(y))
) -> (h.apply(div(f, x, y, nz)) ~= div(g, h.apply(x), h.apply(y), image)) {
    div_unique(g, h.apply(x), h.apply(y), image, h.apply(div(f, x, y, nz)),
        Id.reverse(h.mul(div(f, x, y, nz), y)) >> Id.map(h.apply, div_mul(f, x, y, nz)))
}

fn both(x: Bool, y: Bool) -> Bool { if x { y } else { false } }

fn swap(x: Bool, y: Bool) -> (both(x, y) ~= both(y, x)) {
    match x {
        Bool.True {} => match y { Bool.True {} => refl(true), Bool.False {} => refl(false) },
        Bool.False {} => match y { Bool.True {} => refl(false), Bool.False {} => refl(false) }
    }
}

static multiplication = monoid.Monoid[Bool] {
    unit: true, join: both, left: x => refl(x), right: x => swap(x, true),
    assoc: (x, y, z) => match x { Bool.True {} => refl(both(y, z)), Bool.False {} => refl(false) }
};

fn distribute(x: Bool, y: Bool, z: Bool) -> (
    both(integer.xor(x, y), z) ~= integer.xor(both(x, z), both(y, z))
) {
    match x {
        Bool.False {} => Id.map(t => both(t, z), integer.xor_monoid.left(y)) >>
            Id.reverse(integer.xor_monoid.left(both(y, z))),
        Bool.True {} => match y {
            Bool.False {} => refl(z),
            Bool.True {} => Id.reverse(integer.xor_inverses.left(z))
        }
    }
}

## The field with two elements: exclusive or adds bits and conjunction multiplies them.
pub static bits = Field[Bool] {
    scalars: ring.Ring[Bool] {
        base: semiring.from_commutative(integer.xor_monoid, integer.xor_comm, multiplication,
            swap, _ => refl(false), distribute),
        negatives: integer.xor_inverses
    },
    comm: swap,
    distinct: bad => Id.transport[Bool, true, false](b => if b { Unit } else { Empty }, bad, ()),
    inv: (x, _) => x,
    left: (x, nz) => match x {
        Bool.True {} => refl(true),
        Bool.False {} => match nz(refl(false)) {}
    }
};

## Reduction of signed integers modulo two as a unital ring homomorphism.
pub static parity = semiring.Hom[Int, Bool, ring.integers.base, bits.scalars.base] {
    apply: integer.odd, zero: integer.odd_bit(false), one: integer.odd_bit(true),
    add: integer.add, mul: integer.product
};

fn test_binary_division() -> Bool {
    let nz = mul_nonzero(bits, true, true, bits.distinct, bits.distinct);
    if div(bits, false, true, bits.distinct) { false } else { div(bits, true, both(true, true), nz) }
}

fn test_characteristic_two() -> Bool {
    let reduce = ring.cast(bits.scalars);
    if (reduce.apply(-3), parity.apply(3)) { if reduce.apply(2) { false } else { parity.apply(-1) } } else { false }
}
