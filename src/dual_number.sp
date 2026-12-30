@doc.module("Dual numbers: pairs of coefficients with a central square-zero variable.")

import finite;
import monoid;
import ring;
import semimodule;
import semiring;

infixr:30 ">>" = Id.compose;

## Multiplies two pairs representing `a + bε`, where ε commutes with scalars and ε² is zero.
## The first component is the constant term and the second is the coefficient of ε.
pub open fn mul[R: Type@<0>](s: semiring.Semiring[R], x: finite.Pair[R, R], y: finite.Pair[R, R]) -> finite.Pair[R, R] {
    let times = s.mul.join;
    finite.pair(times(x.fst, y.fst), s.add.join(times(x.fst, y.snd), times(x.snd, y.fst)))
}

fn assoc[R: Type@<0>](s: semiring.Semiring[R], x: finite.Pair[R, R], y: finite.Pair[R, R], z: finite.Pair[R, R]) -> (
    mul(s, mul(s, x, y), z) ~= mul(s, x, mul(s, y, z))
) {
    let a = s.add;
    let m = s.mul;
    let p = m.join(x.fst, m.join(y.fst, z.snd));
    let q = m.join(x.fst, m.join(y.snd, z.fst));
    let t = m.join(x.snd, m.join(y.fst, z.fst));
    let u = m.join(x.fst, y.snd);
    let v = m.join(x.snd, y.fst);
    let last = s.add_mul(u, v, z.fst) >>
        Id.map(b => a.join(b, m.join(v, z.fst)), m.assoc(x.fst, y.snd, z.fst)) >>
        Id.map(b => a.join(q, b), m.assoc(x.snd, y.fst, z.fst));
    let coeff = Id.map(b => a.join(b, m.join(a.join(u, v), z.fst)), m.assoc(x.fst, y.fst, z.snd)) >>
        Id.map(b => a.join(p, b), last) >> Id.reverse(a.assoc(p, q, t)) >>
        Id.map(b => a.join(b, t), Id.reverse(s.mul_add(x.fst, m.join(y.fst, z.snd), m.join(y.snd, z.fst))));
    finite.pair_equal(mul(s, mul(s, x, y), z), mul(s, x, mul(s, y, z)), m.assoc(x.fst, y.fst, z.fst), coeff)
}

fn expand[R: Type@<0>](
    s: semiring.Semiring[R], u: R, v: R, a: R, b: R, c: R, d: R, first: u ~= s.add.join(a, b), second: v ~= s.add.join(c, d)
) -> (s.add.join(u, v) ~= s.add.join(s.add.join(a, c), s.add.join(b, d))) {
    let plus = s.add.join;
    Id.map(t => plus(t, v), first) >> Id.map(t => plus(plus(a, b), t), second) >>
        monoid.interchange(s.add, s.comm, a, b, c, d)
}

## The dual-number semiring, without assuming the scalar multiplication is commutative.
pub open fn scalars[R: Type@<0>](s: semiring.Semiring[R]) -> semiring.Semiring[finite.Pair[R, R]] {
    let plane = semimodule.plane(s);
    let m = s.mul;
    let a = s.add;
    let unit = finite.pair(m.unit, a.unit);
    let zero = plane.add.unit;
    let plus = plane.add.join;
    let times = (x: finite.Pair[R, R], y: finite.Pair[R, R]) => mul(s, x, y);
    let drop = (u: R, v: R, w: R, left: u ~= w, right: v ~= a.unit) =>
        Id.map(t => a.join(u, t), right) >> a.right(u) >> left;
    let product = monoid.Monoid[finite.Pair[R, R]] {
        unit: unit, join: times,
        left: x => finite.pair_equal(times(unit, x), x, m.left(x.fst),
            drop(m.join(m.unit, x.snd), m.join(a.unit, x.fst), x.snd, m.left(x.snd), s.zero_mul(x.fst))),
        right: x => finite.pair_equal(times(x, unit), x, m.right(x.fst),
            Id.map(t => a.join(t, m.join(x.snd, m.unit)), s.mul_zero(x.fst)) >>
                a.left(m.join(x.snd, m.unit)) >> m.right(x.snd)),
        assoc: (x, y, z) => assoc(s, x, y, z)
    };
    semiring.Semiring[finite.Pair[R, R]] {
        add: plane.add, comm: plane.comm, mul: product,
        zero_mul: x => finite.pair_equal(times(zero, x), zero, s.zero_mul(x.fst),
            drop(m.join(a.unit, x.snd), m.join(a.unit, x.fst), a.unit, s.zero_mul(x.snd), s.zero_mul(x.fst))),
        mul_zero: x => finite.pair_equal(times(x, zero), zero, s.mul_zero(x.fst),
            drop(m.join(x.fst, a.unit), m.join(x.snd, a.unit), a.unit, s.mul_zero(x.fst), s.mul_zero(x.snd))),
        mul_add: (x, y, z) => finite.pair_equal(times(x, plus(y, z)), plus(times(x, y), times(x, z)),
            s.mul_add(x.fst, y.fst, z.fst),
            expand(s, m.join(x.fst, a.join(y.snd, z.snd)), m.join(x.snd, a.join(y.fst, z.fst)),
                m.join(x.fst, y.snd), m.join(x.fst, z.snd), m.join(x.snd, y.fst), m.join(x.snd, z.fst),
                s.mul_add(x.fst, y.snd, z.snd), s.mul_add(x.snd, y.fst, z.fst))),
        add_mul: (x, y, z) => finite.pair_equal(times(plus(x, y), z), plus(times(x, z), times(y, z)),
            s.add_mul(x.fst, y.fst, z.fst),
            expand(s, m.join(a.join(x.fst, y.fst), z.snd), m.join(a.join(x.snd, y.snd), z.fst),
                m.join(x.fst, z.snd), m.join(y.fst, z.snd), m.join(x.snd, z.fst), m.join(y.snd, z.fst),
                s.add_mul(x.fst, y.fst, z.snd), s.add_mul(x.snd, y.snd, z.fst)))
    }
}

## Dual numbers over a ring inherit additive inverses componentwise.
pub open fn over[R: Type@<0>](r: ring.Ring[R]) -> ring.Ring[finite.Pair[R, R]] {
    ring.Ring[finite.Pair[R, R]] {
        base: scalars(r.base), negatives: semimodule.negatives(r, semimodule.plane(r.base))
    }
}

## Commutation of scalar products gives commutation of dual-number products.
pub fn comm[R: Type@<0>](s: semiring.Semiring[R], swap: monoid.Commutative(s.mul)) -> (
    monoid.Commutative(scalars(s).mul)
) {
    let plus = s.add.join;
    let times = s.mul.join;
    (x, y) => finite.pair_equal(mul(s, x, y), mul(s, y, x), swap(x.fst, y.fst),
        Id.map(t => plus(t, times(x.snd, y.fst)), swap(x.fst, y.snd)) >>
            Id.map(t => plus(times(y.snd, x.fst), t), swap(x.snd, y.fst)) >>
            s.comm(times(y.snd, x.fst), times(y.fst, x.snd)))
}

## The element ε has constant term zero and linear coefficient one.
pub open fn epsilon[R: Type@<0>](s: semiring.Semiring[R]) -> finite.Pair[R, R] {
    finite.pair(s.add.unit, s.mul.unit)
}

## The square of ε is zero. No condition is imposed on the characteristic.
pub fn square_zero[R: Type@<0>](s: semiring.Semiring[R]) -> (
    mul(s, epsilon(s), epsilon(s)) ~= scalars(s).add.unit
) {
    let a = s.add;
    let m = s.mul;
    finite.pair_equal(mul(s, epsilon(s), epsilon(s)), scalars(s).add.unit, s.zero_mul(a.unit),
        Id.map(t => a.join(t, m.join(m.unit, a.unit)), s.zero_mul(m.unit)) >>
            a.left(m.join(m.unit, a.unit)) >> s.mul_zero(m.unit))
}

fn test_first_order() -> Bool {
    let s = ring.integers.base;
    let p = mul(s, finite.pair(3, 1), finite.pair(-2, 4));
    if p.fst == -6 { p.snd == 10 } else { false }
}
