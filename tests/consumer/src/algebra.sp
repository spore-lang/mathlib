import equality;
import fields;
import finite;
import integer;
import monoid;
import power;
import ring;
import semiring;

infixr:30 ">>" = Id.compose;

fn conj_mul[A: Type@<0>, m: monoid.Monoid[A]](g: monoid.Inverses[A, m], a: A, b: A, c: A) -> (
    m.join(m.join(m.join(a, b), g.inv(a)), m.join(m.join(a, c), g.inv(a))) ~=
        m.join(m.join(a, m.join(b, c)), g.inv(a))
) {
    Id.reverse(monoid.conjugate(g, a).join(b, c))
}

fn comm_of_sq[A: Type@<0>](
    m: monoid.Monoid[A], involutive: (x: A) -> (m.join(x, x) ~= m.unit), a: A, b: A
) -> (m.join(a, b) ~= m.join(b, a)) {
    monoid.comm_of_square(m, involutive)(a, b)
}

fn commutator_mem_ker[A: Type@<0>, B: Type@<0>, m: monoid.Monoid[A], n: monoid.Monoid[B]](
    h: monoid.Hom[A, B, m, n], g: monoid.Inverses[A, m], commute: monoid.Commutative(n), a: A, b: A
) -> (h.apply(monoid.commutator(g, a, b)) ~= n.unit) {
    monoid.map_commutator(h, g, a, b, commute(h.apply(a), h.apply(b)))
}

static two = finite.next(finite.one);

fn quadratic[A: Type@<0>](s: semiring.Semiring[A], x: A) -> A {
    s.add.join(s.add.join(power.pow(s.mul, x, two), x), s.mul.unit)
}

fn map_quadratic[A: Type@<0>, B: Type@<0>, s: semiring.Semiring[A], t: semiring.Semiring[B]](
    h: semiring.Hom[A, B, s, t], x: A
) -> (h.apply(quadratic(s, x)) ~= quadratic(t, h.apply(x))) {
    let sq = power.pow(s.mul, x, two);
    let linear = h.add(sq, x) >> Id.map(v => t.add.join(v, h.apply(x)),
        power.map(semiring.multiplicative(h), x, two));
    h.add(s.add.join(sq, x), s.mul.unit) >> Id.map(v => t.add.join(v, h.apply(s.mul.unit)), linear) >>
        Id.map(v => t.add.join(t.add.join(power.pow(t.mul, h.apply(x), two), h.apply(x)), v), h.one)
}

fn square(n: Nat) -> Nat { power.pow(semiring.naturals.mul, n, two) }

fn nat_ring(a: Nat, b: Nat) -> (square(a + b) ~= square(a) + two * a * b + square(b)) {
    let m = semiring.naturals.mul;
    power.square(m, a + b) >> semiring.square_add(semiring.naturals, a, b, semiring.nat_comm(a, b)) >>
        Id.map(t => t + two * a * b + b * b, Id.reverse(power.square(m, a))) >>
        Id.map(t => square(a) + two * a * b + t, Id.reverse(power.square(m, b)))
}

fn cast_down[A: Type@<0>](s: semiring.Semiring[A], m: Nat, n: Nat) -> (
    semiring.cast(s).apply(m * n + finite.one) ~=
        s.add.join(s.mul.join(semiring.cast(s).apply(m), semiring.cast(s).apply(n)), s.mul.unit)
) {
    let h = semiring.cast(s);
    h.add(m * n, finite.one) >> Id.map(t => s.add.join(t, h.apply(finite.one)), h.mul(m, n)) >>
        Id.map(t => s.add.join(s.mul.join(h.apply(m), h.apply(n)), t), h.one)
}

fn signed_parity(x: Int) -> (integer.odd(x) ~= ring.cast(fields.bits.scalars).apply(x)) {
    ring.cast_unique(fields.bits.scalars, fields.parity, x)
}

static low = semiring.compose(fields.parity, ring.of_nat);

fn natural_parity(n: Nat) -> (integer.odd(Int.of_nat(n)) ~= semiring.cast(fields.bits.scalars.base).apply(n)) {
    semiring.cast_unique(low, n)
}

fn odd_next(a: Int, odd: integer.odd(a) ~= true) -> (integer.odd(a + 1) ~= false) {
    fields.parity.add(a, 1) >> Id.map(t => integer.xor(integer.odd(a), t), fields.parity.one) >>
        Id.map(t => integer.xor(t, true), odd)
}

static seven = finite.next(two) + two + two;

fn nat_linear(a: Nat, b: Nat, equation: a + two * b ~= seven) -> (low.apply(a) ~= true) {
    let even = low.mul(two, b) >> Id.map(t => if t { low.apply(b) } else { false }, integer.double(1));
    Id.reverse(low.add(a, two * b) >> Id.map(t => integer.xor(low.apply(a), t), even)) >>
        Id.map(low.apply, equation) >> integer.add_even(1, 6, integer.double(3)) >> low.one
}

fn map_ratio[A: Type@<0>, B: Type@<0>](
    f: fields.Field[A], g: fields.Field[B], h: semiring.Hom[A, B, f.scalars.base, g.scalars.base],
    x: A, y: A, nz: fields.Nonzero(f.scalars.base, y)
) -> (
    h.apply(fields.div(f, x, y, nz)) ~=
        fields.div(g, h.apply(x), h.apply(y), fields.map_nonzero(f, g.scalars.base, h, g.distinct, y, nz))
) {
    fields.map_div(f, g, h, x, y, nz, fields.map_nonzero(f, g.scalars.base, h, g.distinct, y, nz))
}

fn reflect_bit[B: Type@<0>](
    s: semiring.Semiring[B], h: semiring.Hom[Bool, B, fields.bits.scalars.base, s],
    distinct: fields.Nonzero(s, s.mul.unit), a: Bool, b: Bool, same: h.apply(a) ~= h.apply(b)
) -> (a ~= b) {
    fields.injective(fields.bits, equality.bits, s, h, distinct, a, b, same)
}

pub fn test_signs() -> Bool {
    let m = ring.integers.base.mul;
    if power.pow(m, -2, two) == 4 { Int.negate(power.pow(m, 2, two)) == -4 } else { false }
}

pub fn test_casts() -> Bool {
    let three = finite.next(two);
    let result = quadratic(semiring.naturals, three);
    if (Int.of_nat(result) == 13, low.apply(result), quadratic(fields.bits.scalars.base, low.apply(three))) {
        quadratic(ring.integers.base, -3) == 7
    } else { false }
}
