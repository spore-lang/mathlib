@doc.module("Nilpotent elements of a semiring, with explicit exponents witnessing vanishing.")

import dual_number;
import finite;
import fold;
import measure;
import monoid;
import power;
import ring;
import semiring;

infixr:30 ">>" = Id.compose;

## An exponent at which a power of `x` vanishes. It need not be the least such exponent.
## Exponent zero is possible only if one equals zero.
pub type Witness[R: Type@<0>, s: semiring.Semiring[R], x: R] {
    ## The number of copies of the element in the product.
    pub field exponent: Nat;
    ## The product is zero in the given semiring.
    pub field vanishes: power.pow(s.mul, x, exponent) ~= s.add.unit;
}

## Zero vanishes at exponent one, including in the trivial semiring.
pub fn zero[R: Type@<0>](s: semiring.Semiring[R]) -> Witness[R, s, s.add.unit] {
    Witness[R, s, s.add.unit] { exponent: finite.one, vanishes: power.one(s.mul, s.add.unit) }
}

## If the multiplicative identity is nilpotent, one equals zero.
pub fn one_eq_zero[R: Type@<0>, s: semiring.Semiring[R]](w: Witness[R, s, s.mul.unit]) -> (s.mul.unit ~= s.add.unit) {
    Id.reverse(power.unit(s.mul, w.exponent)) >> w.vanishes
}

## A square-zero element is nilpotent with exponent two. The element itself may be nonzero.
pub fn of_square_zero[R: Type@<0>](s: semiring.Semiring[R], x: R, h: s.mul.join(x, x) ~= s.add.unit) -> Witness[R, s, x] {
    Witness[R, s, x] { exponent: finite.next(finite.one), vanishes: power.square(s.mul, x) >> h }
}

## If a power is nilpotent, its base is nilpotent. Multiply the two exponents to obtain a witness.
pub fn of_power[R: Type@<0>, s: semiring.Semiring[R]](
    x: R, n: Nat, w: Witness[R, s, power.pow(s.mul, x, n)]
) -> Witness[R, s, x] {
    Witness[R, s, x] { exponent: n * w.exponent, vanishes: power.mul(s.mul, x, n, w.exponent) >> w.vanishes }
}

## Multiplication by a commuting factor preserves the same vanishing exponent.
pub fn mul[R: Type@<0>, s: semiring.Semiring[R], x: R](
    w: Witness[R, s, x], y: R, swap: s.mul.join(x, y) ~= s.mul.join(y, x)
) -> Witness[R, s, s.mul.join(x, y)] {
    let m = s.mul;
    let p = power.pow(m, y, w.exponent);
    Witness[R, s, m.join(x, y)] {
        exponent: w.exponent,
        vanishes: power.product(m, x, y, swap, w.exponent) >>
            Id.map(t => m.join(t, p), w.vanishes) >> s.zero_mul(p)
    }
}

fn keep_zero[R: Type@<0>](
    s: semiring.Semiring[R], x: R, y: R, z: R, swap: s.mul.join(x, y) ~= s.mul.join(y, x),
    n: Nat, killed: s.mul.join(power.pow(s.mul, x, n), z) ~= s.add.unit
) -> (s.mul.join(power.pow(s.mul, x, n), s.mul.join(y, z)) ~= s.add.unit) {
    let m = s.mul;
    let p = power.pow(m, x, n);
    Id.reverse(m.assoc(p, y, z)) >>
        Id.map(t => m.join(t, z), Id.reverse(power.commute(m, y, x, Id.reverse(swap), n))) >>
        m.assoc(y, p, z) >> Id.map(t => m.join(y, t), killed) >> s.mul_zero(y)
}

# Each term in the expansion consumes either an x or a y. Carry the remaining factor z
# so the two induction hypotheses can be used without a binomial formula.
fn kill_sum[R: Type@<0>](
    s: semiring.Semiring[R], x: R, y: R, z: R, swap: s.mul.join(x, y) ~= s.mul.join(y, x),
    a: Nat, b: Nat,
    hx: s.mul.join(power.pow(s.mul, x, a), z) ~= s.add.unit,
    hy: s.mul.join(power.pow(s.mul, y, b), z) ~= s.add.unit
) -> (s.mul.join(power.pow(s.mul, s.add.join(x, y), a + b), z) ~= s.add.unit) {
    let m = s.mul;
    let plus = s.add;
    let t = plus.join(x, y);
    match a {
        Nat.Zero {} => Id.map(v => m.join(power.pow(m, t, a + b), v), Id.reverse(m.left(z)) >> hx) >>
            s.mul_zero(power.pow(m, t, a + b)),
        Nat.Succ { previous: let i } => match b {
            Nat.Zero {} => Id.map(v => m.join(power.pow(m, t, a + b), v), Id.reverse(m.left(z)) >> hy) >>
                s.mul_zero(power.pow(m, t, a + b)),
            Nat.Succ { previous: let j } => {
                let p = power.pow(m, t, a + j);
                let left = Id.map(n => m.join(power.pow(m, t, n), m.join(x, z)), measure.next_left(i, j)) >>
                    kill_sum(s, x, y, m.join(x, z), swap, i, b,
                        Id.reverse(m.assoc(power.pow(m, x, i), x, z)) >> hx,
                        keep_zero(s, y, x, z, Id.reverse(swap), b, hy));
                let right = kill_sum(s, x, y, m.join(y, z), swap, a, j,
                    keep_zero(s, x, y, z, swap, a, hx), Id.reverse(m.assoc(power.pow(m, y, j), y, z)) >> hy);
                m.assoc(p, t, z) >> Id.map(v => m.join(p, v), s.add_mul(x, y, z)) >>
                    s.mul_add(p, m.join(x, z), m.join(y, z)) >>
                    Id.map(v => plus.join(v, m.join(p, m.join(y, z))), left) >>
                    plus.left(m.join(p, m.join(y, z))) >> right
            }
        }
    }
}

## Two commuting nilpotents have nilpotent sum. The sum of their exponents suffices.
pub fn add[R: Type@<0>, s: semiring.Semiring[R], x: R, y: R](
    u: Witness[R, s, x], v: Witness[R, s, y], swap: s.mul.join(x, y) ~= s.mul.join(y, x)
) -> Witness[R, s, s.add.join(x, y)] {
    let m = s.mul;
    let t = s.add.join(x, y);
    let n = u.exponent + v.exponent;
    Witness[R, s, t] {
        exponent: n,
        vanishes: Id.reverse(m.right(power.pow(m, t, n))) >>
            kill_sum(s, x, y, m.unit, swap, u.exponent, v.exponent,
                m.right(power.pow(m, x, u.exponent)) >> u.vanishes,
                m.right(power.pow(m, y, v.exponent)) >> v.vanishes)
    }
}

## In a commutative semiring, a sum is nilpotent if every listed summand is.
## Only occurrences in `xs` need witnesses. Repetitions are included, and the empty sum is zero.
pub fn sum[I: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], comm: monoid.Commutative(s.mul), xs: List[I], f: I -> R,
    member: (i: I, h: finite.Member[I, xs, i]) -> Witness[R, s, f(i)]
) -> Witness[R, s, fold.product(s.add, xs, f)] {
    fold.closed(s.add, x => Witness[R, s, x], zero(s), (x, y, hx, hy) => add(hx, hy, comm(x, y)), xs, f, member)
}

fn test_empty_sum() -> Bool {
    let s = semiring.naturals;
    let xs: List[Unit] = [];
    let w = sum(s, semiring.nat_comm, xs, _ => finite.one, (_, h) => match finite.not_mem_empty(h) {});
    power.pow(s.mul, fold.product(s.add, xs, _ => finite.one), w.exponent) == finite.zero
}

fn test_nonzero_sum() -> Bool {
    let s = ring.integers.base;
    let t = dual_number.scalars(s);
    let x = dual_number.epsilon(s);
    let w = of_square_zero(t, x, dual_number.square_zero(s));
    let twice = finite.pair(-2, 0);
    let y = t.mul.join(x, twice);
    let comm = dual_number.comm(s, ring.int_comm);
    let proof = add(w, mul(w, twice, comm(x, twice)), comm(x, y));
    let z = t.add.join(x, y);
    let result = power.pow(t.mul, z, proof.exponent);
    if (z.snd == -1, result.fst == 0) { result.snd == 0 } else { false }
}
