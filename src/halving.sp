@doc.module("Doubling, halving toward zero, and infinite descent for integer-valued states.")

import int_add;
import integer;
import measure;
import monoid;

infixr:30 ">>" = Id.compose;
static zero: Nat = Nat.Zero {};
fn next(n: Nat) -> Nat { Nat.Succ { previous: n } }

fn twice(n: Nat) -> Nat {
    Nat.induct(_ => Nat, zero, (_, t) => next(next(t)), n)
}

# 正数与负数分别按绝对值移一位。负数构造器的下标比绝对值少一。
## Doubles a signed integer by shifting its magnitude one bit to the left.
pub fn shift(x: Int) -> Int {
    Int.induct(_ => Int, n => Int.of_nat(twice(n)), k => Int.neg_succ(next(twice(k))), x)
}

static magnitude = integer.magnitude;

fn twice_sum(n: Nat) -> (twice(n) ~= n + n) {
    Nat.induct(k => twice(k) ~= k + k, refl(zero),
        (k, ih) => Id.map(x => next(next(x)), ih) >> Id.map(next, Id.reverse(measure.next_left(k, k))), n)
}

## Identifies `shift(x)` with `x + x` for either sign.
pub fn double(x: Int) -> (shift(x) ~= x + x) {
    Int.induct(y => shift(y) ~= y + y,
        n => Id.map(Int.of_nat, twice_sum(n)),
        k => Id.map(n => Int.neg_succ(next(n)), twice_sum(k)), x)
}

fn shift_size(x: Int) -> (magnitude(shift(x)) ~= twice(magnitude(x))) {
    Int.induct(y => magnitude(shift(y)) ~= twice(magnitude(y)),
        n => refl(twice(n)), k => refl(twice(next(k))), x)
}

## Doubling a sum equals adding the doubles of the summands.
pub fn add(x: Int, y: Int) -> (shift(x + y) ~= shift(x) + shift(y)) {
    double(x + y) >> monoid.interchange(int_add.addition, int_add.comm, x, y, x, y) >>
        Id.map(a => a + (y + y), Id.reverse(double(x))) >>
        Id.map(b => shift(x) + b, Id.reverse(double(y)))
}

## The additive endomorphism of the integers that doubles its input.
pub open static doubling = monoid.Hom[Int, Int, int_add.addition, int_add.addition] {
    apply: shift, unit: refl(0), join: add
};

fn negate(x: Int) -> (shift(Int.negate(x)) ~= Int.negate(shift(x))) {
    monoid.map_inverse(doubling, int_add.opposites, int_add.opposites, x)
}

fn positive_product(n: Nat, y: Int) -> (shift(Int.of_nat(n) * y) ~= Int.of_nat(n) * shift(y)) {
    Nat.induct(k => shift(Int.of_nat(k) * y) ~= Int.of_nat(k) * shift(y), refl(0),
        (k, ih) => add(Int.of_nat(k) * y, y) >> Id.map(t => t + shift(y), ih), n)
}

## Moves doubling from a product to its second factor.
pub fn product(x: Int, y: Int) -> (shift(x * y) ~= x * shift(y)) {
    Int.induct(a => shift(a * y) ~= a * shift(y),
        n => positive_product(n, y),
        k => negate(Int.of_nat(next(k)) * y) >> Id.map(Int.negate, positive_product(next(k), y)), x)
}

fn half_nat(n: Nat) -> Nat {
    match n {
        Nat.Zero {} => zero,
        Nat.Succ { previous: let k } => match k {
            Nat.Zero {} => zero,
            Nat.Succ { previous: let m } => next(half_nat(m))
        }
    }
}

## Divides by two, rounding toward zero. For example, `half(-3)` is minus one.
pub fn half(x: Int) -> Int {
    Int.induct(_ => Int, n => Int.of_nat(half_nat(n)),
        k => Int.negate(Int.of_nat(half_nat(next(k)))), x)
}

fn restore_nat(n: Nat, even: integer.odd(Int.of_nat(n)) ~= false) -> (twice(half_nat(n)) ~= n) {
    match n {
        Nat.Zero {} => refl(zero),
        Nat.Succ { previous: let k } => match k {
            Nat.Zero {} => Id.transport[Bool, true, false](b => if b { Unit } else { zero ~= next(zero) },
                Id.reverse(integer.odd_bit(true)) >> even, ()),
            Nat.Succ { previous: let m } => {
                Id.map(x => next(next(x)), restore_nat(m, Id.reverse(integer.period(m)) >> even))
            }
        }
    }
}

## For even `x`, doubling its half recovers `x`. Odd inputs lose one bit when halved.
pub fn restore(x: Int, even: integer.odd(x) ~= false) -> (shift(half(x)) ~= x) {
    Int.induct(y => (integer.odd(y) ~= false) -> (shift(half(y)) ~= y),
        n => h => Id.map(Int.of_nat, restore_nat(n, h)),
        k => h => {
            let even_magnitude = integer.opposite(Int.neg_succ(k)) >> h;
            negate(Int.of_nat(half_nat(next(k)))) >>
                Id.map(t => Int.negate(Int.of_nat(t)), restore_nat(next(k), even_magnitude))
        }, x)(even)
}

fn start(x: Int, tiny: measure.at_most(magnitude(x), zero)) -> (x ~= 0) {
    let h = measure.below_zero(magnitude(x), tiny);
    integer.square_zero(x, Id.map(n => n * n, h))
}

fn shrink(n: Nat, k: Nat, small: measure.at_most(twice(n), next(k))) -> measure.at_most(n, k) {
    match n {
        Nat.Zero {} => refl(true),
        Nat.Succ { previous: let a } => {
            let bound = Nat.induct(m => measure.at_most(m, twice(m)), refl(true),
                (m, ih) => measure.grow(m, twice(m), ih), a);
            measure.trans(next(a), next(twice(a)), k, bound, small)
        }
    }
}

## If doubling an integer gives zero, the integer is zero.
pub fn unshift(x: Int, h: shift(x) ~= 0) -> (x ~= 0) {
    let size = Id.reverse(shift_size(x)) >> Id.map(magnitude, h);
    let small = Id.map(n => n <= next(zero), size);
    start(x, shrink(magnitude(x), zero, small))
}

fn bounded[A: Type@<0>](
    value: A -> Int, step: A -> A, law: (s: A) -> (shift(value(step(s))) ~= value(s)),
    n: Nat, s: A, bound: measure.at_most(magnitude(value(s)), n)
) -> (value(s) ~= 0) {
    match n {
        Nat.Zero {} => start(value(s), bound),
        Nat.Succ { previous: let k } => {
            let x = value(step(s));
            let size = Id.reverse(shift_size(x)) >> Id.map(magnitude, law(s));
            let small = Id.map(t => t <= next(k), size) >> bound;
            let previous = bounded(value, step, law, k, step(s), shrink(magnitude(x), k, small));
            Id.reverse(law(s)) >> Id.map(shift, previous)
        }
    }
}

## If every `step` exactly halves the integer `value`, its value at `seed` must be zero. The proof uses
## the initial magnitude as a bound.
pub fn descend[A: Type@<0>](
    value: A -> Int, step: A -> A, law: (s: A) -> (shift(value(step(s))) ~= value(s)), seed: A
) -> (value(seed) ~= 0) {
    bounded(value, step, law, magnitude(value(seed)), seed, measure.reflexive(magnitude(value(seed))))
}

fn test_halve_signed() -> Bool {
    if half(-6) == -3 { if half(8) == 4 { half(0) == 0 } else { false } } else { false }
}

fn test_half_rounds_toward_zero() -> Bool {
    if half(-3) == -1 { half(3) == 1 } else { false }
}

fn test_shift_product() -> Bool {
    if shift(-3 * 5) == -30 { shift(-3 * -5) == -3 * shift(-5) } else { false }
}
