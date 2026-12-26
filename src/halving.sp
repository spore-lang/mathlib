import integer;
import measure;

infixr:30 ">>" = Id.compose;
static zero: Nat = Nat.Zero {};
fn next(n: Nat) -> Nat { Nat.Succ { previous: n } }

fn twice(n: Nat) -> Nat {
    Nat.induct(_ => Nat, zero, (_, t) => next(next(t)), n)
}

# 正数与负数分别按绝对值移一位。负数构造器的下标比绝对值少一。
pub fn shift(x: Int) -> Int {
    Int.induct(_ => Int, n => Int.of_nat(twice(n)), k => Int.neg_succ(next(twice(k))), x)
}

static magnitude = integer.magnitude;

fn twice_sum(n: Nat) -> (twice(n) ~= n + n) {
    Nat.induct(k => twice(k) ~= k + k, refl(zero),
        (k, ih) => Id.map(x => next(next(x)), ih) >> Id.map(next, Id.reverse(measure.next_left(k, k))), n)
}

pub fn double(x: Int) -> (shift(x) ~= x + x) {
    Int.induct(y => shift(y) ~= y + y,
        n => Id.map(Int.of_nat, twice_sum(n)),
        k => Id.map(n => Int.neg_succ(next(n)), twice_sum(k)), x)
}

fn shift_size(x: Int) -> (magnitude(shift(x)) ~= twice(magnitude(x))) {
    Int.induct(y => magnitude(shift(y)) ~= twice(magnitude(y)),
        n => refl(twice(n)), k => refl(twice(next(k))), x)
}

fn negate(x: Int) -> (shift(Int.negate(x)) ~= Int.negate(shift(x))) {
    Int.induct(y => shift(Int.negate(y)) ~= Int.negate(shift(y)),
        n => match n {
            Nat.Zero {} => refl(0),
            Nat.Succ { previous: let k } => refl(Int.neg_succ(next(twice(k))))
        },
        k => refl(Int.of_nat(twice(next(k)))), x)
}

fn plus(a: Nat, b: Nat) -> (twice(a + b) ~= twice(a) + twice(b)) {
    Nat.induct(k => twice(a + k) ~= twice(a) + twice(k), refl(twice(a)),
        (_, ih) => Id.map(x => next(next(x)), ih), b)
}

fn mixed(a: Nat, b: Nat) -> (
    shift(Int.of_nat(a) + Int.neg_succ(b)) ~= shift(Int.of_nat(a)) + shift(Int.neg_succ(b))
) {
    match a {
        Nat.Zero {} => refl(shift(Int.neg_succ(b))),
        Nat.Succ { previous: let m } => match b {
            Nat.Zero {} => refl(shift(Int.of_nat(m))),
            Nat.Succ { previous: let k } => mixed(m, k)
        }
    }
}

fn negatives(a: Nat, b: Nat) -> (
    shift(Int.neg_succ(a) + Int.neg_succ(b)) ~= shift(Int.neg_succ(a)) + shift(Int.neg_succ(b))
) {
    let left = measure.next_left(twice(a), twice(b));
    Id.map(x => Int.neg_succ(next(next(x))), Id.map(next, plus(a, b)) >> Id.reverse(left))
}

pub fn add(x: Int, y: Int) -> (shift(x + y) ~= shift(x) + shift(y)) {
    Int.induct(a => shift(a + y) ~= shift(a) + shift(y),
        a => Int.induct(b => shift(Int.of_nat(a) + b) ~= shift(Int.of_nat(a)) + shift(b),
            b => Id.map(Int.of_nat, plus(a, b)), b => mixed(a, b), y),
        a => Int.induct(b => shift(Int.neg_succ(a) + b) ~= shift(Int.neg_succ(a)) + shift(b),
            b => mixed(b, a), b => negatives(a, b), y), x)
}

fn positive_product(n: Nat, y: Int) -> (shift(Int.of_nat(n) * y) ~= Int.of_nat(n) * shift(y)) {
    Nat.induct(k => shift(Int.of_nat(k) * y) ~= Int.of_nat(k) * shift(y), refl(0),
        (k, ih) => add(Int.of_nat(k) * y, y) >> Id.map(t => t + shift(y), ih), n)
}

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

# 奇数向零取整；restore 的前提排除这种情况。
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

# 若每个状态的整数读数都是后继状态读数的两倍，读数只能为零。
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
