@doc.module("Order on signed integers and bounds for sums, differences, and squares.")

import finite;
import measure;

open static next = finite.next;

# measure 用命题与 true 的恒等表示自然数界，整数接口沿用内置的 when。
fn as_true(b: Bool, h: when (b)) -> (b ~= true) {
    match b { Bool.True {} => refl(true), Bool.False {} => match h {} }
}

fn holds(b: Bool, h: b ~= true) -> when (b) {
    Id.transport[Bool, true, b](x => when (x), Id.reverse(h), ())
}

fn nat_refl(n: Nat) -> when (n <= n) { holds(n <= n, measure.reflexive(n)) }

## Every integer is at most itself.
pub fn reflexive(a: Int) -> when (a <= a) {
    Int.induct(x => when (x <= x), nat_refl, nat_refl, a)
}

fn nat_trans(a: Nat, b: Nat, c: Nat, ab: when (a <= b), bc: when (b <= c)) -> when (a <= c) {
    holds(a <= c, measure.trans(a, b, c, as_true(a <= b, ab), as_true(b <= c, bc)))
}

fn chain(a: Int, b: Int, c: Int) -> Type { when (a <= b) -> when (b <= c) -> when (a <= c) }

## Chains `a <= b` and `b <= c` to prove `a <= c`.
pub fn trans(a: Int, b: Int, c: Int, ab: when (a <= b), bc: when (b <= c)) -> when (a <= c) {
    Int.induct(x => chain(x, b, c),
        x => Int.induct(y => chain(Int.of_nat(x), y, c),
            y => Int.induct(z => chain(Int.of_nat(x), Int.of_nat(y), z),
                z => p => q => nat_trans(x, y, z, p, q), _ => _ => q => match q {}, c),
            _ => p => _ => match p {}, b),
        x => Int.induct(y => chain(Int.neg_succ(x), y, c),
            y => Int.induct(z => chain(Int.neg_succ(x), Int.of_nat(y), z),
                _ => _ => _ => (), _ => _ => q => match q {}, c),
            y => Int.induct(z => chain(Int.neg_succ(x), Int.neg_succ(y), z),
                _ => _ => _ => (), z => p => q => nat_trans(z, y, x, q, p), c), b),
        a)(ab)(bc)
}

fn reverse_nat(x: Nat, y: Nat) -> ((when (x <= y) -> Empty) -> when (y <= x)) {
    match y {
        Nat.Zero {} => _ => (),
        Nat.Succ { previous: let b } => match x {
            Nat.Zero {} => h => match h(()) {},
            Nat.Succ { previous: let a } => reverse_nat(a, b),
        },
    }
}

## A refutation of `x <= y` gives a proof of `y <= x`.
pub fn of_not_le(x: Int, y: Int, no: when (x <= y) -> Empty) -> when (y <= x) {
    Int.induct(a => (when (a <= y) -> Empty) -> when (y <= a),
        a => Int.induct(b => (when (Int.of_nat(a) <= b) -> Empty) -> when (b <= Int.of_nat(a)),
            b => reverse_nat(a, b), _ => _ => (), y),
        a => Int.induct(b => (when (Int.neg_succ(a) <= b) -> Empty) -> when (b <= Int.neg_succ(a)),
            _ => h => match h(()) {}, b => reverse_nat(b, a), y), x)(no)
}

fn opposite(a: Int, b: Int) -> Type { when (a <= b) -> when (-b <= -a) }

## Negating both sides of `a <= b` reverses the inequality to `-b <= -a`.
pub fn negate_bound(a: Int, b: Int, ab: when (a <= b)) -> when (-b <= -a) {
    Int.induct(x => opposite(x, b),
        x => Int.induct(y => opposite(Int.of_nat(x), y),
            y => match x {
                Nat.Zero {} => match y { Nat.Zero {} => _ => (), Nat.Succ { ... } => _ => () },
                Nat.Succ { ... } => match y {
                    Nat.Zero {} => p => match p {},
                    Nat.Succ { ... } => p => p
                }
            },
            _ => p => match p {}, b),
        x => Int.induct(y => opposite(Int.neg_succ(x), y),
            y => match y { Nat.Zero {} => _ => (), Nat.Succ { ... } => _ => () },
            _ => p => p, b), a)(ab)
}

fn cancel(n: Nat) -> (Int.of_nat(next(n)) + Int.neg_succ(n) ~= 0) {
    Nat.induct(i => Int.of_nat(next(i)) + Int.neg_succ(i) ~= 0,
        refl(0), (_, previous) => previous, n)
}

## Subtracting an integer from itself gives zero.
pub fn subtract_self(a: Int) -> (a - a ~= 0) {
    Int.induct(x => x - x ~= 0,
        n => match n { Nat.Zero {} => refl(0), Nat.Succ { previous: let k } => cancel(k) },
        cancel, a)
}

# 异号相加时逐个抵消。和不小于负项，也不大于非负项。
fn mixed(p: Nat, n: Nat) -> Int { Int.of_nat(p) + Int.neg_succ(n) }

fn nat_step(a: Nat) -> when (a <= next(a)) { holds(a <= next(a), measure.grow(a, a, measure.reflexive(a))) }

fn lower(p: Nat, n: Nat) -> when (Int.neg_succ(n) <= mixed(p, n)) {
    match p {
        Nat.Zero {} => nat_refl(n),
        Nat.Succ { previous: let a } => match n {
            Nat.Zero {} => (),
            Nat.Succ { previous: let b } =>
                trans(Int.neg_succ(n), Int.neg_succ(b), mixed(a, b), nat_step(b), lower(a, b))
        }
    }
}

fn upper(p: Nat, n: Nat) -> when (mixed(p, n) <= Int.of_nat(p)) {
    match p {
        Nat.Zero {} => (),
        Nat.Succ { previous: let a } => match n {
            Nat.Zero {} => nat_step(a),
            Nat.Succ { previous: let b } =>
                trans(mixed(a, b), Int.of_nat(a), Int.of_nat(p), upper(a, b), nat_step(a))
        }
    }
}

fn grow_positive(a: Nat, b: Nat, n: Nat, ab: when (a <= b)) -> when (mixed(a, n) <= mixed(b, n)) {
    match a {
        Nat.Zero {} => lower(b, n),
        Nat.Succ { previous: let x } => match b {
            Nat.Zero {} => match ab {},
            Nat.Succ { previous: let y } => match n {
                Nat.Zero {} => ab,
                Nat.Succ { previous: let k } => grow_positive(x, y, k, ab)
            }
        }
    }
}

fn grow_negative(a: Nat, b: Nat, p: Nat, ab: when (a <= b)) -> when (mixed(p, b) <= mixed(p, a)) {
    match p {
        Nat.Zero {} => ab,
        Nat.Succ { previous: let k } => match a {
            Nat.Zero {} => match b {
                Nat.Zero {} => nat_refl(k),
                Nat.Succ { previous: let y } => upper(k, y)
            },
            Nat.Succ { previous: let x } => match b {
                Nat.Zero {} => match ab {},
                Nat.Succ { previous: let y } => grow_negative(x, y, k, ab)
            }
        }
    }
}

fn nat_shift(a: Nat, b: Nat, n: Nat, ab: when (a <= b)) -> when (a + n <= b + n) {
    Nat.induct(i => when (a + i <= b + i), ab, (_, previous) => previous, n)
}

fn margin(a: Nat, n: Nat) -> when (n <= a + n) {
    Nat.induct(i => when (i <= a + i), (), (_, previous) => previous, n)
}

fn shift(a: Int, b: Int, c: Int) -> Type { when (a <= b) -> when (a + c <= b + c) }

## Adding the same integer to both sides preserves order, even when the offset is negative.
pub fn translate(a: Int, b: Int, c: Int, ab: when (a <= b)) -> when (a + c <= b + c) {
    Int.induct(x => shift(x, b, c),
        x => Int.induct(y => shift(Int.of_nat(x), y, c),
            y => Int.induct(z => shift(Int.of_nat(x), Int.of_nat(y), z),
                n => p => nat_shift(x, y, n, p), n => p => grow_positive(x, y, n, p), c),
            _ => p => match p {}, b),
        x => Int.induct(y => shift(Int.neg_succ(x), y, c),
            y => Int.induct(z => shift(Int.neg_succ(x), Int.of_nat(y), z),
                n => _ => trans(mixed(n, x), Int.of_nat(n), Int.of_nat(y + n),
                    upper(n, x), margin(y, n)),
                n => _ => trans(Int.neg_succ(next(x + n)), Int.neg_succ(n), mixed(y, n),
                    nat_trans(n, x + n, next(x + n), margin(x, n), nat_step(x + n)),
                    lower(y, n)), c),
            y => Int.induct(z => shift(Int.neg_succ(x), Int.neg_succ(y), z),
                n => p => grow_negative(y, x, n, p), n => p => nat_shift(y, x, n, p), c), b),
        a)(ab)
}

fn swap(a: Int, b: Int) -> (a + b ~= b + a) {
    Int.induct(x => x + b ~= b + x,
        x => Int.induct(y => Int.of_nat(x) + y ~= y + Int.of_nat(x),
            y => Id.map(Int.of_nat, measure.swap(x, y)), y => refl(mixed(x, y)), b),
        x => Int.induct(y => Int.neg_succ(x) + y ~= y + Int.neg_succ(x),
            y => refl(mixed(y, x)), y => Id.map(z => Int.neg_succ(next(z)), measure.swap(x, y)), b),
        a)
}

## Adds `a <= b` and `c <= d` term by term to obtain `a + c <= b + d`.
pub fn add_bound(a: Int, b: Int, c: Int, d: Int, ab: when (a <= b), cd: when (c <= d)) -> when (a + c <= b + d) {
    let right = Id.transport[Int, d + b, b + d](x => when (b + c <= x), swap(d, b),
        Id.transport[Int, c + b, b + c](x => when (x <= d + b), swap(c, b), translate(c, d, b, cd)));
    trans(a + c, b + c, b + d, translate(a, b, c, ab), right)
}

## An upper bound `a <= b` and a lower bound `d <= c` give `a - c <= b - d`.
pub fn subtract_bound(a: Int, b: Int, c: Int, d: Int, ab: when (a <= b), dc: when (d <= c)) -> when (a - c <= b - d) {
    add_bound(a, b, -c, -d, ab, negate_bound(d, c, dc))
}

## If `b <= a`, the difference `a - b` is nonnegative.
pub fn subtract_nonnegative(a: Int, b: Int, order: when (b <= a)) -> when (0 <= a - b) {
    Id.transport(v => when (v <= a - b), subtract_self(b), subtract_bound(b, a, b, b, order, reflexive(b)))
}

## If `a <= b`, the difference `a - b` is nonpositive.
pub fn subtract_nonpositive(a: Int, b: Int, order: when (a <= b)) -> when (a - b <= 0) {
    Id.transport(v => when (a - b <= v), subtract_self(b), subtract_bound(a, b, b, b, order, reflexive(b)))
}

# 内置整数乘法按第一个因子累加。两侧各取一项，左侧取完后右侧还可加上非负项。
fn multiples(x: Int, y: Int, m: Nat, n: Nat,
    xy: when (x <= y), yz: when (0 <= y), mn: when (m <= n)
) -> when (Int.of_nat(m) * x <= Int.of_nat(n) * y) {
    Nat.induct(j => (i: Nat, p: when (i <= j)) -> when (Int.of_nat(i) * x <= Int.of_nat(j) * y),
        (i, p) => match i { Nat.Zero {} => (), Nat.Succ { ... } => match p {} },
        (j, ih) => (i, p) => match i {
            Nat.Zero {} => add_bound(0, Int.of_nat(j) * y, 0, y, ih(Nat.Zero {}, ()), yz),
            Nat.Succ { previous: let k } => add_bound(
                Int.of_nat(k) * x, Int.of_nat(j) * y, x, y, ih(k, p), xy),
        }, n)(m, mn)
}

fn square_law(a: Int, b: Int) -> Type { when (0 <= a) -> when (a <= b) -> when (a * a <= b * b) }

## Squaring preserves `a <= b` when `0 <= a`. For negative inputs, `-2 <= -1` becomes `4 > 1`.
pub fn square_bound(a: Int, b: Int, az: when (0 <= a), ab: when (a <= b)) -> when (a * a <= b * b) {
    Int.induct(x => square_law(x, b),
        m => Int.induct(y => square_law(Int.of_nat(m), y),
            n => _ => h => multiples(Int.of_nat(m), Int.of_nat(n), m, n, h, (), h),
            _ => _ => bad => match bad {}, b),
        _ => bad => _ => match bad {}, a)(az)(ab)
}

fn check_bound(a: Int, b: Int, _: when (a <= b)) -> Bool { a <= b }

fn test_reverse_and_translate() -> Bool {
    let le = of_not_le(2, -3, h => match h {});
    if check_bound(-7, -2, translate(-3, 2, -4, le)),
    check_bound(-2, 3, negate_bound(-3, 2, le)),
    check_bound(-5, 0, subtract_nonpositive(-3, 2, le)) {
        check_bound(0, 5, subtract_nonnegative(2, -3, le))
    } else { false }
}

fn test_cross_zero() -> Bool {
    let larger = add_bound(-6, -2, 3, 5, (), ());
    let smaller = subtract_bound(-4, 5, 3, -2, (), ());
    if check_bound(-3, 3, larger) { check_bound(-7, 7, smaller) } else { false }
}

fn test_square_at_zero_and_equal_inputs() -> Bool {
    if check_bound(0, 9, square_bound(0, 3, (), ())) {
        check_bound(16, 16, square_bound(4, 4, (), ()))
    } else { false }
}
