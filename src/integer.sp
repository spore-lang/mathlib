@doc.module("Parity of signed integers, Boolean arithmetic modulo two, and squares as natural numbers.")

import int_add;
import monoid;

# 取整数最低位。负数的构造参数 k 表示 -(k+1)。
infixr:30 ">>" = Id.compose;

open fn flip(x: Bool) -> Bool { if x { false } else { true } }

## Returns true exactly when the two bits differ. This is addition modulo two.
pub open fn xor(a: Bool, b: Bool) -> Bool { if b { flip(a) } else { a } }

fn cancel(a: Bool) -> (flip(flip(a)) ~= a) {
    match a { Bool.True {} => refl(true), Bool.False {} => refl(false) }
}

fn flip_right(a: Bool, b: Bool) -> (flip(xor(a, b)) ~= xor(a, flip(b))) {
    match b { Bool.True {} => cancel(a), Bool.False {} => refl(flip(a)) }
}

fn flip_both(a: Bool, b: Bool) -> (xor(a, b) ~= xor(flip(a), flip(b))) {
    match b { Bool.True {} => refl(flip(a)), Bool.False {} => Id.reverse(cancel(a)) }
}

## Exchanging the two inputs of `xor` preserves the result.
pub fn xor_comm(a: Bool, b: Bool) -> (xor(a, b) ~= xor(b, a)) {
    match a {
        Bool.False {} => match b { Bool.False {} => refl(false), Bool.True {} => refl(true) },
        Bool.True {} => match b { Bool.False {} => refl(true), Bool.True {} => refl(false) }
    }
}

## Boolean addition modulo two, with `false` as identity.
pub open static xor_monoid = monoid.Monoid[Bool] {
    unit: false, join: xor, left: x => xor_comm(false, x), right: x => refl(x),
    assoc: (x, y, z) => match z {
        Bool.False {} => refl(xor(x, y)),
        Bool.True {} => flip_right(x, y)
    }
};

fn low(n: Nat) -> Bool { Nat.induct(_ => Bool, false, (_, b) => flip(b), n) }

## Tests whether an integer is odd. For example, `odd(-3)` is true.
pub fn odd(x: Int) -> Bool {
    Int.induct(_ => Bool, low, k => flip(low(k)), x)
}

fn sum(a: Nat, b: Nat) -> (low(a + b) ~= xor(low(a), low(b))) {
    Nat.induct(k => low(a + k) ~= xor(low(a), low(k)), refl(low(a)),
        (k, ih) => Id.map(flip, ih) >> flip_right(low(a), low(k)), b)
}

# 同时去掉正负各一单位，和不变，两者的最低位同时翻转。
fn mixed(a: Nat, b: Nat) -> (
    odd(Int.of_nat(a) + Int.neg_succ(b)) ~= xor(low(a), flip(low(b)))
) {
    match a {
        Nat.Zero {} => Id.reverse(xor_comm(false, flip(low(b)))),
        Nat.Succ { previous: let m } => match b {
            Nat.Zero {} => Id.reverse(cancel(low(m))),
            Nat.Succ { previous: let k } => mixed(m, k) >> flip_both(low(m), flip(low(k)))
        }
    }
}

fn negatives(a: Nat, b: Nat) -> (
    odd(Int.neg_succ(a) + Int.neg_succ(b)) ~= xor(flip(low(a)), flip(low(b)))
) {
    cancel(low(a + b)) >> sum(a, b) >> flip_both(low(a), low(b))
}

## The parity of an integer sum is the exclusive or of the two parities.
pub fn add(x: Int, y: Int) -> (odd(x + y) ~= xor(odd(x), odd(y))) {
    Int.induct(a => odd(a + y) ~= xor(odd(a), odd(y)),
        a => Int.induct(b => odd(Int.of_nat(a) + b) ~= xor(low(a), odd(b)),
            b => sum(a, b), b => mixed(a, b), y),
        a => Int.induct(b => odd(Int.neg_succ(a) + b) ~= xor(flip(low(a)), odd(b)),
            b => mixed(b, a) >> xor_comm(low(b), flip(low(a))), b => negatives(a, b), y),
        x)
}

## The additive homomorphism from integers to bits given by `odd`.
pub open static parity = monoid.Hom[Int, Bool, int_add.addition, xor_monoid] {
    apply: odd, unit: refl(false), join: add
};

## Every bit is its own inverse under exclusive or.
pub open static xor_inverses = monoid.Inverses[Bool, xor_monoid] {
    inv: b => b, left: b => Bool.induct(x => xor(x, x) ~= false, refl(false), refl(false), b)
};

## The sum of two copies of any integer is even.
pub fn double(x: Int) -> (odd(x + x) ~= false) {
    add(x, x) >> xor_inverses.left(odd(x))
}

open fn next(n: Nat) -> Nat { Nat.Succ { previous: n } }

## Returns the absolute value as a natural number. For `Int.neg_succ(k)` it is `k + 1`.
pub open fn magnitude(x: Int) -> Nat { Int.induct(_ => Nat, n => n, next, x) }

## Squares the magnitude of an integer and returns a natural number.
pub open fn square(x: Int) -> Nat { magnitude(x) * magnitude(x) }

## Adding two to a natural number does not change its parity after conversion to an integer.
pub fn period(n: Nat) -> (odd(Int.of_nat(next(next(n)))) ~= odd(Int.of_nat(n))) {
    cancel(low(n))
}

fn nonzero[A: Type@<0>](n: Nat, h: next(n) ~= Nat.Zero {}) -> A {
    Id.transport[Nat, next(n), Nat.Zero {}](
        x => match x { Nat.Zero {} => A, Nat.Succ { ... } => Unit }, h, ())
}

## One is not zero in the integers. This supplies the nontriviality hypothesis for dimension bounds.
pub fn one_ne_zero(h: 1 ~= 0) -> Empty {
    nonzero(Nat.Zero {}, Id.map(magnitude, h))
}

## An integer whose square is zero must itself be zero.
pub fn square_zero(x: Int, h: square(x) ~= Nat.Zero {}) -> (x ~= 0) {
    Int.induct(y => (square(y) ~= Nat.Zero {}) -> (y ~= 0),
        n => match n {
            Nat.Zero {} => _ => refl(0),
            Nat.Succ { previous: let k } => p => nonzero(next(k) * k + k, p)
        },
        k => p => nonzero(next(k) * k + k, p),
        x)(h)
}

## An integer and its additive inverse have the same parity.
pub fn opposite(x: Int) -> (odd(Int.negate(x)) ~= odd(x)) {
    monoid.map_inverse(parity, int_add.opposites, xor_inverses, x)
}

fn toggle(a: Bool, b: Bool) -> (
    xor(if a { b } else { false }, b) ~= (if flip(a) { b } else { false })
) {
    match a {
        Bool.True {} => match b { Bool.True {} => refl(false), Bool.False {} => refl(false) },
        Bool.False {} => match b { Bool.True {} => refl(true), Bool.False {} => refl(false) }
    }
}

fn positive_product(n: Nat, y: Int) -> (
    odd(Int.of_nat(n) * y) ~= (if low(n) { odd(y) } else { false })
) {
    Nat.induct(k => odd(Int.of_nat(k) * y) ~= (if low(k) { odd(y) } else { false }),
        refl(false), (k, ih) =>
            add(Int.of_nat(k) * y, y) >> Id.map(b => xor(b, odd(y)), ih) >> toggle(low(k), odd(y)), n)
}

## An integer product is odd exactly when both factors are odd.
pub fn product(x: Int, y: Int) -> (odd(x * y) ~= (if odd(x) { odd(y) } else { false })) {
    Int.induct(z => odd(z * y) ~= (if odd(z) { odd(y) } else { false }),
        n => positive_product(n, y),
        k => opposite(Int.of_nat(next(k)) * y) >> positive_product(next(k), y), x)
}

## Encodes `false` as integer zero and `true` as integer one.
pub open fn bit(x: Bool) -> Int { if x { 1 } else { 0 } }

## Taking the parity of an encoded bit recovers the bit.
pub fn odd_bit(x: Bool) -> (odd(bit(x)) ~= x) {
    match x { Bool.True {} => refl(true), Bool.False {} => refl(false) }
}

## Adding an even integer leaves the parity of the other summand unchanged.
pub fn add_even(x: Int, y: Int, h: odd(y) ~= false) -> (odd(x + y) ~= odd(x)) {
    add(x, y) >> Id.map(b => xor(odd(x), b), h)
}

## The square of an encoded bit is its natural-number indicator, either zero or one.
pub fn square_bit(b: Bool) -> (square(bit(b)) ~= (if b { next(Nat.Zero {}) } else { Nat.Zero {} })) {
    match b { Bool.False {} => refl(Nat.Zero {}), Bool.True {} => refl(next(Nat.Zero {})) }
}

fn test_negative_square() -> Bool { Int.of_nat(square(-3)) == 9 }

fn test_signed_sums() -> Bool {
    if odd(-3 + 2) { if odd(-3 + -5) { false } else { odd(4 + -7) } } else { false }
}
