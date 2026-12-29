@doc.module("The additive group of signed integers, including sums that cross zero.")

import finite;
import measure;
import monoid;

infixr:30 ">>" = Id.compose;

static next = finite.next;
static zero = finite.zero;

## Exchanges the summands in an integer sum, including summands of opposite signs.
pub fn comm(x: Int, y: Int) -> (x + y ~= y + x) {
    Int.induct(a => a + y ~= y + a,
        a => Int.induct(b => Int.of_nat(a) + b ~= b + Int.of_nat(a),
            b => Id.map(Int.of_nat, measure.swap(a, b)), b => refl(Int.of_nat(a) + Int.neg_succ(b)), y),
        a => Int.induct(b => Int.neg_succ(a) + b ~= b + Int.neg_succ(a),
            b => refl(Int.neg_succ(a) + Int.of_nat(b)),
            b => Id.map(k => Int.neg_succ(next(k)), measure.swap(a, b)), y), x)
}

## Adding zero on the right leaves the integer unchanged.
pub fn zero_right(x: Int) -> (x + 0 ~= x) {
    Int.induct(a => a + 0 ~= a, n => refl(Int.of_nat(n)), k => refl(Int.neg_succ(k)), x)
}

## Adding zero on the left leaves the integer unchanged.
pub fn zero_left(x: Int) -> (0 + x ~= x) { comm(0, x) >> zero_right(x) }

# 异号相加时，消去一对正负单位不会改变和。先处理增加正项的情形。
fn mixed(a: Nat, b: Nat) -> (
    (Int.of_nat(a) + Int.neg_succ(b)) + 1 ~= Int.of_nat(next(a)) + Int.neg_succ(b)
) {
    match a {
        Nat.Zero {} => refl(Int.neg_succ(b) + 1),
        Nat.Succ { previous: let m } => match b {
            Nat.Zero {} => refl(Int.of_nat(next(m))),
            Nat.Succ { previous: let k } => mixed(m, k)
        }
    }
}

## Moves the final increment in `(x + y) + 1` onto the second summand.
pub fn add_one(x: Int, y: Int) -> ((x + y) + 1 ~= x + (y + 1)) {
    Int.induct(a => (a + y) + 1 ~= a + (y + 1),
        a => Int.induct(b => (Int.of_nat(a) + b) + 1 ~= Int.of_nat(a) + (b + 1),
            b => refl(Int.of_nat(next(a + b))),
            b => match b {
                Nat.Zero {} => mixed(a, zero),
                Nat.Succ { previous: let k } => mixed(a, next(k))
            }, y),
        a => Int.induct(b => (Int.neg_succ(a) + b) + 1 ~= Int.neg_succ(a) + (b + 1),
            b => mixed(b, a),
            b => match b {
                Nat.Zero {} => refl(Int.neg_succ(a)),
                Nat.Succ { previous: let k } => refl(Int.neg_succ(next(a + k)))
            }, y), x)
}

fn previous(x: Int) -> ((x + 1) + -1 ~= x) {
    Int.induct(a => (a + 1) + -1 ~= a,
        n => refl(Int.of_nat(n)), k => match k {
            Nat.Zero {} => refl(-1),
            Nat.Succ { previous: let n } => refl(Int.neg_succ(next(n)))
        }, x)
}

fn unstep(x: Int, y: Int, h: x + 1 ~= y + 1) -> (x ~= y) {
    Id.reverse(previous(x)) >> Id.map(a => a + -1, h) >> previous(y)
}

# 对第三项加一只会让括号两边同时加一，所以也能从 z + 1 倒推到 z。
fn advance(x: Int, y: Int, z: Int) -> ((x + (y + z)) + 1 ~= x + (y + (z + 1))) {
    add_one(x, y + z) >> Id.map(a => x + a, add_one(y, z))
}

fn back(x: Int, y: Int, z: Int, ih: (x + y) + (z + 1) ~= x + (y + (z + 1))) -> (
    (x + y) + z ~= x + (y + z)
) {
    unstep((x + y) + z, x + (y + z), add_one(x + y, z) >> ih >> Id.reverse(advance(x, y, z)))
}

## Proves a property at every integer by stepping from zero in both directions.
pub fn induct(
    p: Int -> Type@<0>, base: p(0),
    up: (x: Int, h: p(x)) -> p(x + 1), down: (x: Int, h: p(x + 1)) -> p(x), n: Int
) -> p(n) {
    Int.induct(p,
        a => Nat.induct(k => p(Int.of_nat(k)), base, (k, ih) => up(Int.of_nat(k), ih), a),
        a => Nat.induct(k => p(Int.neg_succ(k)), down(-1, base),
            (k, ih) => down(Int.neg_succ(next(k)), ih), a), n)
}

## Reassociates an integer sum. The proof starts at zero and steps up for nonnegative `z`
## or down for negative `z`.
pub fn assoc(x: Int, y: Int, z: Int) -> ((x + y) + z ~= x + (y + z)) {
    let base = zero_right(x + y) >> Id.map(a => x + a, Id.reverse(zero_right(y)));
    let law = (a: Int) => (x + y) + a ~= x + (y + a);
    # Keep this induction separate: sharing step callbacks with group powers creates a false cycle on alpha.2.
    Int.induct(law,
        n => Nat.induct(k => law(Int.of_nat(k)), base, (k, ih) =>
            Id.reverse(add_one(x + y, Int.of_nat(k))) >>
                Id.map(a => a + 1, ih) >> advance(x, y, Int.of_nat(k)), n),
        n => Nat.induct(k => law(Int.neg_succ(k)), back(x, y, -1, base),
            (k, ih) => back(x, y, Int.neg_succ(next(k)), ih), n), z)
}

## Integer addition as a monoid with identity zero. Use `comm` when reordering terms.
pub open static addition = monoid.Monoid[Int] {
    unit: 0, join: Int.add, left: zero_left, right: zero_right, assoc: assoc
};

fn cancel(n: Nat) -> (Int.of_nat(next(n)) + Int.neg_succ(n) ~= 0) {
    Nat.induct(k => Int.of_nat(next(k)) + Int.neg_succ(k) ~= 0, refl(0), (_, ih) => ih, n)
}

## Adding `Int.negate(x)` to `x` gives zero.
pub fn inverse(x: Int) -> (x + Int.negate(x) ~= 0) {
    Int.induct(a => a + Int.negate(a) ~= 0,
        n => match n { Nat.Zero {} => refl(0), Nat.Succ { previous: let k } => cancel(k) },
        cancel, x)
}

## Supplies the additive inverses for `addition` using integer negation.
pub open static opposites = monoid.Inverses[Int, addition] {
    inv: Int.negate, left: x => comm(Int.negate(x), x) >> inverse(x)
};

fn test_cross_zero() -> Bool {
    let plus = addition.join;
    let debt = plus(-5, 3);
    if (debt == -2, opposites.inv(debt) == 2) { plus(debt, opposites.inv(debt)) == addition.unit } else { false }
}
