@doc.module("Natural powers in a monoid and signed powers in a group, written in multiplicative order.")

import equality;
import finite;
import fold;
import int_add;
import monoid;

infixr:30 ">>" = Id.compose;

## Multiplies `n` copies of `x` from left to right. Exponent zero gives the identity.
pub open fn pow[A: Type@<0>](m: monoid.Monoid[A], x: A, n: Nat) -> A {
    Nat.induct(_ => A, m.unit, (_, p) => m.join(p, x), n)
}

## Every natural power of the identity is the identity, including the zeroth power.
pub fn unit[A: Type@<0>](m: monoid.Monoid[A], n: Nat) -> (pow(m, m.unit, n) ~= m.unit) {
    Nat.induct(k => pow(m, m.unit, k) ~= m.unit, refl(m.unit), (k, ih) => m.right(pow(m, m.unit, k)) >> ih, n)
}

## Raising an element to the first power returns the element.
pub fn one[A: Type@<0>](m: monoid.Monoid[A], x: A) -> (pow(m, x, finite.one) ~= x) {
    m.left(x)
}

## The second power is the product of two copies of the base.
pub fn square[A: Type@<0>](m: monoid.Monoid[A], x: A) -> (
    pow(m, x, finite.next(finite.one)) ~= m.join(x, x)
) {
    Id.map(t => m.join(t, x), one(m, x))
}

## Splits a power at the sum of two exponents, without assuming commutativity.
pub fn add[A: Type@<0>](m: monoid.Monoid[A], x: A, a: Nat, b: Nat) -> (
    pow(m, x, a + b) ~= m.join(pow(m, x, a), pow(m, x, b))
) {
    let p = pow(m, x, a);
    Nat.induct(k => pow(m, x, a + k) ~= m.join(p, pow(m, x, k)), Id.reverse(m.right(p)),
        (k, ih) => Id.map(t => m.join(t, x), ih) >> m.assoc(p, pow(m, x, k), x), b)
}

## Raising the `a`-th power to the `b`-th power multiplies the exponents.
pub fn mul[A: Type@<0>](m: monoid.Monoid[A], x: A, a: Nat, b: Nat) -> (
    pow(m, x, a * b) ~= pow(m, pow(m, x, a), b)
) {
    Nat.induct(k => pow(m, x, a * k) ~= pow(m, pow(m, x, a), k), refl(m.unit),
        (k, ih) => add(m, x, a * k, a) >> Id.map(t => m.join(t, pow(m, x, a)), ih), b)
}

## A monoid homomorphism preserves every natural power, including the zeroth.
pub fn map[A: Type@<0>, B: Type@<0>, m: monoid.Monoid[A], n: monoid.Monoid[B]](
    h: monoid.Hom[A, B, m, n], x: A, k: Nat
) -> (h.apply(pow(m, x, k)) ~= pow(n, h.apply(x), k)) {
    Nat.induct(i => h.apply(pow(m, x, i)) ~= pow(n, h.apply(x), i), h.unit,
        (i, ih) => h.join(pow(m, x, i), x) >> Id.map(t => n.join(t, h.apply(x)), ih), k)
}

## An element commuting with `y` also commutes with every natural power of `y`.
pub fn commute[A: Type@<0>](
    m: monoid.Monoid[A], x: A, y: A, swap: m.join(x, y) ~= m.join(y, x), n: Nat
) -> (m.join(x, pow(m, y, n)) ~= m.join(pow(m, y, n), x)) {
    Nat.induct(k => m.join(x, pow(m, y, k)) ~= m.join(pow(m, y, k), x),
        m.right(x) >> Id.reverse(m.left(x)),
        (k, ih) => {
            let p = pow(m, y, k);
            Id.reverse(m.assoc(x, p, y)) >> Id.map(t => m.join(t, y), ih) >>
                m.assoc(p, x, y) >> Id.map(t => m.join(p, t), swap) >> Id.reverse(m.assoc(p, y, x))
        }, n)
}

## Multiplying a fixed element once per list entry raises it to the length of the list.
## The monoid need not be commutative, since the element commutes with its own powers.
pub fn constant_product[I: Type@<0>, A: Type@<0>](m: monoid.Monoid[A], xs: List[I], x: A) -> (
    fold.product(m, xs, _ => x) ~= pow(m, x, finite.size(xs))
) {
    List.induct[I](ys => fold.product(m, ys, _ => x) ~= pow(m, x, finite.size(ys)), refl(m.unit),
        (_, tail, ih) => Id.map(t => m.join(x, t), ih) >>
            commute(m, x, x, refl(m.join(x, x)), finite.size(tail)), xs)
}

## Splits a power of a product when the two factors commute, even in a noncommutative monoid.
pub fn product[A: Type@<0>](
    m: monoid.Monoid[A], x: A, y: A, swap: m.join(x, y) ~= m.join(y, x), n: Nat
) -> (pow(m, m.join(x, y), n) ~= m.join(pow(m, x, n), pow(m, y, n))) {
    let xy = m.join(x, y);
    Nat.induct(k => pow(m, xy, k) ~= m.join(pow(m, x, k), pow(m, y, k)),
        Id.reverse(m.left(m.unit)),
        (k, ih) => {
            let a = pow(m, x, k);
            let b = pow(m, y, k);
            let move = m.assoc(a, b, x) >> Id.map(t => m.join(a, t), Id.reverse(commute(m, x, y, swap, k))) >>
                Id.reverse(m.assoc(a, x, b));
            Id.map(t => m.join(t, xy), ih) >> Id.reverse(m.assoc(m.join(a, b), x, y)) >>
                Id.map(t => m.join(t, y), move) >> m.assoc(m.join(a, x), b, y)
        }, n)
}

## Negative exponents invert the power of the magnitude. In an additive group this is integer scaling.
pub open fn signed[A: Type@<0>, m: monoid.Monoid[A]](g: monoid.Inverses[A, m], x: A, n: Int) -> A {
    Int.induct(_ => A, k => pow(m, x, k), k => g.inv(pow(m, x, finite.next(k))), n)
}

fn back[A: Type@<0>, m: monoid.Monoid[A]](g: monoid.Inverses[A, m], x: A, k: Nat) -> (
    m.join(g.inv(pow(m, x, finite.next(k))), x) ~= g.inv(pow(m, x, k))
) {
    let p = pow(m, x, k);
    let flip = Id.map(g.inv, Id.reverse(commute(m, x, x, refl(m.join(x, x)), k))) >>
        monoid.inverse_product(g, x, p);
    Id.map(t => m.join(t, x), flip) >> m.assoc(g.inv(p), g.inv(x), x) >>
        Id.map(t => m.join(g.inv(p), t), g.left(x)) >> m.right(g.inv(p))
}

## Increasing a signed exponent by one appends one factor, including the step from minus one to zero.
pub fn signed_next[A: Type@<0>, m: monoid.Monoid[A]](g: monoid.Inverses[A, m], x: A, n: Int) -> (
    signed(g, x, n + 1) ~= m.join(signed(g, x, n), x)
) {
    Int.induct(i => signed(g, x, i + 1) ~= m.join(signed(g, x, i), x),
        k => refl(pow(m, x, finite.next(k))),
        k => match k {
            Nat.Zero {} => Id.reverse(Id.map(t => m.join(g.inv(t), x), one(m, x)) >> g.left(x)),
            Nat.Succ { previous: let j } => Id.reverse(back(g, x, finite.next(j)))
        }, n)
}

# One recurrence handles both addition of exponents and uniqueness of the extension.
fn iterate[A: Type@<0>, m: monoid.Monoid[A]](
    g: monoid.Inverses[A, m], x: A, f: Int -> A, a: A, base: f(0) ~= a,
    step: (k: Int) -> (f(k + 1) ~= m.join(f(k), x)), n: Int
) -> (f(n) ~= m.join(a, signed(g, x, n))) {
    let law = (k: Int) => f(k) ~= m.join(a, signed(g, x, k));
    let right = (k: Int) => m.assoc(a, signed(g, x, k), x) >>
        Id.map(t => m.join(a, t), Id.reverse(signed_next(g, x, k)));
    int_add.induct(law, base >> Id.reverse(m.right(a)),
        (k, ih) => step(k) >> Id.map(t => m.join(t, x), ih) >> right(k),
        (k, ih) => monoid.cancel_right(g, x, f(k), m.join(a, signed(g, x, k)),
            Id.reverse(step(k)) >> ih >> Id.reverse(right(k))), n)
}

## Splits a power at the sum of any two signed exponents, including cancellation across zero.
pub fn signed_add[A: Type@<0>, m: monoid.Monoid[A]](
    g: monoid.Inverses[A, m], x: A, a: Int, b: Int
) -> (signed(g, x, a + b) ~= m.join(signed(g, x, a), signed(g, x, b))) {
    let p = (i: Int) => signed(g, x, i);
    iterate(g, x, k => p(a + k), p(a), Id.map(p, int_add.zero_right(a)),
        k => Id.map(p, Id.reverse(int_add.add_one(a, k))) >> signed_next(g, x, a + k), b)
}

## The homomorphism from integer addition that sends one to `x`.
pub open fn extend[A: Type@<0>, m: monoid.Monoid[A]](
    g: monoid.Inverses[A, m], x: A
) -> monoid.Hom[Int, A, int_add.addition, m] {
    monoid.Hom[Int, A, int_add.addition, m] {
        apply: n => signed(g, x, n), unit: refl(m.unit), join: (a, b) => signed_add(g, x, a, b)
    }
}

## A homomorphism out of integer addition is determined pointwise by its value at one.
pub fn unique[A: Type@<0>, m: monoid.Monoid[A]](
    g: monoid.Inverses[A, m], h: monoid.Hom[Int, A, int_add.addition, m], n: Int
) -> (h.apply(n) ~= signed(g, h.apply(1), n)) {
    iterate(g, h.apply(1), h.apply, m.unit, h.unit, k => h.join(k, 1), n) >>
        m.left(signed(g, h.apply(1), n))
}

## Homomorphisms between groups preserve signed powers without a separate inverse hypothesis.
pub fn map_signed[A: Type@<0>, B: Type@<0>, m: monoid.Monoid[A], n: monoid.Monoid[B]](
    h: monoid.Hom[A, B, m, n], g: monoid.Inverses[A, m], t: monoid.Inverses[B, n], x: A, k: Int
) -> (h.apply(signed(g, x, k)) ~= signed(t, h.apply(x), k)) {
    Int.induct(i => h.apply(signed(g, x, i)) ~= signed(t, h.apply(x), i),
        i => map(h, x, i),
        i => monoid.map_inverse(h, g, t, pow(m, x, finite.next(i))) >>
            Id.map(t.inv, map(h, x, finite.next(i))), k)
}

## Negating an integer exponent inverts the resulting power.
pub fn signed_neg[A: Type@<0>, m: monoid.Monoid[A]](g: monoid.Inverses[A, m], x: A, n: Int) -> (
    signed(g, x, Int.negate(n)) ~= g.inv(signed(g, x, n))
) {
    monoid.map_inverse(extend(g, x), int_add.opposites, g, n)
}

## Taking the `b`-th power and then the `a`-th gives the power with signed exponent `a * b`.
pub fn signed_mul[A: Type@<0>, m: monoid.Monoid[A]](
    g: monoid.Inverses[A, m], x: A, a: Int, b: Int
) -> (signed(g, x, a * b) ~= signed(g, signed(g, x, b), a)) {
    map_signed(extend(g, x), int_add.opposites, g, b, a)
}

## A signed power distributes over a product of two commuting elements in any group.
pub fn signed_product[A: Type@<0>, m: monoid.Monoid[A]](
    g: monoid.Inverses[A, m], x: A, y: A, swap: m.join(x, y) ~= m.join(y, x), k: Int
) -> (signed(g, m.join(x, y), k) ~= m.join(signed(g, x, k), signed(g, y, k))) {
    Int.induct(i => signed(g, m.join(x, y), i) ~= m.join(signed(g, x, i), signed(g, y, i)),
        n => product(m, x, y, swap, n),
        i => {
            let n = finite.next(i);
            let reverse = Id.map(t => pow(m, t, n), swap) >> product(m, y, x, Id.reverse(swap), n);
            Id.map(g.inv, reverse) >> monoid.inverse_product(g, pow(m, y, n), pow(m, x, n))
        }, k)
}

fn test_signed_scaling() -> Bool {
    let times = extend(int_add.opposites, -3);
    if (times.apply(-2) == 6, times.apply(0) == 0) { times.apply(2) == -6 } else { false }
}

fn test_list_power() -> Bool {
    let words = monoid.lists[Int]();
    let twice = pow(words, [1, -1], finite.next(finite.one));
    equality.lists(equality.integers).same(twice, [1, -1, 1, -1])
}
