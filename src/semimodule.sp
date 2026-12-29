@doc.module("Left semimodules, componentwise products, and finite linear combinations.")

import finite;
import fold;
import monoid;
import ring;
import semiring;

infixr:30 ">>" = Id.compose;

## A left action of a semiring on a commutative additive monoid.
## Neither additive inverses nor commutative scalar multiplication are required.
pub type Left[R: Type@<0>, s: semiring.Semiring[R]] {
    ## The type of vectors.
    pub field V: Type@<0>;
    ## Vector addition, including the zero vector.
    pub field add: monoid.Monoid[V];
    ## Vector addition commutes.
    pub field comm: monoid.Commutative(add);
    ## Multiplies a vector by a scalar on the left.
    pub field scale: (R, V) -> V;
    ## Acting by one fixes every vector.
    pub field one: (v: V) -> (scale(s.mul.unit, v) ~= v);
    ## Acting by `a * b` applies `b` first, then `a`.
    pub field mul: (a: R, b: R, v: V) -> (scale(s.mul.join(a, b), v) ~= scale(a, scale(b, v)));
    ## A zero scalar gives the zero vector.
    pub field zero_scale: (v: V) -> (scale(s.add.unit, v) ~= add.unit);
    ## Scaling the zero vector leaves it zero.
    pub field scale_zero: (a: R) -> (scale(a, add.unit) ~= add.unit);
    ## Adding scalars before acting gives the sum of their actions.
    pub field add_scale: (a: R, b: R, v: V) ->
        (scale(s.add.join(a, b), v) ~= add.join(scale(a, v), scale(b, v)));
    ## Scaling a vector sum scales each summand.
    pub field scale_add: (a: R, v: V, w: V) ->
        (scale(a, add.join(v, w)) ~= add.join(scale(a, v), scale(a, w)));
}

## A semiring acting on itself by left multiplication.
pub open fn regular[R: Type@<0>](s: semiring.Semiring[R]) -> Left[R, s] {
    Left[R, s] {
        V: R, add: s.add, comm: s.comm, scale: s.mul.join, one: s.mul.left, mul: s.mul.assoc,
        zero_scale: s.zero_mul, scale_zero: s.mul_zero, add_scale: s.add_mul, scale_add: s.mul_add
    }
}

## Scaling by a fixed scalar preserves vector addition and zero, even over noncommutative semirings.
pub open fn action[R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], a: R
) -> monoid.Hom[m.V, m.V, m.add, m.add] {
    monoid.Hom[m.V, m.V, m.add, m.add] {
        apply: v => m.scale(a, v), unit: m.scale_zero(a), join: (x, y) => m.scale_add(a, x, y)
    }
}

## Over a ring, scaling by minus one supplies all vector negatives. No separate group data is needed.
pub open fn negatives[R: Type@<0>](r: ring.Ring[R], m: Left[R, r.base]) -> monoid.Inverses[m.V, m.add] {
    let one = r.base.mul.unit;
    let minus = r.negatives.inv(one);
    monoid.Inverses[m.V, m.add] {
        inv: v => m.scale(minus, v),
        left: v => Id.map(t => m.add.join(m.scale(minus, v), t), Id.reverse(m.one(v))) >>
            Id.reverse(m.add_scale(minus, one, v)) >> Id.map(a => m.scale(a, v), r.negatives.left(one)) >>
            m.zero_scale(v)
    }
}

## Pairs of vectors over the same scalars, with both operations defined componentwise.
pub open fn product[R: Type@<0>, s: semiring.Semiring[R]](m: Left[R, s], n: Left[R, s]) -> Left[R, s] {
    let plus = (x: finite.Pair[m.V, n.V], y: finite.Pair[m.V, n.V]) =>
        finite.pair(m.add.join(x.fst, y.fst), n.add.join(x.snd, y.snd));
    let zero = finite.pair(m.add.unit, n.add.unit);
    let sum = monoid.Monoid[finite.Pair[m.V, n.V]] {
        unit: zero, join: plus,
        left: x => finite.pair_equal(plus(zero, x), x, m.add.left(x.fst), n.add.left(x.snd)),
        right: x => finite.pair_equal(plus(x, zero), x, m.add.right(x.fst), n.add.right(x.snd)),
        assoc: (x, y, z) => finite.pair_equal(plus(plus(x, y), z), plus(x, plus(y, z)),
            m.add.assoc(x.fst, y.fst, z.fst), n.add.assoc(x.snd, y.snd, z.snd))
    };
    let act = (a: R, v: finite.Pair[m.V, n.V]) => finite.pair(m.scale(a, v.fst), n.scale(a, v.snd));
    Left[R, s] {
        V: finite.Pair[m.V, n.V], add: sum, scale: act,
        comm: (x, y) => finite.pair_equal(plus(x, y), plus(y, x), m.comm(x.fst, y.fst), n.comm(x.snd, y.snd)),
        one: v => finite.pair_equal(act(s.mul.unit, v), v, m.one(v.fst), n.one(v.snd)),
        mul: (a, b, v) => finite.pair_equal(act(s.mul.join(a, b), v), act(a, act(b, v)),
            m.mul(a, b, v.fst), n.mul(a, b, v.snd)),
        zero_scale: v => finite.pair_equal(act(s.add.unit, v), zero, m.zero_scale(v.fst), n.zero_scale(v.snd)),
        scale_zero: a => finite.pair_equal(act(a, zero), zero, m.scale_zero(a), n.scale_zero(a)),
        add_scale: (a, b, v) => finite.pair_equal(act(s.add.join(a, b), v), plus(act(a, v), act(b, v)),
            m.add_scale(a, b, v.fst), n.add_scale(a, b, v.snd)),
        scale_add: (a, v, w) => finite.pair_equal(act(a, plus(v, w)), plus(act(a, v), act(a, w)),
            m.scale_add(a, v.fst, w.fst), n.scale_add(a, v.snd, w.snd))
    }
}

## The coordinate plane over `s`: pairs of scalars with componentwise vector operations.
pub open fn plane[R: Type@<0>](s: semiring.Semiring[R]) -> Left[R, s] {
    product(regular(s), regular(s))
}

## A Boolean indicator acts by keeping a vector on a hit and returning zero on a miss.
pub fn indicator_scale[R: Type@<0>, s: semiring.Semiring[R]](m: Left[R, s], hit: Bool, v: m.V) -> (
    m.scale(if hit { s.mul.unit } else { s.add.unit }, v) ~= (if hit { v } else { m.add.unit })
) {
    match hit { Bool.True {} => m.one(v), Bool.False {} => m.zero_scale(v) }
}

## Adds the scaled vectors for the indices in `xs`, counting repetitions. The empty combination is zero.
pub open fn combine[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], xs: List[I], coeff: I -> R, v: I -> m.V
) -> m.V {
    # A combination can be a summand in linear_map.sum. Keep its induction separate on alpha.2.
    List.induct[I](_ => m.V, m.add.unit, (i, _, t) => m.add.join(m.scale(coeff(i), v(i)), t), xs)
}

## A combination indexed by a disjoint union is the sum of the two combinations, left before right.
pub fn combine_either[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], xs: finite.Enumeration[I], ys: finite.Enumeration[J],
    u: I -> m.V, v: J -> m.V, a: Either[I, J] -> R
) -> (combine(m, finite.either(xs, ys).rows, a, finite.concat(u, v)) ~=
    m.add.join(combine(m, xs.rows, i => a(finite.left[I, J](i)), u),
        combine(m, ys.rows, j => a(finite.right[I, J](j)), v))) {
            fold.either(m.add, xs, ys, i => m.scale(a(i), finite.concat(u, v)(i)))
        }

## Pointwise equal families give the same combination with any coefficients, without function extensionality.
pub fn combine_congr[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], xs: List[I], c: I -> R, v: I -> m.V, w: I -> m.V, eq: (i: I) -> (v(i) ~= w(i))
) -> (combine(m, xs, c, v) ~= combine(m, xs, c, w)) {
    # A row proof may itself use fold.congr during elimination on alpha.2.
    List.induct[I](ys => combine(m, ys, c, v) ~= combine(m, ys, c, w),
        refl(m.add.unit), (i, tail, ih) => Id.map(t => m.add.join(m.scale(c(i), v(i)), t), ih) >>
            Id.map(t => m.add.join(m.scale(c(i), t), combine(m, tail, c, w)), eq(i)), xs)
}

## Pointwise equal coefficients give the same combination without identifying the functions.
pub fn combine_coeff_congr[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], xs: List[I], a: I -> R, b: I -> R, v: I -> m.V, same: (i: I) -> (a(i) ~= b(i))
) -> (combine(m, xs, a, v) ~= combine(m, xs, b, v)) {
    fold.congr(m.add, xs, i => m.scale(a(i), v(i)), i => m.scale(b(i), v(i)),
        i => Id.map(t => m.scale(t, v(i)), same(i)))
}

## Assigning `a` to a fresh first index adds one term to the combination over `tail`.
## The test `p` need only distinguish that index from those in the tail.
pub fn combine_cons[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], x: I, tail: List[I], a: R, c: I -> R, v: I -> m.V, p: I -> Bool,
    hit: p(x) ~= true, none: finite.count(tail, p) ~= finite.zero
) -> (
    combine(m, List[I].Item { value: x, rest: tail }, i => if p(i) { a } else { c(i) }, v) ~=
        m.add.join(m.scale(a, v(x)), combine(m, tail, c, v))
) {
    let f = (i: I) => m.scale(if p(i) { a } else { c(i) }, v(i));
    let rest = fold.congr_off(m.add, tail, f, i => m.scale(c(i), v(i)), p, none,
        (i, miss) => Id.map(b => m.scale(if b { a } else { c(i) }, v(i)), miss));
    Id.map(t => m.add.join(f(x), t), rest) >>
        Id.map(b => m.add.join(m.scale(if b { a } else { c(x) }, v(x)), combine(m, tail, c, v)), hit)
}

## A combination vanishes if every listed coefficient is zero. Values outside the list are irrelevant.
pub fn combine_zero_of_mem[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], xs: List[I], c: I -> R, v: I -> m.V,
    zero: (i: I, h: finite.Member[I, xs, i]) -> (c(i) ~= s.add.unit)
) -> (combine(m, xs, c, v) ~= m.add.unit) {
    fold.closed(m.add, t => t ~= m.add.unit, refl(m.add.unit),
        (x, y, hx, hy) => Id.map(t => m.add.join(t, y), hx) >> m.add.left(y) >> hy,
        xs, i => m.scale(c(i), v(i)), (i, h) => Id.map(t => m.scale(t, v(i)), zero(i, h)) >> m.zero_scale(v(i)))
}

## All coefficients zero give the zero vector, even for an empty list or repeated indices.
pub fn combine_zero[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], xs: List[I], v: I -> m.V
) -> (combine(m, xs, _ => s.add.unit, v) ~= m.add.unit) {
    combine_zero_of_mem(m, xs, _ => s.add.unit, v, (_, _) => refl(s.add.unit))
}

## The coefficients selecting only `j` give the vector at that index.
## The index test must select exactly that value; the vectors themselves may coincide.
pub fn combine_single[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], xs: finite.Enumeration[I], v: I -> m.V, j: I, p: I -> Bool,
    hit: p(j) ~= true, only: (i: I) -> (p(i) ~= true) -> (i ~= j)
) -> (combine(m, xs.rows, i => if p(i) { s.mul.unit } else { s.add.unit }, v) ~= v(j)) {
    let term = (i: I) => m.scale(if p(i) { s.mul.unit } else { s.add.unit }, v(i));
    fold.congr(m.add, xs.rows, term, i => if p(i) { v(i) } else { m.add.unit },
        i => indicator_scale(m, p(i), v(i))) >> fold.single(m.add, xs, v, j, p, hit, only)
}

## Adding coefficient functions adds their linear combinations of the same family.
pub fn combine_add[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], xs: List[I], a: I -> R, b: I -> R, v: I -> m.V
) -> (
    combine(m, xs, i => s.add.join(a(i), b(i)), v) ~= m.add.join(combine(m, xs, a, v), combine(m, xs, b, v))
) {
    let left = (i: I) => m.scale(a(i), v(i));
    let right = (i: I) => m.scale(b(i), v(i));
    fold.congr(m.add, xs, i => m.scale(s.add.join(a(i), b(i)), v(i)),
        i => m.add.join(left(i), right(i)), i => m.add_scale(a(i), b(i), v(i))) >>
        Id.reverse(fold.pointwise(m.add, m.comm, xs, left, right))
}

## Scaling a linear combination multiplies each coefficient on the left.
pub fn scale_combine[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: Left[R, s], a: R, xs: List[I], coeff: I -> R, v: I -> m.V
) -> (m.scale(a, combine(m, xs, coeff, v)) ~= combine(m, xs, i => s.mul.join(a, coeff(i)), v)) {
    let term = (i: I) => m.scale(coeff(i), v(i));
    fold.map(action(m, a), xs, term) >>
        fold.congr(m.add, xs, i => m.scale(a, term(i)), i => m.scale(s.mul.join(a, coeff(i)), v(i)),
            i => Id.reverse(m.mul(a, coeff(i), v(i))))
}

fn test_repeated_vectors() -> Bool {
    let m = regular(ring.integers.base);
    let v = (i: Bool) => if i { finite.pair(1, -2) } else { finite.pair(-1, 3) };
    let c = (i: Bool) => if i { 2 } else { -1 };
    let p: finite.Pair[Int, Int] = combine(product(m, m), [true, false, true], c, v);
    if p.fst == 5 { p.snd == -11 } else { false }
}

fn test_empty_combination() -> Bool {
    let xs: List[Bool] = [];
    combine(regular(ring.integers.base), xs, _ => -3, _ => 4) == 0
}
