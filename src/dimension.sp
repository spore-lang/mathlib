@doc.module("Size bounds for independent families, matrix factorizations and finite bases over nontrivial commutative rings.")

import coordinates;
import direct_sum;
import dual_number;
import elimination;
import equality;
import fields;
import finite;
import fold;
import linear_map;
import matmul;
import measure;
import monoid;
import nilpotent;
import power;
import ring;
import semimodule;
import semiring;
import span;
import submodule;

infixr:30 ">>" = Id.compose;

fn force(test: Bool, refute: (test ~= false) -> Empty) -> (test ~= true) {
    match test { Bool.True {} => refl(true), Bool.False {} => match refute(refl(false)) {} }
}

fn count[I: Type@<0>](d: equality.Decidable[I], xs: List[I], j: I) -> Nat {
    finite.count(xs, i => d.same(i, j))
}

fn bump(hit: Bool, n: Nat) -> Nat { if hit { finite.next(n) } else { n } }

fn tail_bound(hit: Bool, n: Nat, bound: measure.at_most(bump(hit, n), finite.one)) -> measure.at_most(n, finite.one) {
    match hit {
        Bool.False {} => bound,
        Bool.True {} => measure.grow(n, finite.zero, bound)
    }
}

fn miss(hit: Bool, n: Nat, bound: measure.at_most(bump(hit, n), finite.one), live: n ~= finite.one) -> (hit ~= false) {
    match hit {
        Bool.False {} => refl(false),
        Bool.True {} => Id.reverse(Id.map(t => t <= finite.zero, Id.reverse(live)) >> bound)
    }
}

# A relation among the transformed vectors p*v(i) + b(i)*u lifts to one with coefficient
# sum(c(i)*b(i)) on u and c(i)*p on v(i). No cancellation of the pivot is involved.
fn regroup[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: List[I], c: I -> R, p: R, b: I -> R, u: m.V, v: I -> m.V
) -> (
    semimodule.combine(m, xs, c, i => m.add.join(m.scale(p, v(i)), m.scale(b(i), u))) ~=
        m.add.join(m.scale(semimodule.combine(semimodule.regular(s), xs, c, b), u),
            semimodule.combine(m, xs, i => s.mul.join(c(i), p), v))
) {
    let left = (i: I) => m.scale(s.mul.join(c(i), p), v(i));
    let right = (i: I) => m.scale(c(i), m.scale(b(i), u));
    let term = (i: I) => m.scale(c(i), m.add.join(m.scale(p, v(i)), m.scale(b(i), u)));
    let eq = (i: I) => m.scale_add(c(i), m.scale(p, v(i)), m.scale(b(i), u)) >>
        m.comm(m.scale(c(i), m.scale(p, v(i))), right(i)) >>
        Id.map(t => m.add.join(right(i), t), Id.reverse(m.mul(c(i), p, v(i))));
    let result = fold.congr(m.add, xs, term, i => m.add.join(right(i), left(i)), eq) >>
        Id.reverse(fold.pointwise(m.add, m.comm, xs, right, left)) >>
        Id.map(t => m.add.join(t, fold.product(m.add, xs, left)),
            Id.reverse(linear_map.map_combine(linear_map.extend(m, u), xs, c, b)));
    result
}

# One induction works for both vectors (K = Unit) and matrix rows (K indexes columns).
# Requiring pointwise relations avoids function extensionality for abstract scalar types.
fn represent[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], ys: List[J], a: (I, J) -> R, v: (J, K) -> m.V
) -> (I, K) -> m.V {
    # Keep the inner sum separate from the combination of rows on Spore alpha.2.
    (i, t) => List.induct[J](_ => m.V, m.add.unit,
        (j, _, rest) => m.add.join(m.scale(a(i, j), v(j, t)), rest), ys)
}

# A scalar q kills every coefficient of every pointwise relation among the remaining rows.
fn Kills[I: Type@<0>, K: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], d: equality.Decidable[I], xs: List[I], w: (I, K) -> m.V, q: R
) -> Type {
    (c: I -> R, zero: (t: K) -> (semimodule.combine(m, xs, c, i => w(i, t)) ~= m.add.unit),
        i: I, live: count(d, xs, i) ~= finite.one) -> (s.mul.join(c(i), q) ~= s.add.unit)
}

fn descend[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>, ys: List[J], k: J](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], comm: monoid.Commutative(r.base.mul),
    d: equality.Decidable[I], x: I, tail: List[I], h: finite.Member[J, ys, k],
    a: (I, J) -> R, v: (J, K) -> m.V, q: R, none: count(d, tail, x) ~= finite.zero,
    bound: (j: I) -> measure.at_most(bump(d.same(x, j), count(d, tail, j)), finite.one),
    kill: Kills(m, d, List[I].Item { value: x, rest: tail }, represent(m, ys, a, v), q)
) -> Kills(m, d, tail, represent(m, finite.erase(h), elimination.clear(r, a, x, k), v), r.base.mul.join(a(x, k), q)) {
    let s = r.base;
    let p = a(x, k);
    let neg = (i: I, j: J) => r.negatives.inv(a(i, j));
    let b = (i: I) => neg(i, k);
    let w = represent(m, ys, a, v);
    let reduced = represent(m, finite.erase(h), elimination.clear(r, a, x, k), v);
    (c, zero, j, live) => {
        let u = matmul.row_mul(s, tail, c, neg)(k);
        let rest = (i: I) => s.mul.join(c(i), p);
        let full = (i: I) => if d.same(i, x) { u } else { rest(i) };
        let lift = (t: K) => {
            let term = (i: I) => m.add.join(m.scale(p, w(i, t)), m.scale(b(i), w(x, t)));
            let clear = (i: I) => elimination.clear_combine(r, m, a, j => v(j, t), x, h, i, comm(p, a(i, k)));
            let eq = semimodule.combine_cons(m, x, tail, u, rest, i => w(i, t), i => d.same(i, x), d.diagonal(x), none) >>
                Id.reverse(regroup(m, tail, c, p, b, w(x, t), i => w(i, t))) >>
                Id.reverse(semimodule.combine_congr(m, tail, c, i => reduced(i, t), term, clear)) >> zero(t);
            eq
        };
        let n = count(d, tail, j);
        let off = miss(d.same(x, j), n, bound(j), live);
        let before = Id.map(lit => bump(lit, n), off) >> live;
        let away = equality.symmetric(d, j, x) >> off;
        Id.reverse(s.mul.assoc(c(j), p, q)) >>
            Id.map(t => s.mul.join(if t { u } else { rest(j) }, q), Id.reverse(away)) >> kill(full, lift, j, before)
    }
}

# Every common annihilator z of the p*q kills the pivot row after multiplication by q.
# The resulting one-row relation forces (z*q)*q = 0, so the double annihilator contains q².
fn collect[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], comm: monoid.Commutative(s.mul), d: equality.Decidable[I],
    x: I, tail: List[I], ys: List[J], a: (I, J) -> R, v: (J, K) -> m.V, q: R,
    none: count(d, tail, x) ~= finite.zero,
    kill: Kills(m, d, List[I].Item { value: x, rest: tail }, represent(m, ys, a, v), q),
    pivot: (j: J, h: finite.Member[J, ys, j]) -> nilpotent.Witness[R, s, s.mul.join(a(x, j), q)]
) -> nilpotent.Witness[R, s, q] {
    let mul = s.mul;
    let w = represent(m, ys, a, v);
    let two = finite.next(finite.one);
    let sq = power.pow(mul, q, two);
    let f = (j: J) => mul.join(a(x, j), q);
    let once = Id.map(b => bump(b, count(d, tail, x)), d.diagonal(x)) >> Id.map(finite.next, none);
    let proof = nilpotent.of_annihilator(s, comm, ys, f, pivot, sq, (z, all) => {
        let u = mul.join(z, q);
        let coeff = (i: I) => if d.same(i, x) { u } else { s.add.unit };
        let zero = (j: J, h: finite.Member[J, ys, j]) =>
            mul.assoc(z, q, a(x, j)) >> Id.map(t => mul.join(z, t), comm(q, a(x, j))) >> all(j, h);
        let relation = (t: K) => {
            let first = semimodule.scale_combine(m, u, ys, j => a(x, j), j => v(j, t)) >>
                semimodule.combine_zero_of_mem(m, ys, j => mul.join(u, a(x, j)), j => v(j, t), zero);
            let rest = semimodule.combine_zero(m, tail, i => w(i, t));
            semimodule.combine_cons(m, x, tail, u, _ => s.add.unit, i => w(i, t), i => d.same(i, x), d.diagonal(x), none) >>
                Id.map(y => m.add.join(m.scale(u, w(x, t)), y), rest) >> m.add.right(m.scale(u, w(x, t))) >> first
        };
        let at = Id.map(b => mul.join(if b { u } else { s.add.unit }, q), Id.reverse(d.diagonal(x)));
        comm(sq, z) >> Id.map(t => mul.join(z, t), power.square(mul, q)) >>
            Id.reverse(mul.assoc(z, q, q)) >> at >> kill(coeff, relation, x, once)
    });
    nilpotent.of_power[R, s](q, two, proof)
}

fn Narrow[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], d: equality.Decidable[I], xs: List[I]
) -> Type {
    (
        ys: List[J], q: R, a: (I, J) -> R, v: (J, K) -> m.V,
        bound: (j: I) -> measure.at_most(count(d, xs, j), finite.one),
        kill: Kills(m, d, xs, represent(m, ys, a, v), q),
        short: (finite.size(xs) <= finite.size(ys)) ~= false
    ) -> nilpotent.Witness[R, r.base, q]
}

fn step[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], comm: monoid.Commutative(r.base.mul),
    d: equality.Decidable[I], x: I, tail: List[I], ih: Narrow[I, J, K, R](r, m, d, tail)
) -> Narrow[I, J, K, R](r, m, d, List[I].Item { value: x, rest: tail }) {
    (ys, q, a, v, bound, kill, short) => {
        let n = count(d, tail, x);
        let head = Id.map(b => bump(b, n), d.diagonal(x));
        let none = measure.below_zero(n, Id.map(t => t <= finite.one, Id.reverse(head)) >> bound(x));
        let rest = (j: I) => tail_bound(d.same(x, j), count(d, tail, j), bound(j));
        let pivot = (k: J, h: finite.Member[J, ys, k]) => {
            let fewer = Id.map(n => finite.next(finite.size(tail)) <= n, Id.reverse(finite.size_erase(h))) >> short;
            let reduced = descend(r, m, comm, d, x, tail, h, a, v, q, none, bound, kill);
            ih(finite.erase(h), r.base.mul.join(a(x, k), q), elimination.clear(r, a, x, k), v, rest, reduced, fewer)
        };
        collect(m, comm, d, x, tail, ys, a, v, q, none, kill, pivot)
    }
}

fn nilpotent_of_relations[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], comm: monoid.Commutative(r.base.mul),
    d: equality.Decidable[I], xs: finite.Enumeration[I], ys: List[J], q: R, a: (I, J) -> R, v: (J, K) -> m.V,
    kill: Kills(m, d, xs.rows, represent(m, ys, a, v), q),
    short: (finite.size(xs.rows) <= finite.size(ys)) ~= false
) -> nilpotent.Witness[R, r.base, q] {
    let once = (j: I) => xs.once(j, i => d.same(i, j), d.diagonal(j), i => d.reflects(i, j));
    let bound = (j: I) => Id.map(t => t <= finite.one, once(j)) >> measure.reflexive(finite.one);
    let prove = List.induct[I](zs => Narrow[I, J, K, R](r, m, d, zs),
        (_, _, _, _, _, _, bad) => match Id.transport[Bool, true, false](t => if t { Unit } else { Empty }, bad, ()) {},
        (x, tail, ih) => step[I, J, K, R](r, m, comm, d, x, tail, ih), xs.rows);
    prove(ys, q, a, v, bound, kill, short)
}
fn slot[R: Type@<0>](s: semiring.Semiring[R], w: R, hit: Bool) -> R {
    if hit { w } else { s.add.unit }
}

fn scale_slot[R: Type@<0>](s: semiring.Semiring[R], p: R, w: R, hit: Bool) -> (
    s.mul.join(p, slot(s, w, hit)) ~= slot(s, s.mul.join(p, w), hit)
) {
    match hit { Bool.True {} => refl(s.mul.join(p, w)), Bool.False {} => s.mul_zero(p) }
}

## If a scalar matrix factors through fewer inner positions than rows, its diagonal scalar is nilpotent.
## The proof clears each possible pivot without division. It needs neither decidable scalar equality
## nor cancellation of nonzero factors. The inner list may contain repetitions.
pub fn nilpotent_of_short[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), d: equality.Decidable[I],
    xs: finite.Enumeration[I], ys: List[J], w: R, a: (I, J) -> R, b: (J, I) -> R,
    same: (i: I, j: I) -> (matmul.mul(r.base, ys, a, b)(i, j) ~= (if d.same(i, j) { w } else { r.base.add.unit })),
    short: (finite.size(xs.rows) <= finite.size(ys)) ~= false
) -> nilpotent.Witness[R, r.base, w] {
    let s = r.base;
    let m = semimodule.regular(s);
    let product = matmul.mul(s, ys, a, b);
    let kill = (c: I -> R, zero: (j: I) -> (matmul.row_mul(s, xs.rows, c, product)(j) ~= s.add.unit),
        j: I, _: count(d, xs.rows, j) ~= finite.one) => {
            let f = (i: I) => s.mul.join(c(i), w);
            let hit = (i: I) => d.same(i, j);
            let split = semimodule.combine_congr(m, xs.rows, c, i => product(i, j), i => slot(s, w, hit(i)), i => same(i, j)) >>
                fold.congr(s.add, xs.rows, i => s.mul.join(c(i), slot(s, w, hit(i))),
                    i => slot(s, f(i), hit(i)), i => scale_slot(s, c(i), w, hit(i)));
            let eq = split >> fold.single(s.add, xs, f, j, hit, d.diagonal(j), i => d.reflects(i, j));
            Id.reverse(eq) >> zero(j)
        };
    nilpotent_of_relations(r, m, comm, d, xs, ys, w, a, b, kill, short)
}

## The identity matrix cannot factor through a shorter list over a nontrivial commutative ring.
## No enumeration or equality test on the inner index type is required.
pub fn identity_bound[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    d: equality.Decidable[I], xs: finite.Enumeration[I], ys: List[J], a: (I, J) -> R, b: (J, I) -> R,
    same: (i: I, j: I) -> (matmul.mul(r.base, ys, a, b)(i, j) ~= matmul.identity(r.base, d)(i, j))
) -> measure.at_most(finite.size(xs.rows), finite.size(ys)) {
    force(finite.size(xs.rows) <= finite.size(ys), short => {
        let w = nilpotent_of_short(r, comm, d, xs, ys, r.base.mul.unit, a, b, same, short);
        distinct(nilpotent.one_eq_zero(w))
    })
}

## Independent rows expressed through the same list of generators cannot outnumber its positions.
## It suffices to rule out nontrivial zero combinations pointwise on the output columns.
## No enumeration of the output columns or inverse matrix is needed.
pub fn row_factor_bound[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    d: equality.Decidable[I], xs: finite.Enumeration[I], ys: List[J], a: (I, J) -> R, b: (J, K) -> R,
    rows: (I, K) -> R, same: (i: I, k: K) -> (matmul.mul(r.base, ys, a, b)(i, k) ~= rows(i, k)),
    independent: matmul.TrivialLeftKernel(r.base, xs, rows)
) -> measure.at_most(finite.size(xs.rows), finite.size(ys)) {
    let s = r.base;
    force(finite.size(xs.rows) <= finite.size(ys), short => {
        let m = semimodule.regular(s);
        let product = matmul.mul(s, ys, a, b);
        let proof = nilpotent_of_relations(r, m, comm, d, xs, ys, s.mul.unit, a, b, (c, zero, i, _) => {
            let eq = (k: K) => semimodule.combine_congr(m, xs.rows, c, j => product(j, k), j => rows(j, k), j => same(j, k));
            s.mul.right(c(i)) >> independent(c, k => Id.reverse(eq(k)) >> zero(k), i)
        }, short);
        distinct(nilpotent.one_eq_zero(proof))
    })
}

## An independent family of matrix rows is no larger than the column enumeration.
## Equality tests are on indices, never on scalars. No field structure or choice of pivot is required.
pub fn row_bound[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    d: equality.Decidable[I], xs: finite.Enumeration[I], e: equality.Decidable[J], ys: finite.Enumeration[J],
    a: (I, J) -> R, independent: matmul.TrivialLeftKernel(r.base, xs, a)
) -> measure.at_most(finite.size(xs.rows), finite.size(ys.rows)) {
    let s = r.base;
    row_factor_bound(r, comm, distinct, d, xs, ys.rows, a, matmul.identity(s, e), a,
        (i, j) => matmul.mul_identity(s, e, ys, a, i, j), independent)
}

## A finite independent family is no longer than any list expressing its vectors.
## Equality is tested only on the independent family's indices. No linear coordinate readers are required.
## The list may repeat indices and need not span the ambient module.
pub fn independent_le_generators[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], d: equality.Decidable[I], xs: finite.Enumeration[I], u: I -> m.V,
    independent: span.Independent(m, xs, u), ys: List[J], v: J -> m.V, a: (I, J) -> R,
    expand: (i: I) -> (semimodule.combine(m, ys, j => a(i, j), v) ~= u(i))
) -> measure.at_most(finite.size(xs.rows), finite.size(ys)) {
    let s = r.base;
    let rows = (j: J, _: Unit) => v(j);
    let w = represent(m, ys, a, rows);
    force(finite.size(xs.rows) <= finite.size(ys), short => {
        let proof = nilpotent_of_relations(r, m, comm, d, xs, ys, s.mul.unit, a, rows, (c, zero, i, _) => {
            let eq = semimodule.combine_congr(m, xs.rows, c, j => w(j, ()), u, expand);
            s.mul.right(c(i)) >> span.coeff_zero(m, xs, u, independent, c, Id.reverse(eq) >> zero(()), i)
        }, short);
        distinct(nilpotent.one_eq_zero(proof))
    })
}

## Bounds an independent family in the range by the number of source generators.
## Preimages are needed only for this family. No splitting of the map or freeness of either module is assumed.
pub fn independent_le_range_generators[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base], f: linear_map.Map[R, r.base, m, n],
    d: equality.Decidable[I], xs: finite.Enumeration[I], u: I -> n.V, independent: span.Independent(n, xs, u),
    inside: (i: I) -> submodule.range(f).contains(u(i)),
    ys: finite.Enumeration[J], v: J -> m.V, spans: span.Spans(m, ys, v)
) -> measure.at_most(finite.size(xs.rows), finite.size(ys.rows)) {
    let expr = (i: I) => spans(inside(i).input);
    independent_le_generators(r, comm, distinct, n, d, xs, u, independent, ys.rows, j => f.apply(v(j)),
        (i, j) => expr(i).coeff(j), i => span.map(f, expr(i)).expands >> inside(i).reaches)
}

## A finite basis bounds the size of every finite independent family in the module.
## Only the basis supplies coordinates. The independent family need not extend to a basis.
pub fn independent_le_basis[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], d: equality.Decidable[I], xs: finite.Enumeration[I], u: I -> m.V,
    independent: span.Independent(m, xs, u), b: coordinates.Basis[J, R, r.base, m]
) -> measure.at_most(finite.size(xs.rows), finite.size(b.dual.indices.rows)) {
    independent_le_generators(r, comm, distinct, m, d, xs, u, independent, b.dual.indices.rows, b.dual.vector,
        (i, j) => b.dual.coord(j).apply(u(i)), i => b.expand(u(i)))
}

## An injective linear map between modules with finite bases cannot decrease dimension.
## Injectivity is enough even over rings with zero divisors. A linear left inverse is not required.
pub fn injective_bound[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base], f: linear_map.Map[R, r.base, m, n],
    injective: (x: m.V, y: m.V, same: f.apply(x) ~= f.apply(y)) -> (x ~= y),
    source: coordinates.Basis[I, R, r.base, m], target: coordinates.Basis[J, R, r.base, n]
) -> measure.at_most(finite.size(source.dual.indices.rows), finite.size(target.dual.indices.rows)) {
    let d = source.dual;
    let images = span.map_independent(f, injective, d.indices, d.vector, span.of_dual(d));
    independent_le_basis(r, comm, distinct, n, d.equal, d.indices, i => f.apply(d.vector(i)), images, target)
}

## Inclusion bounds the size of a finite submodule basis by that of the larger submodule.
## The ambient module need not have a basis.
pub fn submodule_le[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    b: span.BasisOf[I, R, r.base, m, p], c: span.BasisOf[J, R, r.base, m, q], le: submodule.Included(p, q)
) -> measure.at_most(finite.size(b.indices.rows), finite.size(c.indices.rows)) {
    # Passing the expansion callback directly to elimination creates a false purity cycle on alpha.2.
    let row = (i: I) => span.Expression[J, R, r.base, m, c.indices, c.vector, b.vector(i)];
    let e = fold.tabulate(b.indices, b.equal, row, i => c.express(b.vector(i), le(b.vector(i))(b.member(i))));
    independent_le_generators(r, comm, distinct, m, b.equal, b.indices, b.vector, b.independent,
        c.indices.rows, c.vector, (i, j) => e(i).coeff(j), i => e(i).expands)
}

## Finite bases of the same submodule have equal sizes, even without global coordinate readers.
pub fn submodule_size_eq[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], p: submodule.Submodule[R, r.base, m],
    b: span.BasisOf[I, R, r.base, m, p], c: span.BasisOf[J, R, r.base, m, p]
) -> (finite.size(b.indices.rows) ~= finite.size(c.indices.rows)) {
    measure.antisymm(finite.size(b.indices.rows), finite.size(c.indices.rows),
        submodule_le(r, comm, distinct, m, p, p, b, c, _ => h => h),
        submodule_le(r, comm, distinct, m, p, p, c, b, _ => h => h))
}

## For a direct sum, the basis lengths add. The sum need not be the whole module.
## Only the comparison with another basis requires nontrivial commutative scalars.
pub fn direct_sum_size[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    b: span.BasisOf[I, R, r.base, m, p], c: span.BasisOf[J, R, r.base, m, q], unique: direct_sum.Direct(p, q),
    total: span.BasisOf[K, R, r.base, m, submodule.sum(p, q)]
) -> (finite.size(c.indices.rows) + finite.size(b.indices.rows) ~= finite.size(total.indices.rows)) {
    Id.reverse(finite.either_size(b.indices, c.indices)) >>
        submodule_size_eq(r, comm, distinct, m, submodule.sum(p, q), direct_sum.sum_basis(b, c, unique), total)
}

## A list spanning the vectors of `d` has at least as many positions as this dual family.
## Only those expansions are needed, not a basis or even a spanning family for the whole module.
## Repeated indices are counted once per occurrence.
pub fn dual_le_generators[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], d: coordinates.Dual[I, R, r.base, m], ys: List[J], v: J -> m.V, c: (I, J) -> R,
    expand: (i: I) -> (semimodule.combine(m, ys, k => c(i, k), v) ~= d.vector(i))
) -> measure.at_most(finite.size(d.indices.rows), finite.size(ys)) {
    independent_le_generators(r, comm, distinct, m, d.equal, d.indices, d.vector, span.of_dual(d), ys, v, c, expand)
}

## A dual family in the range of a linear map is no larger than any finite generating family
## of its source. Only the chosen vectors need preimages; the map need not be surjective.
pub fn dual_le_range_generators[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base], f: linear_map.Map[R, r.base, m, n],
    d: coordinates.Dual[I, R, r.base, n], inside: (i: I) -> submodule.range(f).contains(d.vector(i)),
    xs: finite.Enumeration[J], v: J -> m.V, spans: span.Spans(m, xs, v)
) -> measure.at_most(finite.size(d.indices.rows), finite.size(xs.rows)) {
    independent_le_range_generators(r, comm, distinct, m, n, f, d.equal, d.indices, d.vector, span.of_dual(d), inside,
        xs, v, spans)
}

## A dual family cannot have more vectors than a finite basis of the same module.
## The family need not span. Its coordinate readers give a left inverse on coefficients.
pub fn dual_le_basis[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base],
    d: coordinates.Dual[I, R, r.base, m], b: coordinates.Basis[J, R, r.base, m]
) -> measure.at_most(finite.size(d.indices.rows), finite.size(b.dual.indices.rows)) {
    independent_le_basis(r, comm, distinct, m, d.equal, d.indices, d.vector, span.of_dual(d), b)
}

## A surjective map between modules with finite bases cannot increase dimension.
## Surjectivity supplies a preimage for each target vector, not necessarily a linear section.
pub fn surjective_bound[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base], f: linear_map.Map[R, r.base, m, n],
    onto: (y: n.V) -> submodule.range(f).contains(y),
    source: coordinates.Basis[I, R, r.base, m], target: coordinates.Basis[J, R, r.base, n]
) -> measure.at_most(finite.size(target.dual.indices.rows), finite.size(source.dual.indices.rows)) {
    let d = target.dual;
    let hit = (j: J) => onto(d.vector(j));
    let lifted = coordinates.lift_dual(d, f, j => hit(j).input, j => hit(j).reaches);
    dual_le_basis(r, comm, distinct, m, lifted, source)
}

## Finite bases of the same module over a nontrivial commutative ring have equal natural-number sizes.
## This works in positive characteristic and with zero divisors, without comparing scalars for equality.
pub fn basis_size_eq[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base],
    b: coordinates.Basis[I, R, r.base, m], c: coordinates.Basis[J, R, r.base, m]
) -> (finite.size(b.dual.indices.rows) ~= finite.size(c.dual.indices.rows)) {
    measure.antisymm(finite.size(b.dual.indices.rows), finite.size(c.dual.indices.rows),
        dual_le_basis(r, comm, distinct, m, b.dual, c), dual_le_basis(r, comm, distinct, m, c.dual, b))
}

# In the ring with two independent square-zero variables, (x,y)ᵀ times (y,x) is xy times
# the identity. The scalar xy is nonzero, so the conclusion cannot be strengthened to zero.
fn test_short_factorization() -> Bool {
    let base = fields.bits.scalars;
    let first = dual_number.over(base);
    let r = dual_number.over(first);
    let comm = dual_number.comm(first.base, dual_number.comm(base.base, fields.bits.comm));
    let x = finite.pair(dual_number.epsilon(base.base), first.base.add.unit);
    let y = dual_number.epsilon(first.base);
    let w = r.base.mul.join(x, y);
    let a = (i: Bool, _: Unit) => if i { y } else { x };
    let b = (_: Unit, j: Bool) => if j { x } else { y };
    let proof = nilpotent_of_short(r, comm, equality.bits, finite.bits, finite.unit.rows, w, a, b,
        (i, j) => match i {
            Bool.True {} => match j { Bool.True {} => refl(w), Bool.False {} => refl(r.base.add.unit) },
            Bool.False {} => match j { Bool.True {} => refl(r.base.add.unit), Bool.False {} => refl(w) }
        }, refl(false));
    let result = power.pow(r.base.mul, w, proof.exponent);
    let eq = equality.product(equality.bits, equality.bits);
    let check = equality.product(eq, eq);
    if check.same(w, r.base.add.unit) { false } else { check.same(result, r.base.add.unit) }
}
