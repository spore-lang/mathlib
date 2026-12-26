@doc.module("Bounds on identity factorizations and finite basis sizes over nontrivial commutative rings.")

import coordinates;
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

fn head_count(hit: Bool, n: Nat, yes: hit ~= true, bound: measure.at_most(bump(hit, n), finite.one)) -> (
    bump(hit, n) ~= finite.one
) {
    let add = Id.map(b => bump(b, n), yes);
    let none = Id.map(t => t <= finite.one, Id.reverse(add)) >> bound;
    add >> Id.map(finite.next, measure.below_zero(n, none))
}

fn miss(hit: Bool, n: Nat, bound: measure.at_most(bump(hit, n), finite.one), live: n ~= finite.one) -> (hit ~= false) {
    match hit {
        Bool.False {} => refl(false),
        Bool.True {} => Id.reverse(Id.map(t => t <= finite.zero, Id.reverse(live)) >> bound)
    }
}

fn slot[R: Type@<0>](s: semiring.Semiring[R], w: R, hit: Bool) -> R {
    if hit { w } else { s.add.unit }
}

fn scale_slot[R: Type@<0>](s: semiring.Semiring[R], p: R, w: R, hit: Bool) -> (
    s.mul.join(p, slot(s, w, hit)) ~= slot(s, s.mul.join(p, w), hit)
) {
    match hit { Bool.True {} => refl(s.mul.join(p, w)), Bool.False {} => s.mul_zero(p) }
}

# At each step the remaining labels select columns of a scalar multiple of the identity.
# Keeping all rows lets us remove a label without changing either index type.
fn Block[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], d: equality.Decidable[I], xs: List[I], ys: List[J], w: R, a: (I, J) -> R, b: (J, I) -> R
) -> Type {
    (i: I, j: I, live: count(d, xs, j) ~= finite.one) -> (matmul.mul(s, ys, a, b)(i, j) ~= slot(s, w, d.same(i, j)))
}

fn smaller_block[I: Type@<0>, J: Type@<0>, R: Type@<0>, ys: List[J], k: J](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), d: equality.Decidable[I],
    x: I, tail: List[I], h: finite.Member[J, ys, k], w: R, a: (I, J) -> R, b: (J, I) -> R,
    bound: (j: I) -> measure.at_most(bump(d.same(x, j), count(d, tail, j)), finite.one),
    block: Block(r.base, d, List[I].Item { value: x, rest: tail }, ys, w, a, b)
) -> Block(r.base, d, tail, finite.erase(h), r.base.mul.join(a(x, k), w), elimination.clear(r, a, x, k), b) {
    let s = r.base;
    let m = s.mul;
    let p = a(x, k);
    (i, j, live) => {
        let t = count(d, tail, j);
        let off = miss(d.same(x, j), t, bound(j), live);
        let before = Id.map(lit => bump(lit, t), off) >> live;
        let zero = block(x, j, before) >> Id.map(lit => slot(s, w, lit), off);
        let q = r.negatives.inv(a(i, k));
        let u = m.join(p, matmul.mul(s, ys, a, b)(i, j));
        let result = elimination.clear_mul(r, a, b, x, h, i, j, comm(p, a(i, k))) >>
            Id.map(v => s.add.join(u, v), Id.map(z => m.join(q, z), zero) >> s.mul_zero(q)) >> s.add.right(u) >>
            Id.map(z => m.join(p, z), block(i, j, before)) >> scale_slot(s, p, w, d.same(i, j));
        result
    }
}

# If every possible pivot p makes p*w nilpotent, so is w:
# expand w*w as the sum of (p*w) times the corresponding column entries.
fn collect[J: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], comm: monoid.Commutative(s.mul), ys: List[J], w: R, row: J -> R, col: J -> R,
    value: fold.product(s.add, ys, j => s.mul.join(row(j), col(j))) ~= w,
    term: (j: J, h: finite.Member[J, ys, j]) -> nilpotent.Witness[R, s, s.mul.join(row(j), w)]
) -> nilpotent.Witness[R, s, w] {
    let m = s.mul;
    let a = (j: J) => m.join(row(j), col(j));
    let p = (j: J) => m.join(row(j), w);
    let f = (j: J) => m.join(p(j), col(j));
    let two = finite.next(finite.one);
    let eq = power.square(m, w) >> Id.map(t => m.join(w, t), Id.reverse(value)) >>
        fold.map(semiring.left(s, w), ys, a) >>
        fold.congr(s.add, ys, j => m.join(w, a(j)), f,
            j => Id.reverse(m.assoc(w, row(j), col(j))) >> Id.map(t => m.join(t, col(j)), comm(w, row(j))));
    let sum = nilpotent.sum(s, comm, ys, f, (j, h) => nilpotent.mul(term(j, h), col(j), comm(p(j), col(j))));
    nilpotent.of_power[R, s](w, two, Id.transport(t => nilpotent.Witness[R, s, t], Id.reverse(eq), sum))
}

fn Narrow[I: Type@<0>, J: Type@<0>, R: Type@<0>](r: ring.Ring[R], d: equality.Decidable[I], xs: List[I]) -> Type {
    (
        ys: List[J], w: R, a: (I, J) -> R, b: (J, I) -> R,
        bound: (j: I) -> measure.at_most(count(d, xs, j), finite.one),
        block: Block(r.base, d, xs, ys, w, a, b),
        short: (finite.size(xs) <= finite.size(ys)) ~= false
    ) -> nilpotent.Witness[R, r.base, w]
}

fn step[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), d: equality.Decidable[I], x: I, tail: List[I],
    ih: Narrow[I, J, R](r, d, tail)
) -> Narrow[I, J, R](r, d, List[I].Item { value: x, rest: tail }) {
    let s = r.base;
    (ys, w, a, b, bound, block, short) => {
        let once = head_count(d.same(x, x), count(d, tail, x), d.diagonal(x), bound(x));
        let value = block(x, x, once) >> Id.map(lit => slot(s, w, lit), d.diagonal(x));
        let rest = (j: I) => tail_bound(d.same(x, j), count(d, tail, j), bound(j));
        let pivot = (k: J, h: finite.Member[J, ys, k]) => {
            let fewer = Id.map(n => finite.next(finite.size(tail)) <= n, Id.reverse(finite.size_erase(h))) >> short;
            let reduced = smaller_block(r, comm, d, x, tail, h, w, a, b, bound, block);
            ih(finite.erase(h), s.mul.join(a(x, k), w), elimination.clear(r, a, x, k), b, rest, reduced, fewer)
        };
        collect(s, comm, ys, w, k => a(x, k), k => b(k, x), value, pivot)
    }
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
    let once = (j: I) => xs.once(j, i => d.same(i, j), d.diagonal(j), i => d.reflects(i, j));
    let bound = (j: I) => Id.map(t => t <= finite.one, once(j)) >> measure.reflexive(finite.one);
    let prove = List.induct[I](zs => Narrow[I, J, R](r, d, zs),
        (_, _, _, _, _, _, bad) => match Id.transport[Bool, true, false](t => if t { Unit } else { Empty }, bad, ()) {},
        (x, tail, ih) => step[I, J, R](r, comm, d, x, tail, ih), xs.rows);
    prove(ys, w, a, b, bound, (i, j, _) => same(i, j), short)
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

## A list spanning the vectors of `d` has at least as many positions as this dual family.
## Only those expansions are needed, not a basis or even a spanning family for the whole module.
## Repeated indices are counted once per occurrence.
pub fn dual_le_generators[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], d: coordinates.Dual[I, R, r.base, m], ys: List[J], v: J -> m.V, c: (I, J) -> R,
    expand: (i: I) -> (semimodule.combine(m, ys, k => c(i, k), v) ~= d.vector(i))
) -> measure.at_most(finite.size(d.indices.rows), finite.size(ys)) {
    let read = (k: J, j: I) => d.coord(j).apply(v(k));
    identity_bound(r, comm, distinct, d.equal, d.indices, ys, c, read, (i, j) =>
        Id.reverse(linear_map.map_combine(d.coord(j), ys, k => c(i, k), v)) >>
            Id.map(d.coord(j).apply, expand(i)) >> d.delta(i, j))
}

## A dual family in the range of a linear map is no larger than any finite generating family
## of its source. Only the chosen vectors need preimages; the map need not be surjective.
pub fn dual_le_range_generators[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base], f: linear_map.Map[R, r.base, m, n],
    d: coordinates.Dual[I, R, r.base, n], inside: (i: I) -> submodule.range(f).contains(d.vector(i)),
    xs: finite.Enumeration[J], v: J -> m.V, spans: span.Spans(m, xs, v)
) -> measure.at_most(finite.size(d.indices.rows), finite.size(xs.rows)) {
    let lifted = coordinates.lift_dual(d, f, i => inside(i).input, i => inside(i).reaches);
    dual_le_generators(r, comm, distinct, m, lifted, xs.rows, v,
        (i, j) => spans(inside(i).input).coeff(j), i => spans(inside(i).input).expands)
}

## A dual family cannot have more vectors than a finite basis of the same module.
## The family need not span. Its coordinate readers give a left inverse on coefficients.
pub fn dual_le_basis[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base],
    d: coordinates.Dual[I, R, r.base, m], b: coordinates.Basis[J, R, r.base, m]
) -> measure.at_most(finite.size(d.indices.rows), finite.size(b.dual.indices.rows)) {
    dual_le_generators(r, comm, distinct, m, d, b.dual.indices.rows, b.dual.vector,
        (i, k) => b.dual.coord(k).apply(d.vector(i)), i => b.expand(d.vector(i)))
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
