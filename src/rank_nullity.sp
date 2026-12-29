@doc.module("Constructing a basis from kernel and image bases, and the finite rank–nullity formula.")

import coordinates;
import dimension;
import equality;
import finite;
import fold;
import linear_map;
import monoid;
import ring;
import semimodule;
import semiring;
import span;
import submodule;

infixr:30 ">>" = Id.compose;

fn split[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], ys: finite.Enumeration[J],
    u: I -> m.V, v: J -> m.V, a: Either[I, J] -> R
) -> (semimodule.combine(m, finite.either(xs, ys).rows, a, finite.concat(u, v)) ~=
    m.add.join(semimodule.combine(m, xs.rows, i => a(finite.left[I, J](i)), u),
        semimodule.combine(m, ys.rows, j => a(finite.right[I, J](j)), v))) {
            fold.either(m.add, xs, ys, i => m.scale(a(i), finite.concat(u, v)(i)))
        }

fn lift[
    J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[J, R, s, n, submodule.image(f, p)]
) -> J -> m.V {
    j => c.member(j).input
}

fn project[
    J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[J, R, s, n, submodule.image(f, p)], d: J -> R
) -> (f.apply(semimodule.combine(m, c.indices.rows, d, lift(f, p, c))) ~=
    semimodule.combine(n, c.indices.rows, d, c.vector)) {
        let v = lift(f, p, c);
        linear_map.map_combine(f, c.indices.rows, d, v) >>
            semimodule.combine_congr(n, c.indices.rows, d, j => f.apply(v(j)), c.vector, j => c.member(j).reaches)
    }

fn independent[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base],
    f: linear_map.Map[R, r.base, m, n], p: submodule.Submodule[R, r.base, m],
    b: span.BasisOf[I, R, r.base, m, submodule.inter(p, submodule.kernel(f))],
    c: span.BasisOf[J, R, r.base, n, submodule.image(f, p)]
) -> span.Independent(m, finite.either(b.indices, c.indices), finite.concat(b.vector, lift(f, p, c))) {
    let s = r.base;
    let v = lift(f, p, c);
    let xs = b.indices;
    let ys = c.indices;
    span.independent_of_zero(r, m, finite.either(xs, ys), finite.concat(b.vector, v), (a, zero, index) => {
        let l = (i: I) => a(finite.left[I, J](i));
        let d = (j: J) => a(finite.right[I, J](j));
        let x = semimodule.combine(m, xs.rows, l, b.vector);
        let y = semimodule.combine(m, ys.rows, d, v);
        let sum = Id.reverse(split(m, xs, ys, b.vector, v, a)) >> zero;
        let killed = submodule.combine(submodule.kernel(f), xs.rows, l, b.vector, (i, _) => b.member(i).snd);
        let vanishes = Id.reverse(project(f, p, c, d)) >> Id.reverse(n.add.left(f.apply(y))) >>
            Id.map(t => n.add.join(t, f.apply(y)), Id.reverse(killed)) >>
            Id.reverse(f.laws.add(x, y)) >> Id.map(f.apply, sum) >> f.laws.zero;
        # The image detects the right coefficients; only then is the relation entirely in the kernel.
        let right = (j: J) => span.coeff_zero(n, ys, c.vector, c.independent, d, vanishes, j);
        let drop = semimodule.combine_coeff_congr(m, ys.rows, d, _ => s.add.unit, v, right) >>
            semimodule.combine_zero(m, ys.rows, v);
        let left = Id.reverse(m.add.right(x)) >> Id.map(t => m.add.join(x, t), Id.reverse(drop)) >> sum;
        Either.induct[I, J](i => a(i) ~= s.add.unit,
            i => span.coeff_zero(m, xs, b.vector, b.independent, l, left, i), right, index)
    })
}

fn express[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base],
    f: linear_map.Map[R, r.base, m, n], p: submodule.Submodule[R, r.base, m],
    b: span.BasisOf[I, R, r.base, m, submodule.inter(p, submodule.kernel(f))],
    c: span.BasisOf[J, R, r.base, n, submodule.image(f, p)], x: m.V, h: p.contains(x)
) -> span.Expression[Either[I, J], R, r.base, m, finite.either(b.indices, c.indices),
    finite.concat(b.vector, lift(f, p, c)), x] {
        # Subtract the lifted image component before asking for coordinates in the kernel.
        let v = lift(f, p, c);
        let e = c.express(f.apply(x), submodule.hit(f, p, x, h));
        let y = semimodule.combine(m, c.indices.rows, e.coeff, v);
        let inside = submodule.combine(p, c.indices.rows, e.coeff, v, (j, _) => c.member(j).inside);
        let same = project(f, p, c, e.coeff) >> e.expands;
        let g = semimodule.negatives(r, m);
        let z = m.add.join(x, g.inv(y));
        let member = p.add(x, g.inv(y), h, p.scale(r.negatives.inv(r.base.mul.unit), y, inside));
        let killed = f.laws.add(x, g.inv(y)) >> Id.map(t => n.add.join(t, f.apply(g.inv(y))), Id.reverse(same)) >>
            Id.reverse(f.laws.add(y, g.inv(y))) >> Id.map(f.apply, m.comm(y, g.inv(y)) >> g.left(y)) >> f.laws.zero;
        let k = b.express(z, finite.pair(member, killed));
        let a = finite.concat(k.coeff, e.coeff);
        let rebuild = split(m, b.indices, c.indices, b.vector, v, a) >> Id.map(t => m.add.join(t, y), k.expands) >>
            m.add.assoc(x, g.inv(y), y) >> Id.map(t => m.add.join(x, t), g.left(y)) >> m.add.right(x);
        span.Expression[Either[I, J], R, r.base, m, finite.either(b.indices, c.indices),
            finite.concat(b.vector, v), x] { coeff: a, expands: rebuild }
    }

## Combines a basis of the kernel inside `p` with lifts of a basis of its image to form a basis of `p`.
## Each lift comes from its image witness. No linear section or commutative multiplication is needed.
pub fn restricted_basis[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base],
    f: linear_map.Map[R, r.base, m, n], p: submodule.Submodule[R, r.base, m],
    b: span.BasisOf[I, R, r.base, m, submodule.inter(p, submodule.kernel(f))],
    c: span.BasisOf[J, R, r.base, n, submodule.image(f, p)]
) -> span.BasisOf[Either[I, J], R, r.base, m, p] {
    let v = finite.concat(b.vector, lift(f, p, c));
    span.BasisOf[Either[I, J], R, r.base, m, p] {
        indices: finite.either(b.indices, c.indices), equal: equality.either(b.equal, c.equal),
        vector: v,
        member: k => Either.induct[I, J](i => p.contains(v(i)), i => b.member(i).fst, j => c.member(j).inside, k),
        express: (x, h) => express(r, m, n, f, p, b, c, x, h),
        independent: independent(r, m, n, f, p, b, c)
    }
}

fn on_whole[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], b: span.BasisOf[I, R, s, m, submodule.kernel(f)]
) -> span.BasisOf[I, R, s, m, submodule.inter(submodule.whole(m), submodule.kernel(f))] {
    let p = submodule.whole(m);
    let k = submodule.kernel(f);
    let inside = submodule.le_inter(k, p, k, _ => _ => (), _ => h => h);
    span.transfer(b, submodule.inter(p, k), inside, _ => h => h.snd)
}

## Gives a basis of the source over any ring from finite bases of the kernel and the range.
## Left indices label kernel vectors and right indices label the chosen preimages.
pub fn basis[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base],
    f: linear_map.Map[R, r.base, m, n],
    b: span.BasisOf[I, R, r.base, m, submodule.kernel(f)], c: span.BasisOf[J, R, r.base, n, submodule.range(f)]
) -> coordinates.Basis[Either[I, J], R, r.base, m] {
    span.as_basis(restricted_basis(r, m, n, f, submodule.whole(m), on_whole(f, b), c))
}

## On `p`, the basis lengths of the image and the restricted kernel add up to the basis length of `p`.
## Only these three submodules need supplied bases, not their ambient modules.
pub fn restricted_formula[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base],
    f: linear_map.Map[R, r.base, m, n], p: submodule.Submodule[R, r.base, m],
    b: span.BasisOf[I, R, r.base, m, submodule.inter(p, submodule.kernel(f))],
    c: span.BasisOf[J, R, r.base, n, submodule.image(f, p)], source: span.BasisOf[K, R, r.base, m, p]
) -> (finite.size(c.indices.rows) + finite.size(b.indices.rows) ~= finite.size(source.indices.rows)) {
    Id.reverse(finite.either_size(b.indices, c.indices)) >>
        dimension.submodule_size_eq(r, comm, distinct, m, p, restricted_basis(r, m, n, f, p, b, c), source)
}

## Rank plus nullity equals the source dimension over a nontrivial commutative ring.
## Finite bases of the kernel and range are hypotheses, not consequences of a finite source basis.
pub fn formula[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base], f: linear_map.Map[R, r.base, m, n],
    b: span.BasisOf[I, R, r.base, m, submodule.kernel(f)], c: span.BasisOf[J, R, r.base, n, submodule.range(f)],
    source: coordinates.Basis[K, R, r.base, m]
) -> (finite.size(c.indices.rows) + finite.size(b.indices.rows) ~= finite.size(source.dual.indices.rows)) {
    restricted_formula(r, comm, distinct, m, n, f, submodule.whole(m), on_whole(f, b), c, span.whole_basis(source))
}

fn test_identity() -> Bool {
    let r = ring.integers;
    let m = semimodule.regular(r.base);
    let f = linear_map.identity(m);
    let b = span.transfer(span.zero_basis(m), submodule.kernel(f), _ => h => h, _ => h => h);
    let c = span.image_basis(f, (_, _, eq) => eq, span.whole_basis(coordinates.regular(r.base)));
    let d = basis(r, m, m, f, b, c).dual;
    let j = finite.right[Empty, Unit](());
    if finite.size(d.indices.rows) == finite.one { d.coord(j).apply(-7) == -7 } else { false }
}

fn test_zero_map() -> Bool {
    let r = ring.integers;
    let m = semimodule.regular(r.base);
    let f = linear_map.zero(m, m);
    let b = span.transfer(span.whole_basis(coordinates.regular(r.base)), submodule.kernel(f),
        _ => _ => refl(0), _ => _ => ());
    let c = span.transfer(span.zero_basis(m), submodule.range(f),
        y => h => submodule.Hit[Int, r.base, m, m, f, submodule.whole(m), y] {
            input: 0, inside: (), reaches: Id.reverse(h)
        }, _ => h => Id.reverse(h.reaches));
    let d = basis(r, m, m, f, b, c).dual;
    let i = finite.left[Unit, Empty](());
    if finite.size(d.indices.rows) == finite.one { d.coord(i).apply(-7) == -7 } else { false }
}
