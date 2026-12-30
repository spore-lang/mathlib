@doc.module("Internal direct sums of two submodules and the projections associated to complementary summands.")

import coordinates;
import equality;
import finite;
import linear_map;
import monoid;
import projection;
import ring;
import semimodule;
import semiring;
import span;
import submodule;

infixr:30 ">>" = Id.compose;

## Decompositions of the same vector have equal components. Their membership witnesses need not agree.
## The sum need not contain every vector.
pub open fn Direct[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
) -> Type {
    (x: m.V, a: submodule.Summands[R, s, m, p, q, x], b: submodule.Summands[R, s, m, p, q, x]) ->
        finite.Pair[a.left ~= b.left, a.right ~= b.right]
}

## Uniqueness of components is symmetric, even if some vectors have no decomposition.
pub fn symm[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m], unique: Direct(p, q)
) -> Direct(q, p) {
    let flip = submodule.swap_sum(q, p);
    (x, a, b) => {
        let same = unique(x, flip(x)(a), flip(x)(b));
        finite.pair(same.snd, same.fst)
    }
}

## Shrinking either submodule preserves uniqueness of components.
pub fn mono[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m],
    a: submodule.Submodule[R, s, m], b: submodule.Submodule[R, s, m],
    left: submodule.Included(p, a), right: submodule.Included(q, b), unique: Direct(a, b)
) -> Direct(p, q) {
    let extend = submodule.sum_mono(p, q, a, b, left, right);
    (x, h, k) => unique(x, extend(x)(h), extend(x)(k))
}

## Uniqueness of the two components forces the intersection to be zero, even over a semiring.
pub fn disjoint[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m], unique: Direct(p, q)
) -> submodule.Included(submodule.inter(p, q), submodule.zero(m)) {
    x => h => unique(x, submodule.le_sum_left(p, q)(x)(h.fst), submodule.le_sum_right(p, q)(x)(h.snd)).fst
}

## Over a ring a zero intersection suffices for uniqueness. The difference of two left components
## also belongs to the right submodule. This implication can fail over a semiring.
pub fn of_disjoint[R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base],
    p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    trivial: submodule.Included(submodule.inter(p, q), submodule.zero(m))
) -> Direct(p, q) {
    let g = semimodule.negatives(r, m);
    let minus = r.negatives.inv(r.base.mul.unit);
    let add = m.add;
    (x, a, b) => {
        let w = add.join(a.left, g.inv(b.left));
        let left = monoid.div_mul(g, a.left, b.left);
        let right = monoid.cancel_left(g, b.left, add.join(w, a.right), b.right,
            Id.reverse(add.assoc(b.left, w, a.right)) >>
                Id.map(t => add.join(t, a.right), m.comm(b.left, w) >> left) >> a.total >> Id.reverse(b.total));
        let in_p = p.add(a.left, g.inv(b.left), a.in_left, p.scale(minus, b.left, b.in_left));
        let in_q = q.add(b.right, g.inv(a.right), b.in_right, q.scale(minus, a.right, a.in_right));
        let same = monoid.cancel_right(g, a.right, add.join(b.right, g.inv(a.right)), w,
            monoid.div_mul(g, b.right, a.right) >> Id.reverse(right));
        let zero = trivial(w)(finite.pair(in_p, Id.transport(q.contains, same, in_q)));
        finite.pair(Id.reverse(left) >> Id.map(t => add.join(t, b.left), zero) >> add.left(b.left),
            Id.reverse(add.left(a.right)) >> Id.map(t => add.join(t, a.right), Id.reverse(zero)) >> right)
    }
}

## A decomposition of every vector with unique components, without a choice principle.
pub type Complementary[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
] {
    ## Returns both components with their membership witnesses.
    pub field split: (x: m.V) -> submodule.Summands[R, s, m, p, q, x];
    ## The two components depend only on the vector.
    pub field unique: Direct(p, q);
}

## Projection onto the right summand along the left one. Linearity follows from uniqueness, without subtraction.
pub open fn project[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](d: Complementary[R, s, m, p, q]) -> linear_map.Map[R, s, m, m] {
    let t = submodule.sum(p, q);
    let f = (x: m.V) => d.split(x).right;
    linear_map.Map[R, s, m, m] {
        apply: f,
        laws: linear_map.Laws[R, s, m, m, f] {
            zero: d.unique(m.add.unit, d.split(m.add.unit), t.zero).snd,
            add: (x, y) => d.unique(m.add.join(x, y), d.split(m.add.join(x, y)),
                t.add(x, y, d.split(x), d.split(y))).snd,
            scale: (a, x) => d.unique(m.scale(a, x), d.split(m.scale(a, x)), t.scale(a, x, d.split(x))).snd
        }
    }
}

## Swaps the two summands, so the same projection construction gives the other component.
pub open fn swap[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](d: Complementary[R, s, m, p, q]) -> Complementary[R, s, m, q, p] {
    Complementary[R, s, m, q, p] {
        split: x => submodule.swap_sum(p, q)(x)(d.split(x)), unique: symm(p, q, d.unique)
    }
}

## Projection sends every member of the left submodule to zero.
pub fn le_kernel[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](d: Complementary[R, s, m, p, q]) -> submodule.Included(p, submodule.kernel(project(d))) {
    x => h => d.unique(x, d.split(x), submodule.le_sum_left(p, q)(x)(h)).snd
}

## Projection fixes every member of the right submodule.
pub fn fixes[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](d: Complementary[R, s, m, p, q], x: m.V, h: q.contains(x)) -> (project(d).apply(x) ~= x) {
    d.unique(x, d.split(x), submodule.le_sum_right(p, q)(x)(h)).snd
}

## Applying the projection again leaves the right component unchanged.
pub fn idempotent[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](d: Complementary[R, s, m, p, q], x: m.V) -> (project(d).apply(project(d).apply(x)) ~= project(d).apply(x)) {
    fixes(d, project(d).apply(x), d.split(x).in_right)
}

## Every vector killed by the projection belongs to the left submodule.
pub fn kernel_le[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](d: Complementary[R, s, m, p, q]) -> submodule.Included(submodule.kernel(project(d)), p) {
    x => h => {
        let a = d.split(x);
        let same = Id.reverse(m.add.right(a.left)) >> Id.map(t => m.add.join(a.left, t), Id.reverse(h)) >> a.total;
        Id.transport(p.contains, same, a.in_left)
    }
}

## The right submodule contains the range of the projection.
pub fn range_le[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](d: Complementary[R, s, m, p, q]) -> submodule.Included(submodule.range(project(d)), q) {
    x => h => Id.transport(q.contains, h.reaches, d.split(h.input).in_right)
}

## Every member of the right submodule is its own preimage under the projection.
pub fn le_range[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](d: Complementary[R, s, m, p, q]) -> submodule.Included(q, submodule.range(project(d))) {
    x => h => submodule.Hit[R, s, m, m, project(d), submodule.whole(m), x] {
        input: x, inside: (), reaches: fixes(d, x, h)
    }
}

## In any given decomposition, a linear map that kills the left submodule and fixes the right one
## recovers the right component. No global splitting is required.
pub fn apply_sum[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m], x: m.V
](
    f: linear_map.Map[R, s, m, m], a: submodule.Summands[R, s, m, p, q, x],
    zero: submodule.Included(p, submodule.kernel(f)), fixed: (v: m.V) -> q.contains(v) -> (f.apply(v) ~= v)
) -> (f.apply(x) ~= a.right) {
    Id.map(f.apply, Id.reverse(a.total)) >> f.laws.add(a.left, a.right) >>
        Id.map(t => m.add.join(t, f.apply(a.right)), zero(a.left)(a.in_left)) >>
        m.add.left(f.apply(a.right)) >> fixed(a.right)(a.in_right)
}

## A linear map that kills the left submodule and fixes the right one agrees with the projection everywhere.
pub fn project_unique[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](
    d: Complementary[R, s, m, p, q], f: linear_map.Map[R, s, m, m],
    zero: submodule.Included(p, submodule.kernel(f)), fixed: (x: m.V) -> q.contains(x) -> (f.apply(x) ~= x), x: m.V
) -> (f.apply(x) ~= project(d).apply(x)) {
    apply_sum(f, d.split(x), zero, fixed)
}

## An idempotent fixes every vector in its range, with no assumption about additive inverses.
pub fn fixes_range[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    h: linear_map.Map[R, s, m, m], idem: (x: m.V) -> (h.apply(h.apply(x)) ~= h.apply(x))
) -> (x: m.V) -> submodule.range(h).contains(x) -> (h.apply(x) ~= x) {
    x => v => Id.map(h.apply, Id.reverse(v.reaches)) >> idem(v.input) >> v.reaches
}

## The kernel and range of an idempotent are complementary when vectors have additive inverses.
## This splitting needs no basis, finite generation or commutativity of scalar multiplication.
pub fn of_idempotent[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    h: linear_map.Map[R, s, m, m], g: monoid.Inverses[m.V, m.add],
    idem: (x: m.V) -> (h.apply(h.apply(x)) ~= h.apply(x))
) -> Complementary[R, s, m, submodule.kernel(h), submodule.range(h)] {
    let p = submodule.kernel(h);
    let q = submodule.range(h);
    let k = projection.complement(h, g);
    let fixed = fixes_range(h, idem);
    Complementary[R, s, m, p, q] {
        split: x => submodule.Summands[R, s, m, p, q, x] {
            left: k.apply(x), right: h.apply(x),
            in_left: projection.complement_in_kernel(h, g, x, idem(x)),
            in_right: submodule.hit(h, submodule.whole(m), x, ()), total: projection.decompose(h, g, x)
        },
        unique: (x, a, b) => {
            let right = Id.reverse(apply_sum(h, a, _ => t => t, fixed)) >> apply_sum(h, b, _ => t => t, fixed);
            let left = monoid.cancel_right(g, b.right, a.left, b.left,
                Id.map(t => m.add.join(a.left, t), Id.reverse(right)) >> a.total >> Id.reverse(b.total));
            finite.pair(left, right)
        }
    }
}

## Inside `p`, every vector splits into a kernel vector and a combination of the selected preimages.
## Only the image needs a basis.
pub fn restricted_split[I: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base],
    f: linear_map.Map[R, r.base, m, n], p: submodule.Submodule[R, r.base, m],
    c: span.BasisOf[I, R, r.base, n, submodule.image(f, p)]
) -> submodule.Included(p, submodule.sum(submodule.inter(p, submodule.kernel(f)),
    span.generated(m, c.indices, projection.preimages(f, p, c)))) {
        let v = projection.preimages(f, p, c);
        let g = semimodule.negatives(r, m);
        let a = submodule.inter(p, submodule.kernel(f));
        let b = span.generated(m, c.indices, v);
        x => h => {
            let e = c.express(f.apply(x), submodule.hit(f, p, x, h));
            let y = semimodule.combine(m, c.indices.rows, e.coeff, v);
            let inside = submodule.combine(p, c.indices.rows, e.coeff, v, (i, _) => c.member(i).inside);
            let same = projection.map_preimages(f, p, c, e.coeff) >> e.expands;
            let z = m.add.join(x, g.inv(y));
            let member = p.add(x, g.inv(y), h, p.scale(r.negatives.inv(r.base.mul.unit), y, inside));
            let killed = monoid.map_div_eq_unit(linear_map.additive(f), g, x, y, Id.reverse(same));
            submodule.Summands[R, r.base, m, a, b, x] {
                left: z, right: y, in_left: finite.pair(member, killed),
                in_right: span.Expression[I, R, r.base, m, c.indices, v, y] { coeff: e.coeff, expands: refl(y) },
                total: monoid.div_mul(g, x, y)
            }
        }
    }

## With additive inverses on the source, a finite image basis splits it into the kernel and the span
## of the selected preimages. No basis of the kernel is needed.
pub fn of_image_basis[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)], g: monoid.Inverses[m.V, m.add]
) -> Complementary[R, s, m, submodule.kernel(f),
    span.generated(m, c.indices, projection.preimages(f, submodule.whole(m), c))] {
        let p = submodule.kernel(f);
        let q = span.generated(m, c.indices, projection.preimages(f, submodule.whole(m), c));
        let h = projection.representative(f, c);
        let k = projection.kernel(f, c, g);
        Complementary[R, s, m, p, q] {
            split: x => submodule.Summands[R, s, m, p, q, x] {
                left: k.apply(x), right: h.apply(x), in_left: projection.in_kernel(f, c, g, x),
                in_right: projection.representative_span(f, c, x), total: projection.decompose(h, g, x)
            },
            unique: (x, a, b) => {
                let first = projection.decompose_unique(f, c, g, x, a.left, a.right, a.in_left, a.in_right, a.total);
                let second = projection.decompose_unique(f, c, g, x, b.left, b.right, b.in_left, b.in_right, b.total);
                finite.pair(Id.reverse(first.fst) >> second.fst, Id.reverse(first.snd) >> second.snd)
            }
        }
    }

## The two coordinate axes split a product, even if neither additive monoid admits cancellation.
pub fn axes[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
) -> Complementary[R, s, semimodule.product(m, n), submodule.kernel(linear_map.second(m, n)),
    submodule.kernel(linear_map.first(m, n))] {
        let t = semimodule.product(m, n);
        let p = submodule.kernel(linear_map.second(m, n));
        let q = submodule.kernel(linear_map.first(m, n));
        Complementary[R, s, t, p, q] {
            split: (x: finite.Pair[m.V, n.V]) => {
                let u = linear_map.inl(m, n).apply(x.fst);
                let v = linear_map.inr(m, n).apply(x.snd);
                submodule.Summands[R, s, t, p, q, x] {
                    left: u, right: v, in_left: refl(n.add.unit), in_right: refl(m.add.unit),
                    total: linear_map.inl_add_inr(m, n, x)
                }
            },
            unique: (x, a, b) => {
                let same = a.total >> Id.reverse(b.total);
                let first = Id.reverse(m.add.right(a.left.fst)) >>
                    Id.map(v => m.add.join(a.left.fst, v), Id.reverse(a.in_right)) >>
                    Id.map(v => v.fst, same) >> Id.map(v => m.add.join(b.left.fst, v), b.in_right) >>
                    m.add.right(b.left.fst);
                let second = Id.reverse(n.add.left(a.right.snd)) >>
                    Id.map(v => n.add.join(v, a.right.snd), Id.reverse(a.in_left)) >>
                    Id.map(v => v.snd, same) >> Id.map(v => n.add.join(v, b.right.snd), b.in_left) >>
                    n.add.left(b.right.snd);
                finite.pair(finite.pair_equal(a.left, b.left, first, a.in_left >> Id.reverse(b.in_left)),
                    finite.pair_equal(a.right, b.right, a.in_right >> Id.reverse(b.in_right), second))
            }
        }
    }

## If the concatenated family is independent, its two spans form a direct sum.
## Neither index type needs decidable equality.
pub fn of_independent[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], ys: finite.Enumeration[J], u: I -> m.V, v: J -> m.V,
    unique: span.Independent(m, finite.either(xs, ys), finite.concat(u, v))
) -> Direct(span.generated(m, xs, u), span.generated(m, ys, v)) {
    (x, a, b) => {
        let h = span.concat(a.in_left, a.in_right, a.total);
        let k = span.concat(b.in_left, b.in_right, b.total);
        let same = (i: Either[I, J]) => span.coeff_eq(unique, h, k, refl(x), i);
        finite.pair(Id.reverse(a.in_left.expands) >>
            semimodule.combine_coeff_congr(m, xs.rows, a.in_left.coeff, b.in_left.coeff, u,
                i => same(finite.left[I, J](i))) >> b.in_left.expands,
            Id.reverse(a.in_right.expands) >>
                semimodule.combine_coeff_congr(m, ys.rows, a.in_right.coeff, b.in_right.coeff, v,
                    j => same(finite.right[I, J](j))) >> b.in_right.expands)
    }
}

## Two independent families concatenate to an independent family when their spans form a direct sum.
pub fn independent[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], ys: finite.Enumeration[J], u: I -> m.V, v: J -> m.V,
    left: span.Independent(m, xs, u), right: span.Independent(m, ys, v),
    unique: Direct(span.generated(m, xs, u), span.generated(m, ys, v))
) -> span.Independent(m, finite.either(xs, ys), finite.concat(u, v)) {
    let indices = finite.either(xs, ys);
    let vectors = finite.concat(u, v);
    let parts = span.split(m, xs, ys, u, v);
    (a, b, same, k) => {
        let x = semimodule.combine(m, indices.rows, b, vectors);
        let h = parts(x)(span.Expression[Either[I, J], R, s, m, indices, vectors, x] { coeff: a, expands: same });
        let t = parts(x)(span.Expression[Either[I, J], R, s, m, indices, vectors, x] { coeff: b, expands: refl(x) });
        let eq = unique(x, h, t);
        Either.induct[I, J](i => a(i) ~= b(i),
            i => left(h.in_left.coeff, t.in_left.coeff, eq.fst, i),
            j => right(h.in_right.coeff, t.in_right.coeff, eq.snd, j), k)
    }
}

## The two bases together form a basis of their sum if decompositions have unique components.
## The left and right labels distinguish even identical index types. No subtraction or ambient basis is needed.
pub open fn sum_basis[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](
    b: span.BasisOf[I, R, s, m, p], c: span.BasisOf[J, R, s, m, q], unique: Direct(p, q)
) -> span.BasisOf[Either[I, J], R, s, m, submodule.sum(p, q)] {
    let xs = finite.either(b.indices, c.indices);
    let v = finite.concat(b.vector, c.vector);
    let t = submodule.sum(p, q);
    span.BasisOf[Either[I, J], R, s, m, t] {
        indices: xs, equal: equality.either(b.equal, c.equal), vector: v,
        member: z => Either.induct[I, J](k => t.contains(v(k)),
            i => submodule.le_sum_left(p, q)(b.vector(i))(b.member(i)),
            j => submodule.le_sum_right(p, q)(c.vector(j))(c.member(j)), z),
        express: (_, h) => span.concat(b.express(h.left, h.in_left), c.express(h.right, h.in_right), h.total),
        independent: independent(m, b.indices, c.indices, b.vector, c.vector, b.independent, c.independent,
            mono(span.generated(m, b.indices, b.vector), span.generated(m, c.indices, c.vector), p, q,
                span.le(b.indices, b.vector, p, b.member), span.le(c.indices, c.vector, q, c.member), unique))
    }
}

## Bases of complementary submodules give a basis of the ambient semimodule.
pub open fn basis[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](
    d: Complementary[R, s, m, p, q], b: span.BasisOf[I, R, s, m, p], c: span.BasisOf[J, R, s, m, q]
) -> coordinates.Basis[Either[I, J], R, s, m] {
    let a = sum_basis(b, c, d.unique);
    span.basis(m, a.indices, a.equal, a.vector, x => a.express(x, d.split(x)), a.independent)
}

## Two independent families remain independent when placed on separate axes and concatenated.
## Neither family has to span, and the indices need no equality tests.
pub fn product_independent[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s], xs: finite.Enumeration[I], ys: finite.Enumeration[J],
    u: I -> m.V, v: J -> n.V, left: span.Independent(m, xs, u), right: span.Independent(n, ys, v)
) -> span.Independent(semimodule.product(m, n), finite.either(xs, ys),
    finite.concat((i: I) => linear_map.inl(m, n).apply(u(i)), (j: J) => linear_map.inr(m, n).apply(v(j)))) {
        let h = linear_map.inl(m, n);
        let k = linear_map.inr(m, n);
        let a = (i: I) => h.apply(u(i));
        let b = (j: J) => k.apply(v(j));
        let p = submodule.kernel(linear_map.second(m, n));
        let q = submodule.kernel(linear_map.first(m, n));
        let unique = mono(span.generated(semimodule.product(m, n), xs, a),
            span.generated(semimodule.product(m, n), ys, b), p, q,
            span.le(xs, a, p, _ => refl(n.add.unit)), span.le(ys, b, q, _ => refl(m.add.unit)),
            axes(m, n).unique);
        independent(semimodule.product(m, n), xs, ys, a, b,
            span.map_independent(h, (x, y, same) => Id.map(t => t.fst, same), xs, u, left),
            span.map_independent(k, (x, y, same) => Id.map(t => t.snd, same), ys, v, right), unique)
    }

## Builds a basis of the product with a separate tag for each factor.
## Each axis embedding retains the original membership witness in its own coordinate.
pub open fn product_basis[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, n]
](
    b: span.BasisOf[I, R, s, m, p], c: span.BasisOf[J, R, s, n, q]
) -> span.BasisOf[Either[I, J], R, s, semimodule.product(m, n), submodule.product(p, q)] {
    let h = linear_map.inl(m, n);
    let k = linear_map.inr(m, n);
    let space = semimodule.product(m, n);
    let pq = submodule.product(p, q);
    let z = finite.concat((i: I) => h.apply(b.vector(i)), (j: J) => k.apply(c.vector(j)));
    span.BasisOf[Either[I, J], R, s, space, pq] {
        indices: finite.either(b.indices, c.indices), equal: equality.either(b.equal, c.equal), vector: z,
        member: i => Either.induct[I, J](j => pq.contains(z(j)),
            j => finite.pair(b.member(j), q.zero), j => finite.pair(p.zero, c.member(j)), i),
        express: (x, w) => span.concat(span.map(h, b.express(x.fst, w.fst)), span.map(k, c.express(x.snd, w.snd)),
            linear_map.inl_add_inr(m, n, x)),
        independent: product_independent(m, n, b.indices, c.indices, b.vector, c.vector, b.independent, c.independent)
    }
}

fn test_empty_factor() -> Bool {
    let s = semiring.naturals;
    let a = span.whole_basis(coordinates.regular(s));
    let b = product_basis(a, span.zero_basis(semimodule.plane(s)));
    let v = finite.pair(finite.next(finite.one), finite.pair(finite.zero, finite.zero));
    let h = b.express(v, finite.pair((), refl(v.snd)));
    let i = finite.left[Unit, Empty](());
    if (finite.size(b.indices.rows) == finite.one, b.vector(i).fst == finite.one) { h.coeff(i) == v.fst } else { false }
}

fn test_natural_axes() -> Bool {
    let m = semimodule.regular(semiring.naturals);
    let d = axes(m, m);
    let x = finite.pair(finite.one, finite.next(finite.one));
    let u = project(swap(d)).apply(x);
    let v = project(d).apply(x);
    if (u.fst == finite.one, u.snd == finite.zero, v.fst == finite.zero) { v.snd == x.snd } else { false }
}

fn test_diagonal() -> Bool {
    let r = ring.integers;
    let m = semimodule.regular(r.base);
    let f = linear_map.first(m, m);
    let h = linear_map.pair(f, f);
    let d = of_idempotent(h, semimodule.negatives(r, semimodule.plane(r.base)), x => refl(h.apply(x)));
    let x = finite.pair(3, -2);
    let a = d.split(x);
    let other = le_range(d)(a.right)(a.in_right);
    if (a.left.fst == 0, a.left.snd == -5, a.right.fst == 3, a.right.snd == 3, a.in_right.input.snd == -2) {
        other.input.snd == 3
    } else { false }
}
