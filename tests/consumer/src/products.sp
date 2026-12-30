import coordinates;
import direct_sum;
import finite;
import grassmann;
import integer;
import linear_map;
import measure;
import monoid;
import ring;
import semimodule;
import semiring;
import span;
import submodule;

infixr:30 ">>" = Id.compose;

# Bounding the size of the sum does not require a basis of the intersection.
fn sum_bound[I: Type@<0>, J: Type@<0>, L: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base],
    p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    b: span.BasisOf[I, R, r.base, m, p], c: span.BasisOf[J, R, r.base, m, q],
    total: span.BasisOf[L, R, r.base, m, submodule.sum(p, q)]
) -> measure.at_most(finite.size(total.indices.rows), finite.size(c.indices.rows) + finite.size(b.indices.rows)) {
    let expand = submodule.sum_mono(p, q, span.generated(m, b.indices, b.vector), span.generated(m, c.indices, c.vector),
        x => h => b.express(x, h), x => h => c.express(x, h));
    grassmann.independent_le_sum(r, comm, distinct, m, b.indices, c.indices, b.vector, c.vector,
        total.equal, total.indices, total.vector, total.independent, i => expand(total.vector(i))(total.member(i)))
}

# The kernel and image bases can be used separately over a semiring.
fn kernel_vector[K: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m],
    g: monoid.Inverses[m.V, m.add], closed: (x: m.V) -> q.contains(x) -> q.contains(g.inv(x)),
    b: span.BasisOf[K, R, s, m, submodule.inter(p, q)], i: K
) -> (grassmann.kernel_basis(p, q, g, closed, b).vector(i) ~= finite.pair(b.vector(i), g.inv(b.vector(i)))) {
    refl(finite.pair(b.vector(i), g.inv(b.vector(i))))
}

fn image_preimage[L: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m],
    b: span.BasisOf[L, R, s, m, submodule.sum(p, q)], j: L
) -> (linear_map.addition(m).apply(grassmann.image_basis(p, q, b).member(j).input) ~= b.vector(j)) {
    grassmann.image_basis(p, q, b).member(j).reaches
}

fn adapted_size[K: Type@<0>, L: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base],
    p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    meet: span.BasisOf[K, R, r.base, m, submodule.inter(p, q)],
    total: span.BasisOf[L, R, r.base, m, submodule.sum(p, q)]
) -> (finite.size(grassmann.adapted_basis(r, m, p, q, meet, total).indices.rows) ~=
    finite.size(total.indices.rows) + finite.size(meet.indices.rows)) {
        finite.either_size(meet.indices, total.indices)
    }

# A linear map out of a product can be recovered from its two restrictions.
fn recover_map[R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s], t: semimodule.Left[R, s]
](
    h: linear_map.Map[R, s, semimodule.product(m, n), t], v: finite.Pair[m.V, n.V]
) -> (linear_map.copair(linear_map.compose(h, linear_map.inl(m, n)),
    linear_map.compose(h, linear_map.inr(m, n))).apply(v) ~= h.apply(v)) {
        let f = linear_map.compose(h, linear_map.inl(m, n));
        let g = linear_map.compose(h, linear_map.inr(m, n));
        Id.reverse(linear_map.copair_unique(f, g, h, x => refl(f.apply(x)), y => refl(g.apply(y)), v))
    }

fn killed_intersection[K: Type@<0>, L: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base],
    p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    meet: span.BasisOf[K, R, r.base, m, submodule.inter(p, q)],
    total: span.BasisOf[L, R, r.base, m, submodule.sum(p, q)], i: K
) -> (linear_map.addition(m).apply(grassmann.adapted_basis(r, m, p, q, meet, total).vector(finite.left[K, L](i))) ~=
    m.add.unit) {
        Id.map(linear_map.addition(m).apply, grassmann.adapted_left(r, m, p, q, meet, total, i)) >>
            monoid.right_inverse(semimodule.negatives(r, m), meet.vector(i))
    }

fn lifted_sum[K: Type@<0>, L: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base],
    p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    meet: span.BasisOf[K, R, r.base, m, submodule.inter(p, q)],
    total: span.BasisOf[L, R, r.base, m, submodule.sum(p, q)], j: L
) -> (linear_map.addition(m).apply(grassmann.adapted_basis(r, m, p, q, meet, total).vector(finite.right[K, L](j))) ~=
    total.vector(j)) {
        Id.map(linear_map.addition(m).apply, grassmann.adapted_right(r, m, p, q, meet, total, j)) >> total.member(j).total
    }

static scalars = ring.integers.base;
static line = semimodule.regular(scalars);
static plane = semimodule.plane(scalars);
static space = semimodule.product(line, plane);
static all = submodule.whole(line);
static zero = submodule.zero(line);
static xy = submodule.product(all, submodule.product(all, zero));
static xz = submodule.product(all, submodule.product(zero, all));

fn split(x: finite.Pair[Int, finite.Pair[Int, Int]]) -> submodule.Summands[Int, scalars, space, xy, xz, x] {
    let a = direct_sum.axes(line, line).split(x.snd);
    let u = finite.pair(x.fst, a.left);
    let v = finite.pair(0, a.right);
    submodule.Summands[Int, scalars, space, xy, xz, x] {
        left: u, right: v,
        in_left: finite.pair((), finite.pair((), a.in_left)), in_right: finite.pair((), finite.pair(a.in_right, ())),
        total: finite.pair_equal(space.add.join(u, v), x, scalars.add.right(x.fst), a.total)
    }
}

fn intersection() -> span.BasisOf[Either[Unit, Empty], Int, scalars, space, submodule.inter(xy, xz)] {
    let b = direct_sum.product_basis(span.whole_basis(coordinates.regular(scalars)), span.zero_basis(plane));
    span.transfer(b, submodule.inter(xy, xz),
        _ => h => finite.pair(finite.pair((), finite.pair((), Id.map(v => v.snd, h.snd))),
            finite.pair((), finite.pair(Id.map(v => v.fst, h.snd), ()))),
        x => h => finite.pair((), finite.pair_equal(x.snd, plane.add.unit, h.snd.snd.fst, h.fst.snd.snd)))
}

fn total() -> span.BasisOf[Either[Unit, Bool], Int, scalars, space, submodule.sum(xy, xz)] {
    let b = direct_sum.product_basis(span.whole_basis(coordinates.regular(scalars)), span.whole_basis(coordinates.plane(scalars)));
    span.transfer(b, submodule.sum(xy, xz), x => _ => split(x), _ => _ => finite.pair((), ()))
}

fn plane_sizes() -> (finite.size(total().indices.rows) + finite.size(intersection().indices.rows) ~=
    finite.next(finite.one) + finite.next(finite.one)) {
        let unit = span.whole_basis(coordinates.regular(scalars));
        let empty = span.zero_basis(line);
        let p = direct_sum.product_basis(unit, direct_sum.product_basis(unit, empty));
        let q = direct_sum.product_basis(unit, direct_sum.product_basis(empty, unit));
        grassmann.formula(ring.integers, ring.int_comm, integer.one_ne_zero, space, xy, xz, p, q, intersection(), total())
    }

pub fn test_two_planes() -> Bool {
    let v = finite.pair(-3, finite.pair(4, -2));
    let h = split(v);
    let w = submodule.sum_le_image_add(xy, xz)(v)(h);
    let t = submodule.image_add_le_sum(xy, xz)(v)(w);
    let b = total();
    let c = b.express(v, t);
    let i = finite.right[Unit, Bool](false);
    let j = finite.right[Unit, Bool](true);
    let first = finite.left[Unit, Bool](());
    if (w.input.fst.fst == -3, w.input.snd.snd.snd == -2, t.left.snd.fst == 4,
        c.coeff(i) == 4, c.coeff(j) == -2, c.coeff(first) == -3) {
            finite.size(intersection().indices.rows) == finite.one
        } else { false }
}
