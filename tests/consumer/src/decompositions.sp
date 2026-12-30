import coordinates;
import dimension;
import direct_sum;
import fields;
import finite;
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

static plane = semimodule.plane(semiring.naturals);
static line = semimodule.regular(semiring.naturals);
static vertical = submodule.kernel(linear_map.first(line, line));

# This cone contains the horizontal axis but meets the vertical axis only at zero.
static cone = submodule.Submodule[Nat, semiring.naturals, plane] {
    contains: v => measure.at_most(v.snd, v.fst),
    zero: refl(true),
    add: (x, y, h, k) => measure.add_bound(x.snd, x.fst, y.snd, y.fst, h, k),
    scale: (a, x, h) => Id.map(t => t <= a * x.fst, semiring.nat_comm(a, x.snd)) >>
        Id.map(t => x.snd * a <= t, semiring.nat_comm(a, x.fst)) >> measure.scale(a, x.snd, x.fst, h)
};

fn disjoint() -> submodule.Included(submodule.inter(cone, vertical), submodule.zero(plane)) {
    (x: finite.Pair[Nat, Nat]) => h => finite.pair_equal(x, plane.add.unit, h.snd,
        measure.below_zero(x.snd, Id.map(t => x.snd <= t, Id.reverse(h.snd)) >> h.fst))
}

fn axes(x: finite.Pair[Nat, Nat]) -> submodule.Summands[Nat, semiring.naturals, plane, cone, vertical, x] {
    let u = finite.pair(x.fst, finite.zero);
    let v = finite.pair(finite.zero, x.snd);
    submodule.Summands[Nat, semiring.naturals, plane, cone, vertical, x] {
        left: u, right: v, in_left: refl(true), in_right: refl(finite.zero),
        total: finite.pair_equal(plane.add.join(u, v), x, refl(x.fst), measure.zero_left(x.snd))
    }
}

# Yet (1, 1) belongs to the cone itself, so the decomposition along the axes is not unique.
fn not_direct(unique: direct_sum.Direct(cone, vertical)) -> Empty {
    let x = finite.pair(finite.one, finite.one);
    let b = submodule.le_sum_left(cone, vertical)(x)(refl(true));
    let same = unique(x, axes(x), b);
    fields.bits.distinct(Id.map(measure.is_zero, Id.map(v => v.snd, same.fst)))
}

pub fn test_two_splits() -> Bool {
    let one = finite.one;
    let two = finite.next(one);
    let x = finite.pair(one, one);
    let a = axes(x);
    let b = submodule.le_sum_left(cone, vertical)(x)(refl(true));
    let t = submodule.sum(cone, vertical);
    let c = t.add(x, x, a, b);
    let d = t.scale(two, plane.add.join(x, x), c);
    if (a.right.snd == one, b.right.snd == finite.zero, d.left.fst == two + two) {
        if d.left.snd == two { d.right.snd == two } else { false }
    } else { false }
}

fn sum_of_projections[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m]
](d: direct_sum.Complementary[R, s, m, p, q], x: m.V) -> (
    m.add.join(direct_sum.project(direct_sum.swap(d)).apply(x), direct_sum.project(d).apply(x)) ~= x
) {
    d.split(x).total
}

fn recover_projection[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    h: linear_map.Map[R, s, m, m], g: monoid.Inverses[m.V, m.add],
    idem: (x: m.V) -> (h.apply(h.apply(x)) ~= h.apply(x)), x: m.V
) -> (h.apply(x) ~= direct_sum.project(direct_sum.of_idempotent(h, g, idem)).apply(x)) {
    direct_sum.project_unique(direct_sum.of_idempotent(h, g, idem), h, _ => t => t, direct_sum.fixes_range(h, idem), x)
}

# The shear (a,b) ↦ (a+b,b) is injective over ℕ but does not fill the plane.
static shear = linear_map.pair(linear_map.addition(line), linear_map.second(line, line));
static wedge = submodule.range(shear);

fn shear_injective(x: finite.Pair[Nat, Nat], y: finite.Pair[Nat, Nat], h: shear.apply(x) ~= shear.apply(y)) -> (x ~= y) {
    let second = Id.map(v => v.snd, h);
    let eq = Id.map(v => v.fst, h) >> Id.map(t => y.fst + t, Id.reverse(second));
    let first = monoid.cancel_right(ring.integers.negatives, Int.of_nat(x.snd), Int.of_nat(x.fst), Int.of_nat(y.fst),
        Id.map(Int.of_nat, eq));
    finite.pair_equal(x, y, Id.map(integer.magnitude, first), second)
}

fn intersection_basis() -> span.BasisOf[Empty, Nat, semiring.naturals, plane, submodule.inter(wedge, vertical)] {
    let k = submodule.inter(wedge, vertical);
    let inside = submodule.image_le(shear, submodule.whole(plane), cone, (x: finite.Pair[Nat, Nat]) => _ =>
        Id.map(t => t <= x.fst + x.snd, Id.reverse(measure.zero_left(x.snd))) >>
            measure.add_bound(finite.zero, x.fst, x.snd, x.snd, refl(true), measure.reflexive(x.snd)));
    span.transfer(span.zero_basis(plane), k, _ => h => Id.transport(k.contains, Id.reverse(h), k.zero),
        x => h => disjoint()(x)(finite.pair(inside(x)(h.fst), h.snd)))
}

fn full_basis() -> span.BasisOf[Bool, Nat, semiring.naturals, plane, submodule.sum(wedge, vertical)] {
    let b = span.whole_basis(coordinates.plane(semiring.naturals));
    span.transfer(b, submodule.sum(wedge, vertical), x => _ => {
        let a = axes(x);
        submodule.Summands[Nat, semiring.naturals, plane, wedge, vertical, x] {
            left: a.left, right: a.right,
            in_left: submodule.hit(shear, submodule.whole(plane), finite.pair(x.fst, finite.zero), ()),
            in_right: a.in_right, total: a.total
        }
    }, _ => _ => ())
}

fn wedge_basis() -> span.BasisOf[Bool, Nat, semiring.naturals, plane, wedge] {
    span.image_basis(shear, shear_injective, span.whole_basis(coordinates.plane(semiring.naturals)))
}

fn vertical_basis() -> span.BasisOf[Unit, Nat, semiring.naturals, plane, vertical] {
    let k = linear_map.inr(line, line);
    let unit = span.whole_basis(coordinates.regular(semiring.naturals));
    span.transfer(span.image_basis(k, (x, y, same) => Id.map(v => v.snd, same), unit), vertical,
        submodule.range_le_kernel(k, linear_map.first(line, line), _ => refl(finite.zero)),
        (v: finite.Pair[Nat, Nat]) => t => submodule.Hit[Nat, semiring.naturals, line, plane, k, submodule.whole(line), v] {
            input: v.snd, inside: (), reaches: finite.pair_equal(k.apply(v.snd), v, Id.reverse(t), refl(v.snd))
    })
}

# All four submodules have finite bases, but the putative formula would give 2 + 0 = 1 + 2.
fn no_semiring_formula(h: finite.size(full_basis().indices.rows) + finite.size(intersection_basis().indices.rows) ~=
    finite.size(vertical_basis().indices.rows) + finite.size(wedge_basis().indices.rows)) -> Empty {
        fields.bits.distinct(Id.map(n => n <= finite.next(finite.one), h))
    }

pub fn test_wedge() -> Bool {
    let two = finite.next(finite.one);
    let v = finite.pair(two, finite.one);
    let b = wedge_basis();
    let h = submodule.hit(shear, submodule.whole(plane), v, ());
    let e = b.express(shear.apply(v), h);
    let x = finite.size(full_basis().indices.rows) + finite.size(intersection_basis().indices.rows);
    let y = finite.size(vertical_basis().indices.rows) + finite.size(b.indices.rows);
    if (e.coeff(false) == two, e.coeff(true) == finite.one, x == two) { y == finite.next(two) } else { false }
}

pub fn test_axis_basis() -> Bool {
    let d = direct_sum.axes(line, line);
    let unit = span.whole_basis(coordinates.regular(semiring.naturals));
    let h = linear_map.inl(line, line);
    let p = submodule.kernel(linear_map.second(line, line));
    let a = span.transfer(span.image_basis(h, (x, y, same) => Id.map(v => v.fst, same), unit), p,
        submodule.range_le_kernel(h, linear_map.second(line, line), _ => refl(finite.zero)),
        (v: finite.Pair[Nat, Nat]) => t => submodule.Hit[Nat, semiring.naturals, line, plane, h, submodule.whole(line), v] {
            input: v.fst, inside: (), reaches: finite.pair_equal(h.apply(v.fst), v, refl(v.fst), Id.reverse(t))
    });
    let b = vertical_basis();
    let basis = direct_sum.basis(d, a, b);
    let x = finite.pair(finite.next(finite.one), finite.one);
    let l = basis.dual.coord(finite.left[Unit, Unit](())).apply(x);
    let r = basis.dual.coord(finite.right[Unit, Unit](())).apply(x);
    let y = coordinates.synthesize(basis.dual, finite.concat[Unit, Unit, Nat](_ => l, _ => r));
    if (l == x.fst, r == x.snd, y.fst == x.fst) { y.snd == x.snd } else { false }
}

fn complementary_size[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    d: direct_sum.Complementary[R, r.base, m, p, q], b: span.BasisOf[I, R, r.base, m, p],
    c: span.BasisOf[J, R, r.base, m, q], whole: coordinates.Basis[K, R, r.base, m]
) -> (finite.size(c.indices.rows) + finite.size(b.indices.rows) ~= finite.size(whole.dual.indices.rows)) {
    let total = span.transfer(span.whole_basis(whole), submodule.sum(p, q), x => _ => d.split(x), _ => _ => ());
    dimension.direct_sum_size(r, comm, distinct, m, p, q, b, c, d.unique, total)
}
