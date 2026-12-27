import coordinates;
import dimension;
import direct_sum;
import fields;
import finite;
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

pub fn test_axis_basis() -> Bool {
    let d = direct_sum.axes(line, line);
    let unit = span.whole_basis(coordinates.regular(semiring.naturals));
    let id = linear_map.identity(line);
    let zero = linear_map.zero(line, line);
    let h = linear_map.pair(id, zero);
    let k = linear_map.pair(zero, id);
    let p = submodule.kernel(linear_map.second(line, line));
    let a = span.transfer(span.image_basis(h, (x, y, same) => Id.map(v => v.fst, same), unit), p,
        submodule.range_le_kernel(h, linear_map.second(line, line), _ => refl(finite.zero)),
        (v: finite.Pair[Nat, Nat]) => t => submodule.Hit[Nat, semiring.naturals, line, plane, h, submodule.whole(line), v] {
            input: v.fst, inside: (), reaches: finite.pair_equal(h.apply(v.fst), v, refl(v.fst), Id.reverse(t))
    });
    let b = span.transfer(span.image_basis(k, (x, y, same) => Id.map(v => v.snd, same), unit), vertical,
        submodule.range_le_kernel(k, linear_map.first(line, line), _ => refl(finite.zero)),
        (v: finite.Pair[Nat, Nat]) => t => submodule.Hit[Nat, semiring.naturals, line, plane, k, submodule.whole(line), v] {
            input: v.snd, inside: (), reaches: finite.pair_equal(k.apply(v.snd), v, Id.reverse(t), refl(v.snd))
    });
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
