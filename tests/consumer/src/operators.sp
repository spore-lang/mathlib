import bilinear;
import coordinates;
import fields;
import finite;
import linear_map;
import monoid;
import ring;
import semimodule;
import semiring;
import submodule;

infixr:30 ">>" = Id.compose;

fn composite[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n], g: linear_map.Map[R, s, m, m], x: m.V
) -> (f.apply(g.apply(x)) ~= linear_map.compose(f, g).apply(x)) {
    refl(f.apply(g.apply(x)))
}

fn operator_at[R: Type@<0>, r: ring.Ring[R], m: semimodule.Left[R, r.base]](
    comm: monoid.Commutative(r.base.mul), f: linear_map.Map[R, r.base, m, m], g: linear_map.Map[R, r.base, m, m],
    c: R, x: m.V
) -> (
    linear_map.sub(linear_map.compose(f, g), linear_map.scale(m, c, a => comm(c, a)),
        semimodule.negatives(r, m)).apply(x) ~=
        m.add.join(f.apply(g.apply(x)), semimodule.negatives(r, m).inv(m.scale(c, x)))
) {
    refl(m.add.join(f.apply(g.apply(x)), semimodule.negatives(r, m).inv(m.scale(c, x))))
}

fn expand_left[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    b: bilinear.Map[R, s, m, m, semimodule.regular(s)], c: R, x: m.V, y: m.V
) -> (
    b.apply(m.add.join(m.scale(c, x), y), y) ~= s.add.join(s.mul.join(c, b.apply(x, y)), b.apply(y, y))
) {
    let h = bilinear.fix_right(b, y);
    h.laws.add(m.scale(c, x), y) >> Id.map(t => s.add.join(t, h.apply(y)), h.laws.scale(c, x))
}

fn det_shear[R: Type@<0>](r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), a: R) -> (
    bilinear.det_pair(r, comm).apply(finite.pair(r.base.mul.unit, a), finite.pair(r.base.add.unit, r.base.mul.unit)) ~=
        r.base.mul.unit
) {
    let s = r.base;
    bilinear.det_pair_apply(r, comm, finite.pair(s.mul.unit, a), finite.pair(s.add.unit, s.mul.unit)) >>
        Id.map(t => s.add.join(t, r.negatives.inv(s.mul.join(s.add.unit, a))), s.mul.left(s.mul.unit)) >>
        Id.map(t => s.add.join(s.mul.unit, t), Id.map(r.negatives.inv, s.zero_mul(a)) >> monoid.inverse_unit(r.negatives)) >>
        s.add.right(s.mul.unit)
}

pub open fn shear[R: Type@<0>](s: semiring.Semiring[R], a: R) -> (
    linear_map.Map[R, s, semimodule.plane(s), semimodule.plane(s)]
) {
    let m = semimodule.regular(s);
    let x = linear_map.first(m, m);
    let y = linear_map.second(m, m);
    # Keep the computation first-order; the composite supplies its laws without a second proof.
    let f = (v: finite.Pair[R, R]) => finite.pair(s.add.join(v.fst, s.mul.join(v.snd, a)), v.snd);
    let proof = linear_map.pair(linear_map.add(x, linear_map.compose(linear_map.extend(m, a), y)), y);
    linear_map.Map[R, s, semimodule.plane(s), semimodule.plane(s)] { apply: f, laws: proof.laws }
}

fn shear_combination[I: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], a: R, xs: List[I], coeff: I -> R, v: I -> finite.Pair[R, R]
) -> (
    shear(s, a).apply(semimodule.combine(semimodule.plane(s), xs, coeff, v)) ~=
        semimodule.combine(semimodule.plane(s), xs, coeff, i => shear(s, a).apply(v(i)))
) {
    linear_map.map_combine(shear(s, a), xs, coeff, v)
}

fn shear_kernel[R: Type@<0>](s: semiring.Semiring[R], a: R) -> submodule.Included(
    submodule.kernel(shear(s, a)), submodule.zero(semimodule.plane(s))
) {
    (v: finite.Pair[R, R]) => h => {
        let first = Id.map((p: finite.Pair[R, R]) => p.fst, h);
        let second = Id.map((p: finite.Pair[R, R]) => p.snd, h);
        let remove = Id.map(t => s.add.join(v.fst, s.mul.join(t, a)), second) >>
            Id.map(t => s.add.join(v.fst, t), s.zero_mul(a)) >> s.add.right(v.fst);
        finite.pair_equal(v, finite.pair(s.add.unit, s.add.unit), Id.reverse(remove) >> first, second)
    }
}

fn shear_injective[R: Type@<0>](
    r: ring.Ring[R], a: R, x: finite.Pair[R, R], y: finite.Pair[R, R],
    same: shear(r.base, a).apply(x) ~= shear(r.base, a).apply(y)
) -> (x ~= y) {
    submodule.injective_of_kernel(shear(r.base, a), semimodule.negatives(r, semimodule.plane(r.base)),
        shear_kernel(r.base, a), x, y, same)
}

fn columns[R: Type@<0>](s: semiring.Semiring[R], a: R, i: Bool) -> finite.Pair[R, R] {
    if i { finite.pair(a, s.mul.unit) } else { finite.pair(s.mul.unit, s.add.unit) }
}

fn on_axis[R: Type@<0>](s: semiring.Semiring[R], a: R, i: Bool) -> (
    shear(s, a).apply(coordinates.plane(s).dual.vector(i)) ~= columns(s, a, i)
) {
    match i {
        Bool.False {} => finite.pair_equal(shear(s, a).apply(finite.pair(s.mul.unit, s.add.unit)),
            columns(s, a, false), Id.map(t => s.add.join(s.mul.unit, t), s.zero_mul(a)) >> s.add.right(s.mul.unit),
            refl(s.add.unit)),
        Bool.True {} => finite.pair_equal(shear(s, a).apply(finite.pair(s.add.unit, s.mul.unit)),
            columns(s, a, true), s.add.left(s.mul.join(s.mul.unit, a)) >> s.mul.left(a), refl(s.mul.unit))
    }
}

fn shear_from_columns[R: Type@<0>](s: semiring.Semiring[R], a: R, x: finite.Pair[R, R]) -> (
    shear(s, a).apply(x) ~=
        coordinates.extend(coordinates.plane(s).dual, semimodule.plane(s), i => columns(s, a, i)).apply(x)
) {
    coordinates.extend_unique(coordinates.plane(s), i => columns(s, a, i), shear(s, a), i => on_axis(s, a, i), x)
}

fn include_first[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
) -> linear_map.Map[R, s, m, semimodule.product(m, n)] {
    linear_map.pair(linear_map.identity(m), linear_map.zero(m, n))
}

fn range_in_kernel[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
) -> submodule.Included(submodule.range(include_first(m, n)), submodule.kernel(linear_map.second(m, n))) {
    submodule.range_le_kernel(include_first(m, n), linear_map.second(m, n), _ => refl(n.add.unit))
}

fn kernel_in_range[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
) -> submodule.Included(submodule.kernel(linear_map.second(m, n)), submodule.range(include_first(m, n))) {
    let f = include_first(m, n);
    (v: finite.Pair[m.V, n.V]) => h =>
        submodule.Hit[R, s, m, semimodule.product(m, n), f, submodule.whole(m), v] {
            input: v.fst, inside: (), reaches: finite.pair_equal(f.apply(v.fst), v, refl(v.fst), Id.reverse(h))
        }
}

pub fn test_from_columns() -> Bool {
    let s = ring.integers.base;
    let f = coordinates.extend(coordinates.plane(s).dual, semimodule.plane(s), i => columns(s, 3, i));
    let v: finite.Pair[Int, Int] = f.apply(finite.pair(2, -3));
    if v.fst == -7 { v.snd == -3 } else { false }
}

pub fn test_shear() -> Bool {
    let s = ring.integers.base;
    let v: finite.Pair[Int, Int] = shear(s, 3).apply(finite.pair(2, -3));
    if (v.fst == -7, v.snd == -3) {
        let u: finite.Pair[Int, Int] = shear(s, -3).apply(v);
        if u.fst == 2 { u.snd == -3 } else { false }
    } else { false }
}

pub fn test_binary_plane() -> Bool {
    let f = fields.bits;
    let d = bilinear.det_pair(f.scalars, f.comm);
    let x = finite.pair(true, true);
    let y = finite.pair(false, true);
    if d.apply(x, x) { false } else { d.apply(x, y) }
}
