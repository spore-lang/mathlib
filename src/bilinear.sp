@doc.module("Bilinear maps, partial application, and change of inputs by linear maps.")

import finite;
import linear_map;
import monoid;
import ring;
import semimodule;
import semiring;

## A function of two vector arguments, linear in each separately. The codomain may itself be a semimodule.
pub type Map[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
] {
    ## Evaluates on a vector from each source.
    pub field apply: (m.V, n.V) -> p.V;
    ## Certifies linearity in the first argument for each fixed second argument.
    pub field left: (y: n.V) -> linear_map.Laws[R, s, m, p, x => apply(x, y)];
    ## Certifies linearity in the second argument for each fixed first argument.
    pub field right: (x: m.V) -> linear_map.Laws[R, s, n, p, y => apply(x, y)];
}

## Fixes the second vector, leaving a linear map in the first argument.
pub open fn fix_right[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](b: Map[R, s, m, n, p], y: n.V) -> linear_map.Map[R, s, m, p] {
    linear_map.Map[R, s, m, p] { apply: x => b.apply(x, y), laws: b.left(y) }
}

## Fixes the first vector, leaving a linear map in the second argument.
pub fn fix_left[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](b: Map[R, s, m, n, p], x: m.V) -> linear_map.Map[R, s, n, p] {
    linear_map.Map[R, s, n, p] { apply: y => b.apply(x, y), laws: b.right(x) }
}

## Exchanges the inputs without assuming symmetry or identical source types.
pub fn flip[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](b: Map[R, s, m, n, p]) -> Map[R, s, n, m, p] {
    Map[R, s, n, m, p] { apply: (x, y) => b.apply(y, x), left: b.right, right: b.left }
}

## Applies `f` and `g` to the first and second inputs before evaluating the bilinear map.
pub fn pull[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    p: semimodule.Left[R, s], u: semimodule.Left[R, s], v: semimodule.Left[R, s]
](
    b: Map[R, s, m, n, p], f: linear_map.Map[R, s, u, m], g: linear_map.Map[R, s, v, n]
) -> Map[R, s, u, v, p] {
    Map[R, s, u, v, p] {
        apply: (x, y) => b.apply(f.apply(x), g.apply(y)),
        left: y => linear_map.compose(fix_right(b, g.apply(y)), f).laws,
        right: x => linear_map.compose(fix_left(b, f.apply(x)), g).laws
    }
}

## Applying a linear map to the output preserves bilinearity.
pub fn post[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    p: semimodule.Left[R, s], q: semimodule.Left[R, s]
](f: linear_map.Map[R, s, p, q], b: Map[R, s, m, n, p]) -> Map[R, s, m, n, q] {
    Map[R, s, m, n, q] {
        apply: (x, y) => f.apply(b.apply(x, y)),
        left: y => linear_map.compose(f, fix_right(b, y)).laws,
        right: x => linear_map.compose(f, fix_left(b, x)).laws
    }
}

## Adds two bilinear maps pointwise.
pub fn add[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](b: Map[R, s, m, n, p], c: Map[R, s, m, n, p]) -> Map[R, s, m, n, p] {
    Map[R, s, m, n, p] {
        apply: (x, y) => p.add.join(b.apply(x, y), c.apply(x, y)),
        left: y => linear_map.add(fix_right(b, y), fix_right(c, y)).laws,
        right: x => linear_map.add(fix_left(b, x), fix_left(c, x)).laws
    }
}

## Scalar multiplication is bilinear over a commutative semiring.
## Commutativity is used only for linearity in the vector argument.
pub fn action[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], comm: monoid.Commutative(s.mul)
) -> Map[R, s, semimodule.regular(s), m, m] {
    Map[R, s, semimodule.regular(s), m, m] {
        apply: m.scale,
        left: v => linear_map.extend(m, v).laws,
        right: a => linear_map.scale(m, a, b => comm(a, b)).laws
    }
}

## The two-coordinate dot product `x₁y₁ + x₂y₂` over a commutative semiring.
pub fn dot_pair[R: Type@<0>](
    s: semiring.Semiring[R], comm: monoid.Commutative(s.mul)
) -> Map[R, s, semimodule.plane(s), semimodule.plane(s), semimodule.regular(s)] {
    let m = semimodule.regular(s);
    let times = action(m, comm);
    let first = linear_map.first(m, m);
    let second = linear_map.second(m, m);
    add(pull(times, first, first), pull(times, second, second))
}

## Forms the alternating part `b(x, y) - b(y, x)` without dividing by two.
## This works in characteristic two as well.
pub fn alternate[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    b: Map[R, s, m, m, n], negatives: monoid.Inverses[n.V, n.add]
) -> Map[R, s, m, m, n] {
    add(b, post(linear_map.negate(n, negatives), flip(b)))
}

## The alternating part vanishes whenever both arguments are the same vector.
pub fn alternate_self[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    b: Map[R, s, m, m, n], negatives: monoid.Inverses[n.V, n.add], v: m.V
) -> (alternate(b, negatives).apply(v, v) ~= n.add.unit) {
    monoid.right_inverse(negatives, b.apply(v, v))
}

## Determinant of two rows over a commutative ring, as the alternating form `x₁y₂ - y₁x₂`.
pub fn det_pair[R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul)
) -> Map[R, r.base, semimodule.plane(r.base), semimodule.plane(r.base), semimodule.regular(r.base)] {
    let m = semimodule.regular(r.base);
    alternate(pull(action(m, comm), linear_map.first(m, m), linear_map.second(m, m)), r.negatives)
}

## Evaluates the determinant on two rows without unfolding the construction of the alternating form.
pub fn det_pair_apply[R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), x: finite.Pair[R, R], y: finite.Pair[R, R]
) -> (det_pair(r, comm).apply(x, y) ~= ring.sub(r, r.base.mul.join(x.fst, y.snd), r.base.mul.join(y.fst, x.snd))) {
    refl(det_pair(r, comm).apply(x, y))
}

fn test_orientation() -> Bool {
    let det = det_pair(ring.integers, ring.int_comm);
    let x = finite.pair(2, -3);
    let y = finite.pair(-4, 5);
    if (det.apply(x, y) == -2, det.apply(y, x) == 2) { det.apply(x, x) == 0 } else { false }
}

fn test_pairing() -> Bool {
    let form = dot_pair(ring.integers.base, ring.int_comm);
    let x = finite.pair(2, -3);
    let y = finite.pair(-4, 5);
    if fix_left(form, x).apply(y) == -23 { fix_right(form, y).apply(x) == -23 } else { false }
}
