@doc.module("Finite spans with explicit coefficients, linear independence and recognition of bases.")

import coordinates;
import equality;
import finite;
import fold;
import linear_map;
import monoid;
import ring;
import semimodule;
import semiring;
import submodule;

infixr:30 ">>" = Id.compose;

## An expression of `x` in the given family. Different indices may name the same vector.
pub type Expression[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    xs: finite.Enumeration[I], v: I -> m.V, x: m.V
] {
    ## One left coefficient for each generator, not assumed unique.
    pub field coeff: I -> R;
    ## Recombining the generators with those coefficients recovers the specified vector.
    pub field expands: semimodule.combine(m, xs.rows, coeff, v) ~= x;
}

## The submodule of vectors expressible in `v`. Membership retains the actual coefficients.
## The enumeration lists indices, not distinct vector values.
pub fn generated[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], v: I -> m.V
) -> submodule.Submodule[R, s, m] {
    let sum = (c: I -> R) => semimodule.combine(m, xs.rows, c, v);
    submodule.Submodule[R, s, m] {
        contains: x => Expression[I, R, s, m, xs, v, x],
        zero: Expression[I, R, s, m, xs, v, m.add.unit] {
            coeff: _ => s.add.unit, expands: semimodule.combine_zero(m, xs.rows, v)
        },
        add: (x, y, hx, hy) => Expression[I, R, s, m, xs, v, m.add.join(x, y)] {
            coeff: i => s.add.join(hx.coeff(i), hy.coeff(i)),
            expands: semimodule.combine_add(m, xs.rows, hx.coeff, hy.coeff, v) >>
                Id.map(t => m.add.join(t, sum(hy.coeff)), hx.expands) >> Id.map(t => m.add.join(x, t), hy.expands)
        },
        scale: (a, x, h) => Expression[I, R, s, m, xs, v, m.scale(a, x)] {
            coeff: i => s.mul.join(a, h.coeff(i)),
            expands: Id.reverse(semimodule.scale_combine(m, a, xs.rows, h.coeff, v)) >>
                Id.map(t => m.scale(a, t), h.expands)
        }
    }
}

## Each generator belongs to the span. Decidable equality is required only on indices.
pub fn generator[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], d: equality.Decidable[I], v: I -> m.V, j: I
) -> Expression[I, R, s, m, xs, v, v(j)] {
    Expression[I, R, s, m, xs, v, v(j)] {
        coeff: i => if d.same(j, i) { s.mul.unit } else { s.add.unit },
        expands: semimodule.combine_single(m, xs, v, j, i => d.same(j, i), d.diagonal(j),
            i => hit => Id.reverse(d.reflects(j, i)(hit)))
    }
}

## Every submodule containing the generators contains their span. No equality test is needed.
pub fn le[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    xs: finite.Enumeration[I], v: I -> m.V, p: submodule.Submodule[R, s, m], member: (i: I) -> p.contains(v(i))
) -> submodule.Included(generated(m, xs, v), p) {
    _ => h => Id.transport(p.contains, h.expands, submodule.combine(p, xs.rows, h.coeff, v, (i, _) => member(i)))
}

## A linear map takes an expression to one in the image family with unchanged coefficients.
pub fn map[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    xs: finite.Enumeration[I], v: I -> m.V, x: m.V
](f: linear_map.Map[R, s, m, n], h: Expression[I, R, s, m, xs, v, x]) -> (
    Expression[I, R, s, n, xs, i => f.apply(v(i)), f.apply(x)]
) {
    Expression[I, R, s, n, xs, i => f.apply(v(i)), f.apply(x)] {
        coeff: h.coeff,
        expands: Id.reverse(linear_map.map_combine(f, xs.rows, h.coeff, v)) >> Id.map(f.apply, h.expands)
    }
}

## If two linear maps agree on the generators, they agree on any vector expressed in them.
## No independence or spanning assumption on the whole semimodule is needed.
pub fn ext[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    xs: finite.Enumeration[I], v: I -> m.V, x: m.V
](
    f: linear_map.Map[R, s, m, n], g: linear_map.Map[R, s, m, n],
    h: Expression[I, R, s, m, xs, v, x], agrees: (i: I) -> (f.apply(v(i)) ~= g.apply(v(i)))
) -> (f.apply(x) ~= g.apply(x)) {
    let term = (i: I, y: n.V) => n.scale(h.coeff(i), y);
    Id.reverse(map(f, h).expands) >>
        fold.congr(n.add, xs.rows, i => term(i, f.apply(v(i))), i => term(i, g.apply(v(i))),
            i => Id.map(y => term(i, y), agrees(i))) >> map(g, h).expands
}

## The image of a span lies in the span of the images.
pub fn image_le[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](f: linear_map.Map[R, s, m, n], xs: finite.Enumeration[I], v: I -> m.V) -> (
    submodule.Included(submodule.image(f, generated(m, xs, v)), generated(n, xs, i => f.apply(v(i))))
) {
    submodule.image_le(f, generated(m, xs, v), generated(n, xs, i => f.apply(v(i))), _ => h => map(f, h))
}

## Conversely, an expression in the images yields an explicit preimage in the original span.
## Neither injectivity nor a choice of inverse for the map is required.
pub fn le_image[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](f: linear_map.Map[R, s, m, n], xs: finite.Enumeration[I], v: I -> m.V) -> (
    submodule.Included(generated(n, xs, i => f.apply(v(i))), submodule.image(f, generated(m, xs, v)))
) {
    y => h => {
        let x = semimodule.combine(m, xs.rows, h.coeff, v);
        submodule.Hit[R, s, m, n, f, generated(m, xs, v), y] {
            input: x,
            inside: Expression[I, R, s, m, xs, v, x] { coeff: h.coeff, expands: refl(x) },
            reaches: linear_map.map_combine(f, xs.rows, h.coeff, v) >> h.expands
        }
    }
}

## A spanning family supplies coefficients for every vector. The choice need not be linear.
pub fn Spans[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], v: I -> m.V
) -> Type {
    (x: m.V) -> Expression[I, R, s, m, xs, v, x]
}

## A surjective linear map takes a spanning family to a spanning family.
## The preimages can be chosen independently for different target vectors.
pub fn map_spans[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], onto: (y: n.V) -> submodule.range(f).contains(y),
    xs: finite.Enumeration[I], v: I -> m.V, spans: Spans(m, xs, v)
) -> Spans(n, xs, i => f.apply(v(i))) {
    y => {
        let hit = onto(y);
        let h = map(f, spans(hit.input));
        Expression[I, R, s, n, xs, i => f.apply(v(i)), y] {
            coeff: h.coeff, expands: h.expands >> hit.reaches
        }
    }
}

## A linear map is surjective if the images of the listed vectors span the target.
## The original vectors need not span the source.
pub fn surjective_of_spans[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], xs: finite.Enumeration[I], v: I -> m.V,
    spans: Spans(n, xs, i => f.apply(v(i))), y: n.V
) -> submodule.range(f).contains(y) {
    let h = le_image(f, xs, v)(y)(spans(y));
    submodule.Hit[R, s, m, n, f, submodule.whole(m), y] { input: h.input, inside: (), reaches: h.reaches }
}

## Independence means that equal combinations have pointwise equal coefficients.
## Over a semiring, requiring only the zero vector to have unique coefficients can be weaker.
pub fn Independent[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], v: I -> m.V
) -> Type {
    (a: I -> R, b: I -> R, same: semimodule.combine(m, xs.rows, a, v) ~= semimodule.combine(m, xs.rows, b, v), i: I) ->
        (a(i) ~= b(i))
}

## A basis gives an expression for each vector by reading its coordinates.
pub fn of_basis[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    b: coordinates.Basis[I, R, s, m]
) -> Spans(m, b.dual.indices, b.dual.vector) {
    x => Expression[I, R, s, m, b.dual.indices, b.dual.vector, x] {
        coeff: i => b.dual.coord(i).apply(x), expands: b.expand(x)
    }
}

## A dual family is independent even if it does not span the ambient semimodule.
pub fn of_dual[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    d: coordinates.Dual[I, R, s, m]
) -> Independent(m, d.indices, d.vector) {
    (a, b, same, i) => coordinates.unique(d, a, b, same, i)
}

## Every zero combination of an independent family has all coefficients zero.
pub fn coeff_zero[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], v: I -> m.V, unique: Independent(m, xs, v),
    c: I -> R, zero: semimodule.combine(m, xs.rows, c, v) ~= m.add.unit, i: I
) -> (c(i) ~= s.add.unit) {
    unique(c, _ => s.add.unit, zero >> Id.reverse(semimodule.combine_zero(m, xs.rows, v)), i)
}

## Over a ring, it suffices to check the coefficients of combinations giving zero.
## Subtracting coefficient functions does not require commuting scalar products.
pub fn independent_of_zero[I: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], xs: finite.Enumeration[I], v: I -> m.V,
    trivial: (c: I -> R, zero: semimodule.combine(m, xs.rows, c, v) ~= m.add.unit, i: I) -> (c(i) ~= r.base.add.unit)
) -> Independent(m, xs, v) {
    let sum = (c: I -> R) => semimodule.combine(m, xs.rows, c, v);
    (a, b, same, i) => {
        let neg = (j: I) => r.negatives.inv(b(j));
        let diff = (j: I) => ring.sub(r, a(j), b(j));
        let cancel = fold.congr(m.add, xs.rows, j => m.scale(ring.sub(r, b(j), b(j)), v(j)), _ => m.add.unit,
            j => Id.map(t => m.scale(t, v(j)), monoid.right_inverse(r.negatives, b(j))) >> m.zero_scale(v(j)));
        let zero = semimodule.combine_add(m, xs.rows, a, neg, v) >>
            Id.map(x => m.add.join(x, sum(neg)), same) >>
            Id.reverse(semimodule.combine_add(m, xs.rows, b, neg, v)) >> cancel >> fold.unit(m.add, xs.rows);
        ring.sub_eq_zero(r, a(i), b(i), trivial(diff, zero, i))
    }
}

## Independence of the images already implies independence of the original family.
## The map can have a nontrivial kernel outside the span.
pub fn independent_of_map[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], xs: finite.Enumeration[I], v: I -> m.V,
    unique: Independent(n, xs, i => f.apply(v(i)))
) -> Independent(m, xs, v) {
    (a, b, same, i) => unique(a, b, Id.reverse(linear_map.map_combine(f, xs.rows, a, v)) >>
        Id.map(f.apply, same) >> linear_map.map_combine(f, xs.rows, b, v), i)
}

## An injective linear map preserves independence; no linear left inverse is needed.
pub fn map_independent[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], injective: (x: m.V, y: m.V, same: f.apply(x) ~= f.apply(y)) -> (x ~= y),
    xs: finite.Enumeration[I], v: I -> m.V, unique: Independent(m, xs, v)
) -> Independent(n, xs, i => f.apply(v(i))) {
    let sum = (a: I -> R) => semimodule.combine(m, xs.rows, a, v);
    (a, b, same, i) => unique(a, b, injective(sum(a), sum(b),
        linear_map.map_combine(f, xs.rows, a, v) >> same >> Id.reverse(linear_map.map_combine(f, xs.rows, b, v))), i)
}

## A spanning independent family is a basis. Coordinate readers use the supplied expressions;
## uniqueness proves that these readers are linear. No additive inverses are needed.
pub fn basis[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], d: equality.Decidable[I], v: I -> m.V,
    spans: Spans(m, xs, v), unique: Independent(m, xs, v)
) -> coordinates.Basis[I, R, s, m] {
    let p = generated(m, xs, v);
    let n = semimodule.regular(s);
    let read = (i: I) => (x: m.V) => spans(x).coeff(i);
    let agree = (x: m.V, h: Expression[I, R, s, m, xs, v, x], i: I) =>
        unique(spans(x).coeff, h.coeff, spans(x).expands >> Id.reverse(h.expands), i);
    let dual = coordinates.Dual[I, R, s, m] {
        indices: xs, equal: d, vector: v,
        coord: i => linear_map.Map[R, s, m, n] {
            apply: read(i),
            laws: linear_map.Laws[R, s, m, n, read(i)] {
                zero: agree(m.add.unit, p.zero, i),
                add: (x, y) => agree(m.add.join(x, y), p.add(x, y, spans(x), spans(y)), i),
                scale: (a, x) => agree(m.scale(a, x), p.scale(a, x, spans(x)), i)
            }
        },
        delta: (i, j) => agree(v(i), generator(m, xs, d, v, i), j)
    };
    coordinates.Basis[I, R, s, m] { dual: dual, expand: x => spans(x).expands }
}

fn test_coefficients() -> Bool {
    let m = semimodule.regular(ring.integers.base);
    let v = (i: Bool) => if i { 3 } else { 2 };
    let p = generated(m, finite.bits, v);
    let x = generator(m, finite.bits, equality.bits, v, false);
    let y = generator(m, finite.bits, equality.bits, v, true);
    let h = p.add(8, -3, p.scale(4, 2, x), p.scale(-1, 3, y));
    if (h.coeff(false) == 4, h.coeff(true) == -1) {
        semimodule.combine(m, finite.bits.rows, h.coeff, v) == 5
    } else { false }
}

fn test_preimage() -> Bool {
    let m = semimodule.regular(ring.integers.base);
    let f = linear_map.extend(m, 3);
    let v = (_: Unit) => 2;
    let w = (i: Unit) => f.apply(v(i));
    let h = generated(m, finite.unit, w).scale(2, 6, generator(m, finite.unit, equality.unit, w, ()));
    let hit = le_image(f, finite.unit, v)(12)(h);
    let image = image_le(f, finite.unit, v)(12)(hit);
    if (hit.input == 4, hit.inside.coeff(()) == 2) { image.coeff(()) == 2 } else { false }
}
