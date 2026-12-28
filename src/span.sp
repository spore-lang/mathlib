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

open fn add[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    xs: finite.Enumeration[I], v: I -> m.V, x: m.V, y: m.V
](hx: Expression[I, R, s, m, xs, v, x], hy: Expression[I, R, s, m, xs, v, y]) -> (
    Expression[I, R, s, m, xs, v, m.add.join(x, y)]
) {
    let b = semimodule.combine(m, xs.rows, hy.coeff, v);
    Expression[I, R, s, m, xs, v, m.add.join(x, y)] {
        coeff: i => s.add.join(hx.coeff(i), hy.coeff(i)),
        expands: semimodule.combine_add(m, xs.rows, hx.coeff, hy.coeff, v) >>
            Id.map(t => m.add.join(t, b), hx.expands) >> Id.map(t => m.add.join(x, t), hy.expands)
    }
}

open fn scale[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    xs: finite.Enumeration[I], v: I -> m.V, x: m.V
](a: R, h: Expression[I, R, s, m, xs, v, x]) -> Expression[I, R, s, m, xs, v, m.scale(a, x)] {
    Expression[I, R, s, m, xs, v, m.scale(a, x)] {
        coeff: i => s.mul.join(a, h.coeff(i)),
        expands: Id.reverse(semimodule.scale_combine(m, a, xs.rows, h.coeff, v)) >>
            Id.map(t => m.scale(a, t), h.expands)
    }
}

## The submodule of vectors expressible in `v`. Membership retains the actual coefficients.
## The enumeration lists indices, not distinct vector values.
pub open fn generated[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], v: I -> m.V
) -> submodule.Submodule[R, s, m] {
    submodule.Submodule[R, s, m] {
        contains: x => Expression[I, R, s, m, xs, v, x],
        zero: Expression[I, R, s, m, xs, v, m.add.unit] {
            coeff: _ => s.add.unit, expands: semimodule.combine_zero(m, xs.rows, v)
        },
        add: (_, _, hx, hy) => add(hx, hy),
        scale: (a, _, h) => scale(a, h)
    }
}

## Joins two expressions for vectors whose sum is `x`. The families may overlap or have repeated vectors.
pub open fn concat[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    xs: finite.Enumeration[I], ys: finite.Enumeration[J], u: I -> m.V, v: J -> m.V, y: m.V, z: m.V, x: m.V
](
    a: Expression[I, R, s, m, xs, u, y], b: Expression[J, R, s, m, ys, v, z], total: m.add.join(y, z) ~= x
) -> Expression[Either[I, J], R, s, m, finite.either(xs, ys), finite.concat(u, v), x] {
    let c = finite.concat(a.coeff, b.coeff);
    Expression[Either[I, J], R, s, m, finite.either(xs, ys), finite.concat(u, v), x] {
        coeff: c,
        expands: semimodule.combine_either(m, xs, ys, u, v, c) >>
            Id.map(t => m.add.join(t, semimodule.combine(m, ys.rows, b.coeff, v)), a.expands) >>
            Id.map(t => m.add.join(y, t), b.expands) >> total
    }
}

## Splits an expression in the concatenated family into a sum of members of the two spans.
## Each component retains its original coefficients. No equality test on the indices is needed.
pub open fn split[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], ys: finite.Enumeration[J], u: I -> m.V, v: J -> m.V
) -> submodule.Included(generated(m, finite.either(xs, ys), finite.concat(u, v)),
    submodule.sum(generated(m, xs, u), generated(m, ys, v))) {
        x => h => {
            let a = (i: I) => h.coeff(finite.left[I, J](i));
            let b = (j: J) => h.coeff(finite.right[I, J](j));
            let y = semimodule.combine(m, xs.rows, a, u);
            let z = semimodule.combine(m, ys.rows, b, v);
            submodule.Summands[R, s, m, generated(m, xs, u), generated(m, ys, v), x] {
                left: y, right: z,
                in_left: Expression[I, R, s, m, xs, u, y] { coeff: a, expands: refl(y) },
                in_right: Expression[J, R, s, m, ys, v, z] { coeff: b, expands: refl(z) },
                total: Id.reverse(semimodule.combine_either(m, xs, ys, u, v, h.coeff)) >> h.expands
            }
        }
    }

## Each generator belongs to the span. Decidable equality is required only on indices.
pub open fn generator[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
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
pub open fn map[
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
    Id.reverse(map(f, h).expands) >>
        semimodule.combine_congr(n, xs.rows, h.coeff, i => f.apply(v(i)), i => g.apply(v(i)), agrees) >>
        map(g, h).expands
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
pub open fn Spans[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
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
pub open fn Independent[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], v: I -> m.V
) -> Type {
    (a: I -> R, b: I -> R, same: semimodule.combine(m, xs.rows, a, v) ~= semimodule.combine(m, xs.rows, b, v), i: I) ->
        (a(i) ~= b(i))
}

## Independence of a concatenation implies independence on each side, even without decidable index equality.
pub fn independent_parts[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], ys: finite.Enumeration[J], u: I -> m.V, v: J -> m.V,
    unique: Independent(m, finite.either(xs, ys), finite.concat(u, v))
) -> finite.Pair[Independent(m, xs, u), Independent(m, ys, v)] {
    let l = (_: I) => s.add.unit;
    let r = (_: J) => s.add.unit;
    let x = semimodule.combine(m, xs.rows, l, u);
    let y = semimodule.combine(m, ys.rows, r, v);
    let split = (a: Either[I, J] -> R) => semimodule.combine_either(m, xs, ys, u, v, a);
    finite.Pair[Independent(m, xs, u), Independent(m, ys, v)] {
        fst: (a, b, same, i) => unique(finite.concat(a, r), finite.concat(b, r),
            split(finite.concat(a, r)) >> Id.map(t => m.add.join(t, y), same) >>
                Id.reverse(split(finite.concat(b, r))), finite.left[I, J](i)),
        snd: (a, b, same, j) => unique(finite.concat(l, a), finite.concat(l, b),
            split(finite.concat(l, a)) >> Id.map(t => m.add.join(x, t), same) >>
                Id.reverse(split(finite.concat(l, b))), finite.right[I, J](j))
    }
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

## Compares coefficients of two expressions for equal vectors. The witnesses may carry different data.
pub fn coeff_eq[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    xs: finite.Enumeration[I], v: I -> m.V, x: m.V, y: m.V
](
    unique: Independent(m, xs, v), a: Expression[I, R, s, m, xs, v, x],
    b: Expression[I, R, s, m, xs, v, y], same: x ~= y, i: I
) -> (a.coeff(i) ~= b.coeff(i)) {
    unique(a.coeff, b.coeff, a.expands >> same >> Id.reverse(b.expands), i)
}

## A coordinate of `f(x)` in an independent family varies linearly with `x`.
## Only the values of the map need expressions. No basis of the ambient target is needed.
pub open fn pull_coord[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], xs: finite.Enumeration[I], v: I -> n.V,
    express: (x: m.V) -> Expression[I, R, s, n, xs, v, f.apply(x)], unique: Independent(n, xs, v), i: I
) -> linear_map.Map[R, s, m, semimodule.regular(s)] {
    let p = generated(n, xs, v);
    let read = (x: m.V) => express(x).coeff(i);
    let a = semimodule.regular(s);
    linear_map.Map[R, s, m, a] {
        apply: read,
        laws: linear_map.Laws[R, s, m, a, read] {
            zero: coeff_eq(unique, express(m.add.unit), p.zero, f.laws.zero, i),
            add: (x, y) => coeff_eq(unique, express(m.add.join(x, y)),
                p.add(f.apply(x), f.apply(y), express(x), express(y)), f.laws.add(x, y), i),
            scale: (t, x) => coeff_eq(unique, express(m.scale(t, x)),
                p.scale(t, f.apply(x), express(x)), f.laws.scale(t, x), i)
        }
    }
}

## A spanning independent family is a basis. Coordinate readers use the supplied expressions;
## uniqueness proves that these readers are linear. No additive inverses are needed.
pub open fn basis[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], d: equality.Decidable[I], v: I -> m.V,
    spans: Spans(m, xs, v), unique: Independent(m, xs, v)
) -> coordinates.Basis[I, R, s, m] {
    let dual = coordinates.Dual[I, R, s, m] {
        indices: xs, equal: d, vector: v,
        coord: i => pull_coord(linear_map.identity(m), xs, v, spans, unique, i),
        delta: (i, j) => coeff_eq(unique, spans(v(i)), generator(m, xs, d, v, i), refl(v(i)), j)
    };
    coordinates.Basis[I, R, s, m] { dual: dual, expand: x => spans(x).expands }
}

## A finite basis of `p`, with coordinates defined only for members.
## The ambient semimodule need not be free, and coordinates need not extend to it.
pub type BasisOf[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], p: submodule.Submodule[R, s, m]
] {
    ## Lists the indices of the basis vectors.
    pub field indices: finite.Enumeration[I];
    ## Decides equality of indices, not of vectors or scalars.
    pub field equal: equality.Decidable[I];
    ## Gives the ambient vector at each index.
    pub field vector: I -> m.V;
    ## Certifies that each basis vector belongs to the specified submodule.
    pub field member: (i: I) -> p.contains(vector(i));
    ## Expands a member using the supplied membership witness.
    pub field express: (x: m.V, h: p.contains(x)) -> Expression[I, R, s, m, indices, vector, x];
    ## Coefficients are unique even if the membership witness is not.
    pub field independent: Independent(m, indices, vector);
}

## An independent family is a basis of its own span. The membership witness already gives the coefficients.
pub open fn generated_basis[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: finite.Enumeration[I], d: equality.Decidable[I], v: I -> m.V,
    unique: Independent(m, xs, v)
) -> BasisOf[I, R, s, m, generated(m, xs, v)] {
    BasisOf[I, R, s, m, generated(m, xs, v)] {
        indices: xs, equal: d, vector: v, member: i => generator(m, xs, d, v, i),
        express: (_, h) => h, independent: unique
    }
}

## Treats a basis of the ambient semimodule as a basis of its whole submodule.
pub open fn whole_basis[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    b: coordinates.Basis[I, R, s, m]
) -> BasisOf[I, R, s, m, submodule.whole(m)] {
    let d = b.dual;
    BasisOf[I, R, s, m, submodule.whole(m)] {
        indices: d.indices, equal: d.equal, vector: d.vector, member: _ => (),
        express: (x, _) => of_basis(b)(x), independent: of_dual(d)
    }
}

## Recovers global linear coordinate readers from a basis of the whole submodule.
pub fn as_basis[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    b: BasisOf[I, R, s, m, submodule.whole(m)]
) -> coordinates.Basis[I, R, s, m] {
    basis(m, b.indices, b.equal, b.vector, x => b.express(x, ()), b.independent)
}

## The empty family is a basis of the zero submodule, including over a trivial semiring.
pub open fn zero_basis[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s]
) -> BasisOf[Empty, R, s, m, submodule.zero(m)] {
    let v = (_: Empty) => m.add.unit;
    BasisOf[Empty, R, s, m, submodule.zero(m)] {
        indices: finite.empty, equal: equality.empty, vector: v, member: i => match i {},
        express: (x, h) => Expression[Empty, R, s, m, finite.empty, v, x] {
            coeff: _ => s.add.unit, expands: Id.reverse(h)
        },
        independent: (_, _, _, i) => match i {}
    }
}

fn members[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    q: submodule.Submodule[R, s, m], v: I -> m.V
) -> I -> Type@<0> { i => q.contains(v(i)) }

fn push[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], p: submodule.Submodule[R, s, m]
](
    b: BasisOf[I, R, s, m, p], q: submodule.Submodule[R, s, m], forward: submodule.Included(p, q)
) -> (i: I) -> q.contains(b.vector(i)) { i => forward(b.vector(i))(b.member(i)) }

## Keeps the vectors and transfers the basis along mutual inclusions.
## The two types of membership witnesses need not be equal or isomorphic.
pub open fn transfer[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], p: submodule.Submodule[R, s, m]
](
    b: BasisOf[I, R, s, m, p], q: submodule.Submodule[R, s, m],
    forward: submodule.Included(p, q), back: submodule.Included(q, p)
) -> BasisOf[I, R, s, m, q] {
    BasisOf[I, R, s, m, q] {
        indices: b.indices, equal: b.equal, vector: b.vector,
        member: fold.tabulate(b.indices, b.equal, members(q, b.vector), push(b, q, forward)),
        express: (x, h) => b.express(x, back(x)(h)), independent: b.independent
    }
}

## Basis transfer keeps the specific witness returned by `forward`, including any chosen preimage.
pub fn transfer_member[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], p: submodule.Submodule[R, s, m]
](
    b: BasisOf[I, R, s, m, p], q: submodule.Submodule[R, s, m],
    forward: submodule.Included(p, q), back: submodule.Included(q, p), i: I
) -> (transfer(b, q, forward, back).member(i) ~= forward(b.vector(i))(b.member(i))) {
    fold.tabulate_at(b.indices, b.equal, members(q, b.vector), push(b, q, forward), i)
}

## An injective linear map carries a submodule basis to a basis of its image.
## A witness in the image supplies the input whose coordinates are used.
pub open fn image_basis[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, m]
](
    f: linear_map.Map[R, s, m, n], injective: (x: m.V, y: m.V, same: f.apply(x) ~= f.apply(y)) -> (x ~= y),
    b: BasisOf[I, R, s, m, p]
) -> BasisOf[I, R, s, n, submodule.image(f, p)] {
    let v = (i: I) => f.apply(b.vector(i));
    BasisOf[I, R, s, n, submodule.image(f, p)] {
        indices: b.indices, equal: b.equal, vector: v, member: i => submodule.hit(f, p, b.vector(i), b.member(i)),
        express: (y, h) => {
            let e = map(f, b.express(h.input, h.inside));
            Expression[I, R, s, n, b.indices, v, y] { coeff: e.coeff, expands: e.expands >> h.reaches }
        },
        independent: map_independent(f, injective, b.indices, b.vector, b.independent)
    }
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

# Equal generators on opposite sides still have separate coefficients.
fn test_overlapping_spans() -> Bool {
    let m = semimodule.regular(ring.integers.base);
    let v = (_: Unit) => 1;
    let p = generated(m, finite.unit, v);
    let one = generator(m, finite.unit, equality.unit, v, ());
    let e = concat(p.scale(-2, 1, one), p.scale(7, 1, one), refl(5));
    let h = split(m, finite.unit, finite.unit, v, v)(5)(e);
    if (h.left == -2, h.right == 7, h.in_left.coeff(()) == -2) { h.in_right.coeff(()) == 7 } else { false }
}
