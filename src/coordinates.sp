@doc.module("Finite dual families, coefficient recovery, and linear maps specified on a basis.")

import equality;
import finite;
import fold;
import linear_map;
import ring;
import semimodule;
import semiring;

infixr:30 ">>" = Id.compose;

## Vectors equipped with linear coordinate readers that separate them.
## They need not span the whole semimodule.
pub type Dual[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]] {
    ## Lists each coordinate once.
    pub field indices: finite.Enumeration[I];
    ## Decides equality of coordinate indices, not of vectors or scalars.
    pub field equal: equality.Decidable[I];
    ## The vector for each index.
    pub field vector: I -> m.V;
    ## Extracts one scalar coordinate by a linear map.
    pub field coord: I -> linear_map.Map[R, s, m, semimodule.regular(s)];
    ## A reader returns one on its own vector and zero on every other vector.
    pub field delta: (i: I, j: I) ->
        (coord(j).apply(vector(i)) ~= (if equal.same(i, j) { s.mul.unit } else { s.add.unit }));
}

## Expands a coefficient function into a vector using the listed family.
pub open fn synthesize[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]
](d: Dual[I, R, s, m], c: I -> R) -> m.V {
    semimodule.combine(m, d.indices.rows, c, d.vector)
}

## Reading a synthesized vector recovers the original coefficient at any index.
pub fn recover[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    d: Dual[I, R, s, m], c: I -> R, j: I
) -> (d.coord(j).apply(synthesize(d, c)) ~= c(j)) {
    let test = (i: I) => d.equal.same(i, j);
    let read = (i: I) => d.coord(j).apply(d.vector(i));
    linear_map.map_combine(d.coord(j), d.indices.rows, c, d.vector) >>
        fold.congr(s.add, d.indices.rows, i => s.mul.join(c(i), read(i)),
            i => if test(i) { c(i) } else { s.add.unit },
            i => Id.map(t => s.mul.join(c(i), t), d.delta(i, j)) >> semiring.mul_indicator(s, c(i), test(i))) >>
        fold.single(s.add, d.indices, c, j, test, d.equal.diagonal(j), i => d.equal.reflects(i, j))
}

## Equal linear combinations have pointwise equal coefficients, even without subtraction.
pub fn unique[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    d: Dual[I, R, s, m], c: I -> R, e: I -> R, same: synthesize(d, c) ~= synthesize(d, e), j: I
) -> (c(j) ~= e(j)) {
    Id.reverse(recover(d, c, j)) >> Id.map(d.coord(j).apply, same) >> recover(d, e, j)
}

## A zero combination has only zero coefficients. Spanning is not needed.
pub fn independent[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    d: Dual[I, R, s, m], c: I -> R, zero: synthesize(d, c) ~= m.add.unit, j: I
) -> (c(j) ~= s.add.unit) {
    Id.reverse(recover(d, c, j)) >> Id.map(d.coord(j).apply, zero) >> d.coord(j).laws.zero
}

## A finite dual family whose coordinates reconstruct every vector.
pub type Basis[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]] {
    ## The vectors and their coordinate readers.
    pub field dual: Dual[I, R, s, m];
    ## Recombining the coordinates of any vector gives back that vector.
    pub field expand: (x: m.V) -> (synthesize(dual, i => dual.coord(i).apply(x)) ~= x);
}

## Coordinates with respect to a basis distinguish any two vectors.
## Equality of the coordinates is checked one index at a time.
pub fn eq_of_coord[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    b: Basis[I, R, s, m], x: m.V, y: m.V, same: (i: I) -> (b.dual.coord(i).apply(x) ~= b.dual.coord(i).apply(y))
) -> (x ~= y) {
    let d = b.dual;
    let term = (v: m.V) => (i: I) => m.scale(d.coord(i).apply(v), d.vector(i));
    # This proof is used inside ext's fold.congr callback. Keep the inductions distinct on alpha.2.
    let equal = List.induct[I](xs => fold.product(m.add, xs, term(x)) ~= fold.product(m.add, xs, term(y)),
        refl(m.add.unit),
        (i, tail, ih) => Id.map(t => m.add.join(term(x)(i), t), ih) >>
            Id.map(a => m.add.join(m.scale(a, d.vector(i)), fold.product(m.add, tail, term(y))), same(i)),
        d.indices.rows);
    Id.reverse(b.expand(x)) >> equal >> b.expand(y)
}

## Constructs a linear map sending the listed vectors to the prescribed targets.
## A dual family suffices for existence; uniqueness on the whole source needs spanning.
pub fn extend[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]
](d: Dual[I, R, s, m], n: semimodule.Left[R, s], target: I -> n.V) -> linear_map.Map[R, s, m, n] {
    linear_map.sum(d.indices.rows, i => linear_map.compose(linear_map.extend(n, target(i)), d.coord(i)))
}

## The extension takes each specified vector to its prescribed target.
pub fn extend_at[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]
](d: Dual[I, R, s, m], n: semimodule.Left[R, s], target: I -> n.V, j: I) -> (
    extend(d, n, target).apply(d.vector(j)) ~= target(j)
) {
    let test = (i: I) => d.equal.same(j, i);
    let term = (i: I) => n.scale(d.coord(i).apply(d.vector(j)), target(i));
    fold.congr(n.add, d.indices.rows, term, i => if test(i) { target(i) } else { n.add.unit },
        i => Id.map(t => n.scale(t, target(i)), d.delta(j, i)) >> semimodule.indicator_scale(n, test(i), target(i))) >>
        fold.single(n.add, d.indices, target, j, test, d.equal.diagonal(j),
            i => h => Id.reverse(d.equal.reflects(j, i)(h)))
}

## A linear map agreeing with the targets on a basis agrees with the extension at every vector.
pub fn extend_unique[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    b: Basis[I, R, s, m], target: I -> n.V, f: linear_map.Map[R, s, m, n],
    agrees: (i: I) -> (f.apply(b.dual.vector(i)) ~= target(i)), x: m.V
) -> (f.apply(x) ~= extend(b.dual, n, target).apply(x)) {
    let d = b.dual;
    let coeff = (i: I) => d.coord(i).apply(x);
    Id.map(f.apply, Id.reverse(b.expand(x))) >> linear_map.map_combine(f, d.indices.rows, coeff, d.vector) >>
        fold.congr(n.add, d.indices.rows, i => n.scale(coeff(i), f.apply(d.vector(i))),
            i => n.scale(coeff(i), target(i)), i => Id.map(t => n.scale(coeff(i), t), agrees(i)))
}

## Two linear maps agreeing on every basis vector agree pointwise, without function extensionality.
pub fn ext[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    b: Basis[I, R, s, m], f: linear_map.Map[R, s, m, n], g: linear_map.Map[R, s, m, n],
    agrees: (i: I) -> (f.apply(b.dual.vector(i)) ~= g.apply(b.dual.vector(i))), x: m.V
) -> (f.apply(x) ~= g.apply(x)) {
    let target = (i: I) => g.apply(b.dual.vector(i));
    extend_unique(b, target, f, agrees, x) >> Id.reverse(extend_unique(b, target, g, i => refl(target(i)), x))
}

## Chosen preimages of a dual family form a dual family in the source.
## Compose the readers with `f`; no linear section or other preimages are required.
pub open fn lift_dual[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    d: Dual[I, R, s, n], f: linear_map.Map[R, s, m, n], v: I -> m.V,
    reaches: (i: I) -> (f.apply(v(i)) ~= d.vector(i))
) -> Dual[I, R, s, m] {
    Dual[I, R, s, m] {
        indices: d.indices, equal: d.equal, vector: v,
        coord: j => linear_map.compose(d.coord(j), f),
        delta: (i, j) => Id.map(d.coord(j).apply, reaches(i)) >> d.delta(i, j)
    }
}

## Maps a dual family by a linear injection with a specified linear left inverse.
## To read a coordinate of a target vector, apply `g` first. No right inverse is required.
pub open fn map_dual[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    d: Dual[I, R, s, m], f: linear_map.Map[R, s, m, n], g: linear_map.Map[R, s, n, m],
    left: (x: m.V) -> (g.apply(f.apply(x)) ~= x)
) -> Dual[I, R, s, n] {
    lift_dual(d, g, i => f.apply(d.vector(i)), i => left(d.vector(i)))
}

## Transports a basis using a pair of mutually inverse linear maps.
## The right inverse law supplies the spanning proof on the target.
pub fn map_basis[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    b: Basis[I, R, s, m], f: linear_map.Map[R, s, m, n], g: linear_map.Map[R, s, n, m],
    left: (x: m.V) -> (g.apply(f.apply(x)) ~= x), right: (y: n.V) -> (f.apply(g.apply(y)) ~= y)
) -> Basis[I, R, s, n] {
    let d = b.dual;
    Basis[I, R, s, n] {
        dual: map_dual(d, f, g, left),
        expand: y => {
            let x = g.apply(y);
            let coeff = (i: I) => d.coord(i).apply(x);
            Id.reverse(linear_map.map_combine(f, d.indices.rows, coeff, d.vector)) >>
                Id.map(f.apply, b.expand(x)) >> right(y)
        }
    }
}

## The scalar semimodule has the single basis vector one, with the identity as coordinate reader.
pub open fn regular[R: Type@<0>](s: semiring.Semiring[R]) -> Basis[Unit, R, s, semimodule.regular(s)] {
    let m = semimodule.regular(s);
    let d = Dual[Unit, R, s, m] {
        indices: finite.unit, equal: equality.unit, vector: _ => s.mul.unit,
        coord: _ => linear_map.identity(m), delta: (_, _) => refl(s.mul.unit)
    };
    Basis[Unit, R, s, m] { dual: d, expand: x => s.add.right(s.mul.join(x, s.mul.unit)) >> s.mul.right(x) }
}

open fn axis[R: Type@<0>](s: semiring.Semiring[R], i: Bool) -> finite.Pair[R, R] {
    if i { finite.pair(s.add.unit, s.mul.unit) } else { finite.pair(s.mul.unit, s.add.unit) }
}

fn projection[R: Type@<0>](s: semiring.Semiring[R], i: Bool) -> (
    linear_map.Map[R, s, semimodule.plane(s), semimodule.regular(s)]
) {
    let m = semimodule.regular(s);
    if i { linear_map.second(m, m) } else { linear_map.first(m, m) }
}

## The two coordinate axes and projections form a basis of the plane over any semiring.
## The first coordinate is indexed by `false`, the second by `true`.
pub open fn plane[R: Type@<0>](s: semiring.Semiring[R]) -> Basis[Bool, R, s, semimodule.plane(s)] {
    let m = semimodule.plane(s);
    let d = Dual[Bool, R, s, m] {
        indices: finite.bits, equal: equality.bits, vector: i => axis(s, i), coord: i => projection(s, i),
        delta: (i, j) => match i {
            Bool.False {} => match j { Bool.False {} => refl(s.mul.unit), Bool.True {} => refl(s.add.unit) },
            Bool.True {} => match j { Bool.False {} => refl(s.add.unit), Bool.True {} => refl(s.mul.unit) }
        }
    };
    Basis[Bool, R, s, m] {
        dual: d,
        expand: (v: finite.Pair[R, R]) => {
            let x = m.scale(v.fst, axis(s, false));
            let y = m.scale(v.snd, axis(s, true));
            let right = Id.map(t => s.add.join(s.mul.join(v.fst, s.mul.unit), t), s.mul_zero(v.snd)) >>
                s.add.right(s.mul.join(v.fst, s.mul.unit)) >> s.mul.right(v.fst);
            let left = Id.map(t => s.add.join(t, s.mul.join(v.snd, s.mul.unit)), s.mul_zero(v.fst)) >>
                s.add.left(s.mul.join(v.snd, s.mul.unit)) >> s.mul.right(v.snd);
            Id.map(t => m.add.join(x, t), m.add.right(y)) >>
                finite.pair_equal(m.add.join(x, y), v, right, left)
        }
    }
}

fn test_nonspanning_family() -> Bool {
    let s = ring.integers.base;
    let m = semimodule.regular(s);
    let plane = semimodule.plane(s);
    let axis = Dual[Unit, Int, s, plane] {
        indices: finite.unit, equal: equality.unit,
        vector: _ => finite.pair(1, 0), coord: _ => linear_map.first(m, m), delta: (_, _) => refl(1)
    };
    # Projection and identity agree on the first axis but disagree off it.
    let projection = extend(axis, plane, axis.vector);
    let p: finite.Pair[Int, Int] = projection.apply(finite.pair(3, 4));
    if p.fst == 3 { p.snd == 0 } else { false }
}

fn test_coordinates() -> Bool {
    let b = plane(ring.integers.base);
    let c = (i: Bool) => if i { -5 } else { 3 };
    let v = synthesize(b.dual, c);
    if b.dual.coord(false).apply(v) == 3 { b.dual.coord(true).apply(v) == -5 } else { false }
}
