@doc.module("Row-coordinate matrices of linear maps between left semimodules, and their reconstruction.")

import coordinates;
import finite;
import fold;
import linear_map;
import matmul;
import monoid;
import ring;
import semimodule;
import semiring;

infixr:30 ">>" = Id.compose;

## Entry `(i, j)` reads coordinate `j` of the image of source vector `i`.
## Each source vector has one row, so row coordinates multiply matrices on the right.
pub fn matrix[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](d: coordinates.Dual[I, R, s, m], e: coordinates.Dual[J, R, s, n], f: linear_map.Map[R, s, m, n]) -> (I, J) -> R {
    (i, j) => e.coord(j).apply(f.apply(d.vector(i)))
}

## Reconstructs a linear map by synthesizing each row in the target and extending from the source vectors.
pub fn realize[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](d: coordinates.Dual[I, R, s, m], e: coordinates.Dual[J, R, s, n], a: (I, J) -> R) -> linear_map.Map[R, s, m, n] {
    coordinates.extend(d, n, i => coordinates.synthesize(e, j => a(i, j)))
}

## Recovering the entries after reconstruction requires dual families but no spanning hypothesis.
pub fn matrix_realize[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](d: coordinates.Dual[I, R, s, m], e: coordinates.Dual[J, R, s, n], a: (I, J) -> R, i: I, j: J) -> (
    matrix(d, e, realize(d, e, a))(i, j) ~= a(i, j)
) {
    let target = (k: I) => coordinates.synthesize(e, l => a(k, l));
    # Infer both round-trip proofs before matching their signatures. Otherwise alpha.2 feeds
    # the reconstructed map back into its own coordinate readers during purity analysis.
    let read = e.coord(j).apply;
    let hit = coordinates.extend_at(d, n, target, i);
    let eq = Id.map(read, hit) >> coordinates.recover(e, l => a(i, l), j);
    eq
}

## With bases at both ends, reconstructing a map from its matrix recovers its value at every vector.
pub fn realize_matrix[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](b: coordinates.Basis[I, R, s, m], c: coordinates.Basis[J, R, s, n], f: linear_map.Map[R, s, m, n], x: m.V) -> (
    realize(b.dual, c.dual, matrix(b.dual, c.dual, f)).apply(x) ~= f.apply(x)
) {
    let a = matrix(b.dual, c.dual, f);
    let target = (i: I) => coordinates.synthesize(c.dual, j => a(i, j));
    let eq = coordinates.extend_unique(b, target, f, i => Id.reverse(c.expand(f.apply(b.dual.vector(i)))), x);
    let pointwise = Id.reverse(eq);
    pointwise
}

## Linear maps between based semimodules agree pointwise if every matrix entry agrees.
## This does not require equality of the functions storing the matrices.
pub fn ext[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    b: coordinates.Basis[I, R, s, m], c: coordinates.Basis[J, R, s, n],
    f: linear_map.Map[R, s, m, n], g: linear_map.Map[R, s, m, n],
    same: (i: I, j: J) -> (matrix(b.dual, c.dual, f)(i, j) ~= matrix(b.dual, c.dual, g)(i, j)), x: m.V
) -> (f.apply(x) ~= g.apply(x)) {
    let v = b.dual.vector;
    coordinates.ext(b, f, g, i => coordinates.eq_of_coord(c, f.apply(v(i)), g.apply(v(i)), j => same(i, j)), x)
}

## Using the same dual family on both sides gives the identity matrix for the identity map.
pub fn identity[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    d: coordinates.Dual[I, R, s, m], i: I, j: I
) -> (matrix(d, d, linear_map.identity(m))(i, j) ~= matmul.identity(s, d.equal)(i, j)) {
    d.delta(i, j)
}

## Pointwise addition of linear maps adds their matrices entry by entry.
pub fn add[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    d: coordinates.Dual[I, R, s, m], e: coordinates.Dual[J, R, s, n],
    f: linear_map.Map[R, s, m, n], g: linear_map.Map[R, s, m, n], i: I, j: J
) -> (matrix(d, e, linear_map.add(f, g))(i, j) ~= matmul.add(s, matrix(d, e, f), matrix(d, e, g))(i, j)) {
    e.coord(j).laws.add(f.apply(d.vector(i)), g.apply(d.vector(i)))
}

## Computes one output coordinate from the input row and the matrix.
## Only the source vectors must span, and the input coefficients stay on the left.
pub fn apply[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](b: coordinates.Basis[I, R, s, m], e: coordinates.Dual[J, R, s, n], f: linear_map.Map[R, s, m, n], x: m.V, j: J) -> (
    e.coord(j).apply(f.apply(x)) ~=
        matmul.row_mul(s, b.dual.indices.rows, i => b.dual.coord(i).apply(x), matrix(b.dual, e, f))(j)
) {
    let coeff = (i: I) => b.dual.coord(i).apply(x);
    let expand = Id.map(f.apply, Id.reverse(b.expand(x))) >>
        linear_map.map_combine(f, b.dual.indices.rows, coeff, b.dual.vector);
    Id.map(e.coord(j).apply, expand) >>
        linear_map.map_combine(e.coord(j), b.dual.indices.rows, coeff, i => f.apply(b.dual.vector(i)))
}

## The matrix of `g` after `f` is the matrix of `f` times the matrix of `g`.
## Only the intermediate family must be a basis. Scalar multiplication need not commute.
pub fn compose[
    I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](
    d: coordinates.Dual[I, R, s, m], b: coordinates.Basis[J, R, s, n], e: coordinates.Dual[K, R, s, p],
    g: linear_map.Map[R, s, n, p], f: linear_map.Map[R, s, m, n], i: I, k: K
) -> (
    matrix(d, e, linear_map.compose(g, f))(i, k) ~=
        matmul.mul(s, b.dual.indices.rows, matrix(d, b.dual, f), matrix(b.dual, e, g))(i, k)
) {
    apply(b, e, g, f.apply(d.vector(i)), k)
}

## The matrix of the identity from the source family `d` to target coordinates `e`.
## For bases it converts a row of source coordinates to a row of target coordinates.
pub fn change[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    d: coordinates.Dual[I, R, s, m], e: coordinates.Dual[J, R, s, m]
) -> (I, J) -> R {
    matrix(d, e, linear_map.identity(m))
}

## Passing through an intermediate basis gives the direct change of coordinates.
pub fn change_trans[
    I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]
](
    d: coordinates.Dual[I, R, s, m], b: coordinates.Basis[J, R, s, m], e: coordinates.Dual[K, R, s, m], i: I, k: K
) -> (matmul.mul(s, b.dual.indices.rows, change(d, b.dual), change(b.dual, e))(i, k) ~= change(d, e)(i, k)) {
    let id = linear_map.identity(m);
    Id.reverse(compose(d, b, e, id, id, i, k))
}

## Changing coordinates to a basis and back gives the identity on the original coefficient rows.
## Only the intermediate family must span.
pub fn change_inverse[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    d: coordinates.Dual[I, R, s, m], b: coordinates.Basis[J, R, s, m], i: I, k: I
) -> (
    matmul.mul(s, b.dual.indices.rows, change(d, b.dual), change(b.dual, d))(i, k) ~= matmul.identity(s, d.equal)(i, k)
) {
    change_trans(d, b, d, i, k) >> identity(d, i, k)
}

## Computes the trace of a linear endomorphism in a given basis.
pub fn trace[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    b: coordinates.Basis[I, R, s, m], f: linear_map.Map[R, s, m, m]
) -> R {
    matmul.trace(s, b.dual.indices.rows, matrix(b.dual, b.dual, f))
}

## For maps in opposite directions over a commutative semiring, both composites have the same trace.
## No bijection between the index types of the two bases is needed.
pub fn trace_compose[
    I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R],
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    comm: monoid.Commutative(s.mul), b: coordinates.Basis[I, R, s, m], c: coordinates.Basis[J, R, s, n],
    g: linear_map.Map[R, s, n, m], f: linear_map.Map[R, s, m, n]
) -> (trace(b, linear_map.compose(g, f)) ~= trace(c, linear_map.compose(f, g))) {
    let d = b.dual;
    let e = c.dual;
    let xs = d.indices.rows;
    let ys = e.indices.rows;
    let a = matrix(d, e, f);
    let h = matrix(e, d, g);
    let left = (i: I) => d.coord(i).apply(g.apply(f.apply(d.vector(i))));
    let right = (j: J) => e.coord(j).apply(f.apply(g.apply(e.vector(j))));
    Id.reverse(fold.rows(s.add, xs, ys, (i, j) => s.mul.join(a(i, j), h(j, i)), left,
        i => Id.reverse(compose(d, c, d, g, f, i, i)))) >>
        matmul.trace_mul(s, xs, ys, a, h, (i, j) => comm(a(i, j), h(j, i))) >>
        fold.rows(s.add, ys, xs, (j, i) => s.mul.join(h(j, i), a(i, j)), right,
            j => Id.reverse(compose(e, b, e, f, g, j, j)))
}

## Over a commutative semiring the trace does not depend on the chosen basis.
pub fn trace_eq[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    comm: monoid.Commutative(s.mul), b: coordinates.Basis[I, R, s, m], c: coordinates.Basis[J, R, s, m],
    f: linear_map.Map[R, s, m, m]
) -> (trace(b, f) ~= trace(c, f)) {
    trace_compose(comm, b, c, linear_map.identity(m), f)
}

## The endomorphism sending each vector `x` to `f(x) • v` has trace `f(v)`.
## Both the vector and the linear functional may be zero.
pub fn trace_rank_one[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    comm: monoid.Commutative(s.mul), b: coordinates.Basis[I, R, s, m], v: m.V,
    f: linear_map.Map[R, s, m, semimodule.regular(s)]
) -> (trace(b, linear_map.compose(linear_map.extend(m, v), f)) ~= f.apply(v)) {
    let scalar = coordinates.regular(s);
    trace_compose(comm, b, scalar, linear_map.extend(m, v), f) >>
        s.add.right(f.apply(m.scale(s.mul.unit, v))) >> Id.map(f.apply, m.one(v))
}

## The trace of the identity counts basis vectors in the scalar semiring.
pub fn trace_identity[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    b: coordinates.Basis[I, R, s, m]
) -> (trace(b, linear_map.identity(m)) ~= semiring.cast(s).apply(finite.size(b.dual.indices.rows))) {
    let d = b.dual;
    fold.congr(s.add, d.indices.rows, i => change(d, d)(i, i), i => matmul.identity(s, d.equal)(i, i),
        i => identity(d, i, i)) >>
        matmul.trace_identity(s, d.equal, d.indices.rows)
}

## Finite bases of the same semimodule have equal sizes after casting into the commutative scalar semiring.
## This alone need not recover a natural number in positive characteristic.
pub fn cast_size_eq[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    comm: monoid.Commutative(s.mul), b: coordinates.Basis[I, R, s, m], c: coordinates.Basis[J, R, s, m]
) -> (
    semiring.cast(s).apply(finite.size(b.dual.indices.rows)) ~= semiring.cast(s).apply(finite.size(c.dual.indices.rows))
) {
    Id.reverse(trace_identity(b)) >> trace_eq(comm, b, c, linear_map.identity(m)) >> trace_identity(c)
}

## Equal basis lengths as natural numbers, provided natural casts into the commutative scalar semiring are injective.
pub fn size_eq[I: Type@<0>, J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    comm: monoid.Commutative(s.mul),
    injective: (a: Nat, b: Nat, same: semiring.cast(s).apply(a) ~= semiring.cast(s).apply(b)) -> (a ~= b),
    b: coordinates.Basis[I, R, s, m], c: coordinates.Basis[J, R, s, m]
) -> (finite.size(b.dual.indices.rows) ~= finite.size(c.dual.indices.rows)) {
    injective(finite.size(b.dual.indices.rows), finite.size(c.dual.indices.rows), cast_size_eq(comm, b, c))
}

fn sample(i: Bool, j: Bool) -> Int {
    if i { if j { -1 } else { 3 } } else { if j { 2 } else { 1 } }
}

fn test_row_coordinates() -> Bool {
    let d = coordinates.plane(ring.integers.base).dual;
    let f = realize(d, d, sample);
    let out: finite.Pair[Int, Int] = f.apply(finite.pair(2, 5));
    if out.fst == 17 { out.snd == -1 } else { false }
}

fn test_round_trip() -> Bool {
    let d = coordinates.plane(ring.integers.base).dual;
    let a = matrix(d, d, realize(d, d, sample));
    let g = realize(d, d, a);
    let v: finite.Pair[Int, Int] = g.apply(finite.pair(-3, 1));
    if (a(false, true) == 2, a(true, false) == 3) {
        if v.fst == 0 { v.snd == -7 } else { false }
    } else { false }
}
