@doc.module("Rectangular matrix products and traces over semirings, with explicit lists of inner indices.")

import equality;
import finite;
import fold;
import power;
import reindex;
import ring;
import semimodule;
import semiring;

infixr:30 ">>" = Id.compose;

## Multiplies an `I` by `J` matrix by a `J` by `K` matrix, in that order.
## Every occurrence in `xs` contributes one term. An empty inner list gives the zero matrix.
pub open fn mul[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: List[J], a: (I, J) -> R, b: (J, K) -> R
) -> (I, K) -> R {
    # Keep nested matrix products out of fold.product's callback cycle on Spore alpha.2.
    (i, k) => List.induct[J](_ => R, s.add.unit,
        (j, _, rest) => s.add.join(s.mul.join(a(i, j), b(j, k)), rest), xs)
}

## Adds two matrices of the same shape entry by entry. No enumeration is required.
pub open fn add[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], a: (I, J) -> R, b: (I, J) -> R
) -> (I, J) -> R {
    (i, j) => s.add.join(a(i, j), b(i, j))
}

## Left multiplication distributes over a sum of two matrices, even with repeated inner indices.
pub fn mul_add[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: List[J], a: (I, J) -> R, b: (J, K) -> R, c: (J, K) -> R, i: I, k: K
) -> (mul(s, xs, a, add(s, b, c))(i, k) ~= add(s, mul(s, xs, a, b), mul(s, xs, a, c))(i, k)) {
    let term = (d: (J, K) -> R) => (j: J) => s.mul.join(a(i, j), d(j, k));
    fold.congr(s.add, xs, term(add(s, b, c)), j => s.add.join(term(b)(j), term(c)(j)),
        j => s.mul_add(a(i, j), b(j, k), c(j, k))) >>
        Id.reverse(fold.pointwise(s.add, s.comm, xs, term(b), term(c)))
}

## Right multiplication distributes over a sum of two matrices, preserving scalar order.
pub fn add_mul[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: List[J], a: (I, J) -> R, b: (I, J) -> R, c: (J, K) -> R, i: I, k: K
) -> (mul(s, xs, add(s, a, b), c)(i, k) ~= add(s, mul(s, xs, a, c), mul(s, xs, b, c))(i, k)) {
    let term = (d: (I, J) -> R) => (j: J) => s.mul.join(d(i, j), c(j, k));
    fold.congr(s.add, xs, term(add(s, a, b)), j => s.add.join(term(a)(j), term(b)(j)),
        j => s.add_mul(a(i, j), b(i, j), c(j, k))) >>
        Id.reverse(fold.pointwise(s.add, s.comm, xs, term(a), term(b)))
}

## The identity matrix has one on the diagonal and zero elsewhere. Only index equality is tested.
pub open fn identity[I: Type@<0>, R: Type@<0>](s: semiring.Semiring[R], d: equality.Decidable[I]) -> (I, I) -> R {
    (i, j) => if d.same(i, j) { s.mul.unit } else { s.add.unit }
}

## A complete enumeration makes the identity matrix a left identity for every rectangular matrix.
pub fn identity_mul[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], d: equality.Decidable[I], xs: finite.Enumeration[I], a: (I, J) -> R, i: I, j: J
) -> (mul(s, xs.rows, identity(s, d), a)(i, j) ~= a(i, j)) {
    let column = (k: I) => a(k, j);
    let test = (k: I) => d.same(i, k);
    fold.congr(s.add, xs.rows, k => s.mul.join(identity(s, d)(i, k), column(k)),
        k => if test(k) { column(k) } else { s.add.unit },
        k => semimodule.indicator_scale(semimodule.regular(s), test(k), column(k))) >>
        fold.single(s.add, xs, column, i, test, d.diagonal(i), k => h => Id.reverse(d.reflects(i, k)(h)))
}

## A complete enumeration makes the identity matrix a right identity for every rectangular matrix.
pub fn mul_identity[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], d: equality.Decidable[J], xs: finite.Enumeration[J], a: (I, J) -> R, i: I, j: J
) -> (mul(s, xs.rows, a, identity(s, d))(i, j) ~= a(i, j)) {
    let row = (k: J) => a(i, k);
    let test = (k: J) => d.same(k, j);
    fold.congr(s.add, xs.rows, k => s.mul.join(row(k), identity(s, d)(k, j)),
        k => if test(k) { row(k) } else { s.add.unit },
        k => semiring.mul_indicator(s, row(k), test(k))) >>
        fold.single(s.add, xs, row, j, test, d.diagonal(j), k => d.reflects(k, j))
}

## Changing the order of a complete inner enumeration preserves each entry of a matrix product.
pub fn reindex_mul[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], d: equality.Decidable[J], xs: finite.Enumeration[J], ys: finite.Enumeration[J],
    a: (I, J) -> R, b: (J, K) -> R, i: I, k: K
) -> (mul(s, xs.rows, a, b)(i, k) ~= mul(s, ys.rows, a, b)(i, k)) {
    reindex.product(s.add, s.comm, d, xs, ys, j => s.mul.join(a(i, j), b(j, k)))
}

## Applying a semiring homomorphism entrywise preserves matrix multiplication.
pub fn map_mul[
    I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>, S: Type@<0>, s: semiring.Semiring[R], t: semiring.Semiring[S]
](h: semiring.Hom[R, S, s, t], xs: List[J], a: (I, J) -> R, b: (J, K) -> R, i: I, k: K) -> (
    h.apply(mul(s, xs, a, b)(i, k)) ~=
        mul[I, J, K, S](t, xs, (u, j) => h.apply(a(u, j)), (j, v) => h.apply(b(j, v)))(i, k)
) {
    let term = (j: J) => s.mul.join(a(i, j), b(j, k));
    fold.map(semiring.additive(h), xs, term) >>
        fold.congr(t.add, xs, j => h.apply(term(j)), j => t.mul.join(h.apply(a(i, j)), h.apply(b(j, k))),
            j => h.mul(a(i, j), b(j, k)))
}

## Reassociates three rectangular factors without commuting scalars.
## Both inner lists may contain repetitions or be empty.
pub fn assoc[I: Type@<0>, J: Type@<0>, K: Type@<0>, L: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: List[J], ys: List[K], a: (I, J) -> R, b: (J, K) -> R, c: (K, L) -> R, i: I, l: L
) -> (mul(s, ys, mul(s, xs, a, b), c)(i, l) ~= mul(s, xs, a, mul(s, ys, b, c))(i, l)) {
    let m = s.mul;
    let cell = (k: K, j: J) => m.join(m.join(a(i, j), b(j, k)), c(k, l));
    let left = (k: K) => m.join(mul(s, xs, a, b)(i, k), c(k, l));
    let right = (j: J) => m.join(a(i, j), mul(s, ys, b, c)(j, l));
    let expand = (k: K) => fold.map(semiring.right(s, c(k, l)), xs, j => m.join(a(i, j), b(j, k)));
    let collect = (j: J) => fold.congr(s.add, ys, k => cell(k, j), k => m.join(a(i, j), m.join(b(j, k), c(k, l))),
        k => m.assoc(a(i, j), b(j, k), c(k, l))) >>
        Id.reverse(fold.map(semiring.left(s, a(i, j)), ys, k => m.join(b(j, k), c(k, l))));
    # Infer the equality on sums first: alpha.2 otherwise treats the nested products as recursive.
    let result = Id.reverse(fold.rows(s.add, ys, xs, cell, left, k => Id.reverse(expand(k)))) >>
        fold.exchange(s.add, s.comm, ys, xs, cell) >>
        fold.rows(s.add, xs, ys, (j, k) => cell(k, j), right, collect);
    result
}

## Multiplies the coordinate row `x` by the matrix `a`. Coefficients multiply entries on the left.
pub open fn row_mul[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: List[I], x: I -> R, a: (I, J) -> R
) -> J -> R {
    let row = (_: Unit, i: I) => x(i);
    j => mul(s, xs, row, a)((), j)
}

## Every input row whose product with `a` vanishes in every column is zero.
## Over a ring this expresses row independence. Over a general semiring it need not imply injectivity.
pub open fn TrivialLeftKernel[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: finite.Enumeration[I], a: (I, J) -> R
) -> Type {
    (c: I -> R, zero: (j: J) -> (row_mul(s, xs.rows, c, a)(j) ~= s.add.unit), i: I) -> (c(i) ~= s.add.unit)
}

## Right multiplication of a row distributes over row addition for any list of inner indices.
pub fn row_add[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: List[I], u: I -> R, v: I -> R, b: (I, J) -> R, j: J
) -> (
    row_mul(s, xs, i => s.add.join(u(i), v(i)), b)(j) ~=
        s.add.join(row_mul(s, xs, u, b)(j), row_mul(s, xs, v, b)(j))
) {
    add_mul(s, xs, (_: Unit, i: I) => u(i), (_: Unit, i: I) => v(i), b, (), j)
}

## A scalar multiplying a row on the left stays on the left after the row acts on a matrix.
pub fn row_scale[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: List[I], a: R, u: I -> R, b: (I, J) -> R, j: J
) -> (row_mul(s, xs, i => s.mul.join(a, u(i)), b)(j) ~= s.mul.join(a, row_mul(s, xs, u, b)(j))) {
    let m = s.mul;
    let term = (i: I) => m.join(u(i), b(i, j));
    fold.congr(s.add, xs, i => m.join(m.join(a, u(i)), b(i, j)), i => m.join(a, term(i)),
        i => m.assoc(a, u(i), b(i, j))) >> Id.reverse(fold.map(semiring.left(s, a), xs, term))
}

## Acting on a row twice agrees with acting once by the matrix product.
pub fn row_mul_mul[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: List[I], ys: List[J], x: I -> R, a: (I, J) -> R, b: (J, K) -> R, k: K
) -> (row_mul(s, ys, row_mul(s, xs, x, a), b)(k) ~= row_mul(s, xs, x, mul(s, ys, a, b))(k)) {
    assoc(s, xs, ys, (_: Unit, i: I) => x(i), a, b, (), k)
}

## Adds the listed diagonal entries. Use a complete enumeration for the ordinary trace.
pub open fn trace[I: Type@<0>, R: Type@<0>](s: semiring.Semiring[R], xs: List[I], a: (I, I) -> R) -> R {
    # An entry can itself use a finite sum and its proof. Keep the trace callback distinct on alpha.2.
    List.induct[I](_ => R, s.add.unit, (i, _, rest) => s.add.join(a(i, i), rest), xs)
}

## The trace of the identity is the list length cast into the scalar semiring.
## Distinct lengths may have the same image, for example in positive characteristic.
pub fn trace_identity[I: Type@<0>, R: Type@<0>](s: semiring.Semiring[R], d: equality.Decidable[I], xs: List[I]) -> (
    trace(s, xs, identity(s, d)) ~= semiring.cast(s).apply(finite.size(xs))
) {
    fold.congr(s.add, xs, i => identity(s, d)(i, i), _ => s.mul.unit,
        i => Id.map(b => if b { s.mul.unit } else { s.add.unit }, d.diagonal(i))) >>
        power.constant_product(s.add, xs, s.mul.unit)
}

## The trace of a sum is the sum of the traces, without a commutativity condition on multiplication.
pub fn trace_add[I: Type@<0>, R: Type@<0>](s: semiring.Semiring[R], xs: List[I], a: (I, I) -> R, b: (I, I) -> R) -> (
    trace(s, xs, add(s, a, b)) ~= s.add.join(trace(s, xs, a), trace(s, xs, b))
) {
    Id.reverse(fold.pointwise(s.add, s.comm, xs, i => a(i, i), i => b(i, i)))
}

## Swapping rectangular factors preserves the trace if each pair of entries being multiplied commutes.
## The two square products can have different sizes.
pub fn trace_mul[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: List[I], ys: List[J], a: (I, J) -> R, b: (J, I) -> R,
    comm: (i: I, j: J) -> (s.mul.join(a(i, j), b(j, i)) ~= s.mul.join(b(j, i), a(i, j)))
) -> (trace(s, xs, mul(s, ys, a, b)) ~= trace(s, ys, mul(s, xs, b, a))) {
    let cell = (i: I, j: J) => s.mul.join(a(i, j), b(j, i));
    fold.exchange(s.add, s.comm, xs, ys, cell) >>
        fold.rows(s.add, ys, xs, (j, i) => cell(i, j), j => mul(s, xs, b, a)(j, j),
            j => fold.congr(s.add, xs, i => cell(i, j), i => s.mul.join(b(j, i), a(i, j)),
                i => comm(i, j)))
}

fn row(_: Unit, j: Bool) -> Int { if j { -3 } else { 2 } }

fn column(i: Bool, _: Unit) -> Int { if i { 5 } else { -4 } }

fn test_rectangular_trace() -> Bool {
    let s = ring.integers.base;
    let small = mul(s, finite.bits.rows, row, column);
    let large = mul(s, finite.unit.rows, column, row);
    if (small((), ()) == -23, large(false, true) == 12, large(true, false) == 10) {
        trace(s, finite.bits.rows, large) == -23
    } else { false }
}

fn test_inner_lists() -> Bool {
    let s = ring.integers.base;
    let empty: List[Bool] = [];
    if mul(s, empty, row, column)((), ()) == 0 {
        mul(s, [true, false, true], row, column)((), ()) == -38
    } else { false }
}

fn test_associated() -> Bool {
    let s = ring.integers.base;
    let square = mul(s, finite.unit.rows, column, row);
    let scalar = mul(s, finite.bits.rows, row, column);
    let left = mul(s, finite.unit.rows, scalar, row);
    let right = mul(s, finite.bits.rows, row, square);
    if (left((), false) == -46, left((), true) == 69) {
        if right((), false) == -46 { right((), true) == 69 } else { false }
    } else { false }
}
