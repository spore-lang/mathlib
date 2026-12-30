@doc.module("Coefficient recovery and shortest matrix factorizations from spanning rows with an identity submatrix.")

import dimension;
import equality;
import finite;
import matmul;
import measure;
import monoid;
import ring;
import semimodule;
import semiring;

infixr:30 ">>" = Id.compose;

## If the selected columns of `b` form the identity, reading those columns of any row combination
## recovers its coefficients. Multiplication need not commute.
pub fn recover[I: Type@<0>, Y: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], d: equality.Decidable[I], xs: finite.Enumeration[I],
    b: (I, Y) -> R, col: I -> Y,
    block: (i: I, j: I) -> (b(i, col(j)) ~= matmul.identity(s, d)(i, j)),
    w: I -> R, j: I
) -> (matmul.row_mul(s, xs.rows, w, b)(col(j)) ~= w(j)) {
    let e = matmul.identity(s, d);
    semimodule.combine_congr(semimodule.regular(s), xs.rows, w,
        i => b(i, col(j)), i => e(i, j), i => block(i, j)) >>
        matmul.mul_identity(s, d, xs, (_: Unit, i: I) => w(i), (), j)
}

## The selected columns times the selected rows reproduce any row in the span of those rows.
## The coefficients `w` witness membership in the span and do not appear in the resulting product.
## An identity submatrix alone does not imply the span condition.
pub fn reconstruct[X: Type@<0>, Y: Type@<0>, I: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], d: equality.Decidable[I], xs: finite.Enumeration[I],
    a: (X, Y) -> R, row: I -> X, col: I -> Y,
    block: (i: I, j: I) -> (a(row(i), col(j)) ~= matmul.identity(s, d)(i, j)),
    x: X, w: I -> R,
    span: (y: Y) -> (matmul.row_mul(s, xs.rows, w, (i: I, z: Y) => a(row(i), z))(y) ~= a(x, y)), y: Y
) -> (
    matmul.mul[X, I, Y, R](s, xs.rows, (u, j) => a(u, col(j)), (i, v) => a(row(i), v))(x, y) ~= a(x, y)
) {
    let b = (i: I, v: Y) => a(row(i), v);
    semimodule.combine_coeff_congr(semimodule.regular(s), xs.rows, j => a(x, col(j)), w, i => b(i, y),
        j => Id.reverse(span(col(j))) >> recover(s, d, xs, b, col, block, w, j)) >> span(y)
}

## Over a nontrivial commutative ring, every factorization has at least as many inner positions
## as the size of any identity submatrix. No spanning hypothesis or enumeration of `X` or `Y` is needed.
pub fn factor_bound[X: Type@<0>, Y: Type@<0>, I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    d: equality.Decidable[I], xs: finite.Enumeration[I],
    a: (X, Y) -> R, row: I -> X, col: I -> Y,
    block: (i: I, j: I) -> (a(row(i), col(j)) ~= matmul.identity(r.base, d)(i, j)),
    ys: List[J], left: (X, J) -> R, right: (J, Y) -> R,
    same: (x: X, y: Y) -> (matmul.mul(r.base, ys, left, right)(x, y) ~= a(x, y))
) -> measure.at_most(finite.size(xs.rows), finite.size(ys)) {
    dimension.identity_bound(r, comm, distinct, d, xs, ys,
        (i, j) => left(row(i), j), (j, i) => right(j, col(i)),
        (i, j) => same(row(i), col(j)) >> block(i, j))
}

fn test_extra_column() -> Bool {
    let s = ring.integers.base;
    let b = (i: Bool, y: finite.Pair[Bool, Bool]) =>
        if y.fst { if i { -2 } else { 3 } } else { matmul.identity(s, equality.bits)(i, y.snd) };
    let v = matmul.row_mul(s, finite.bits.rows, i => if i { 5 } else { 7 }, b);
    if v(finite.pair(false, false)) == 7 {
        if v(finite.pair(false, true)) == 5 { v(finite.pair(true, true)) == 11 } else { false }
    } else { false }
}

# The top left entry of the two-by-two identity is one, but its first row
# cannot span the second. Sampling just that entry loses the lower right one.
fn test_block_without_span() -> Bool {
    let s = ring.integers.base;
    let a = matmul.identity(s, equality.bits);
    let product = matmul.mul(s, finite.unit.rows,
        (x: Bool, _: Unit) => a(x, false), (_: Unit, y: Bool) => a(false, y));
    if product(true, true) == 0 { a(true, true) == 1 } else { false }
}
