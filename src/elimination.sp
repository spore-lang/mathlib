@doc.module("Fraction-free row elimination, including the effect of deleting a cleared column in a matrix product.")

import finite;
import fold;
import matmul;
import monoid;
import ring;
import semimodule;

infixr:30 ">>" = Id.compose;

## Uses row `x` to clear column `k` by replacing row `i` with the pivot times that row
## minus `a(i, k)` times the pivot row. This also replaces the pivot row by zero.
## No division is used. The column vanishes when its entries commute with the pivot.
pub fn clear[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], a: (I, J) -> R, x: I, k: J
) -> (I, J) -> R {
    let m = r.base.mul;
    (i, j) => r.base.add.join(m.join(a(x, k), a(i, j)), m.join(r.negatives.inv(a(i, k)), a(x, j)))
}

## Clearing an entry needs only its commutation with the pivot, even if either is zero.
pub fn clear_at[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], a: (I, J) -> R, x: I, k: J, i: I,
    swap: r.base.mul.join(a(x, k), a(i, k)) ~= r.base.mul.join(a(i, k), a(x, k))
) -> (clear(r, a, x, k)(i, k) ~= r.base.add.unit) {
    let y = r.base.mul.join(a(x, k), a(i, k));
    let neg = ring.neg_mul(r, a(i, k), a(x, k)) >> Id.map(r.negatives.inv, Id.reverse(swap));
    Id.map(t => r.base.add.join(y, t), neg) >> monoid.right_inverse(r.negatives, y)
}

## A row of coefficients represents a vector as a linear combination. Clearing a column
## and deleting that occurrence has the same effect as clearing the represented vectors.
pub fn clear_combine[I: Type@<0>, J: Type@<0>, R: Type@<0>, ys: List[J], k: J](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], a: (I, J) -> R, v: J -> m.V,
    x: I, h: finite.Member[J, ys, k], i: I,
    swap: r.base.mul.join(a(x, k), a(i, k)) ~= r.base.mul.join(a(i, k), a(x, k))
) -> (
    semimodule.combine(m, finite.erase(h), j => clear(r, a, x, k)(i, j), v) ~=
        m.add.join(m.scale(a(x, k), semimodule.combine(m, ys, j => a(i, j), v)),
            m.scale(r.negatives.inv(a(i, k)), semimodule.combine(m, ys, j => a(x, j), v)))
) {
    let s = r.base;
    let p = a(x, k);
    let q = r.negatives.inv(a(i, k));
    let u = (j: J) => s.mul.join(p, a(i, j));
    let w = (j: J) => s.mul.join(q, a(x, j));
    let term = (j: J) => m.scale(clear(r, a, x, k)(i, j), v(j));
    let drop = Id.map(t => m.scale(t, v(k)), clear_at(r, a, x, k, i, swap)) >> m.zero_scale(v(k));
    let result = Id.reverse(fold.erase_unit(m.add, h, term, drop)) >> semimodule.combine_add(m, ys, u, w, v) >>
        Id.map(t => m.add.join(t, semimodule.combine(m, ys, w, v)),
            Id.reverse(semimodule.scale_combine(m, p, ys, j => a(i, j), v))) >>
        Id.map(t => m.add.join(m.scale(p, semimodule.combine(m, ys, j => a(i, j), v)), t),
            Id.reverse(semimodule.scale_combine(m, q, ys, j => a(x, j), v)));
    result
}

## The same row operation acts on a product after one occurrence of the cleared index is removed.
## A membership witness chooses the occurrence; the other indices need not be distinct.
pub fn clear_mul[
    I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>, ys: List[J], k: J
](
    r: ring.Ring[R], a: (I, J) -> R, b: (J, K) -> R, x: I, h: finite.Member[J, ys, k], i: I, j: K,
    swap: r.base.mul.join(a(x, k), a(i, k)) ~= r.base.mul.join(a(i, k), a(x, k))
) -> (
    matmul.mul(r.base, finite.erase(h), clear(r, a, x, k), b)(i, j) ~=
        r.base.add.join(r.base.mul.join(a(x, k), matmul.mul(r.base, ys, a, b)(i, j)),
            r.base.mul.join(r.negatives.inv(a(i, k)), matmul.mul(r.base, ys, a, b)(x, j)))
) {
    clear_combine(r, semimodule.regular(r.base), a, t => b(t, j), x, h, i, swap)
}

fn test_nonunit_pivot() -> Bool {
    let a = (i: Bool, j: Bool) => if i { if j { 5 } else { -3 } } else { if j { 1 } else { 2 } };
    let c = clear(ring.integers, a, false, false);
    if (c(false, false) == 0, c(false, true) == 0, c(true, false) == 0) { c(true, true) == 13 } else { false }
}
