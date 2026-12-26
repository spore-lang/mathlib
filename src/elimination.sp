@doc.module("Fraction-free row elimination, including the effect of deleting a cleared column in a matrix product.")

import finite;
import fold;
import matmul;
import monoid;
import ring;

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
    let s = r.base;
    let m = s.mul;
    let c = clear(r, a, x, k);
    let p = a(x, k);
    let q = r.negatives.inv(a(i, k));
    let u = (t: J) => m.join(p, a(i, t));
    let v = (t: J) => m.join(q, a(x, t));
    let term = (t: J) => m.join(c(i, t), b(t, j));
    let drop = Id.map(t => m.join(t, b(k, j)), clear_at(r, a, x, k, i, swap)) >> s.zero_mul(b(k, j));
    let result = Id.reverse(fold.erase_unit(s.add, h, term, drop)) >> matmul.row_add(s, ys, u, v, b, j) >>
        Id.map(t => s.add.join(t, matmul.row_mul(s, ys, v, b)(j)), matmul.row_scale(s, ys, p, t => a(i, t), b, j)) >>
        Id.map(t => s.add.join(m.join(p, matmul.mul(s, ys, a, b)(i, j)), t), matmul.row_scale(s, ys, q, t => a(x, t), b, j));
    result
}

fn test_nonunit_pivot() -> Bool {
    let a = (i: Bool, j: Bool) => if i { if j { 5 } else { -3 } } else { if j { 1 } else { 2 } };
    let c = clear(ring.integers, a, false, false);
    if (c(false, false) == 0, c(false, true) == 0, c(true, false) == 0) { c(true, true) == 13 } else { false }
}
