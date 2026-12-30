@doc.module("Integer dot products over lists of indices, their parity, and exact halving.")

import equality;
import finite;
import fold;
import halving;
import int_add;
import integer;
import reindex;
import selection;

infixr:30 ">>" = Id.compose;

## Accumulates selected bits by exclusive or, with `false` as the empty result.
pub open static binary = selection.from_monoid(integer.xor_monoid);

## Sums `z(i) * v(i)` once per occurrence of each index. The empty list gives zero.
pub open fn dot[A: Type@<0>](rows: List[A], z: A -> Int, v: A -> Int) -> Int {
    fold.product(int_add.addition, rows, i => z(i) * v(i))
}

## With decidable index equality, the dot product is independent of the enumeration.
pub fn dot_reindex[A: Type@<0>](
    d: equality.Decidable[A], xs: finite.Enumeration[A], ys: finite.Enumeration[A], z: A -> Int, v: A -> Int
) -> (dot(xs.rows, z, v) ~= dot(ys.rows, z, v)) {
    reindex.product(int_add.addition, int_add.comm, d, xs, ys, i => z(i) * v(i))
}

## To find the parity of the dot product, combine the parity bits of `v(i)` by exclusive or
## at precisely those indices where `z(i)` is odd.
pub fn parity[A: Type@<0>](rows: List[A], z: A -> Int, v: A -> Int) -> (
    integer.odd(dot(rows, z, v)) ~= selection.mix(rows, binary, i => integer.odd(v(i)), i => integer.odd(z(i)))
) {
    let term = (i: A) => z(i) * v(i);
    let value = (i: A) => integer.odd(v(i));
    let hit = (i: A) => integer.odd(z(i));
    fold.map(integer.parity, rows, term) >>
        fold.select_eq(integer.xor_monoid, rows, i => integer.odd(term(i)), value, hit,
            i => integer.product(z(i), v(i)))
}

## If every entry of `v` is even, halve those entries before taking the dot product.
## Doubling the result recovers the original dot product.
pub fn halve[A: Type@<0>](
    rows: List[A], z: A -> Int, v: A -> Int, even: (i: A) -> (integer.odd(v(i)) ~= false)
) -> (halving.shift(dot(rows, z, i => halving.half(v(i)))) ~= dot(rows, z, v)) {
    let term = (i: A) => z(i) * halving.half(v(i));
    fold.map(halving.doubling, rows, term) >>
        fold.congr(int_add.addition, rows, i => halving.shift(term(i)), i => z(i) * v(i),
            i => halving.product(z(i), halving.half(v(i))) >>
                Id.map(x => z(i) * x, halving.restore(v(i), even(i))))
}

fn test_empty_dot() -> Bool {
    dot[Bool]([], _ => 2, _ => -3) == 0
}

fn test_signed_dot() -> Bool {
    let z = (i: Bool) => if i { -3 } else { 2 };
    let v = (i: Bool) => if i { 5 } else { -4 };
    dot([true, false], z, v) == -23
}

fn test_multiplicity() -> Bool {
    let z = (b: Bool) => if b { 3 } else { -4 };
    let v = (b: Bool) => if b { 2 } else { 1 };
    if dot([true, false, true], z, v) == 8 { dot([false, true], z, v) == 2 } else { false }
}

fn test_even_coefficients() -> Bool {
    let z = (i: Bool) => if i { 3 } else { -2 };
    let v = (i: Bool) => if i { -6 } else { 4 };
    dot([false, true], z, i => halving.half(v(i))) == -13
}
