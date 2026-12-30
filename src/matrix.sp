@doc.module("Sums of squares and zero-column bounds for rectangular integer matrices.")

import equality;
import finite;
import integer;
import measure;
import reindex;

infixr:30 ">>" = Id.compose;

fn squared[A: Type@<0>, B: Type@<0>](matrix: (A, B) -> Int, j: B) -> A -> Nat {
    i => integer.square(matrix(i, j))
}

## Sums the squares in column `j` over the listed rows, counting repeated rows each time.
pub fn column_sq[A: Type@<0>, B: Type@<0>](rows: List[A], matrix: (A, B) -> Int, j: B) -> Nat {
    finite.subtotal(rows, squared(matrix, j))
}

fn weights[A: Type@<0>, B: Type@<0>](rows: List[A], matrix: (A, B) -> Int) -> B -> Nat {
    j => column_sq(rows, matrix, j)
}

## Returns the sum of squared entries, not its square root. Row and column types may differ.
## Repeated indices count once per occurrence.
pub fn frobenius_sq[A: Type@<0>, B: Type@<0>](rows: List[A], cols: List[B], matrix: (A, B) -> Int) -> Nat {
    finite.sum(cols, weights(rows, matrix))
}

## Expresses a column's sum of squares as a `finite.sum` over its row indices.
pub fn column_formula[A: Type@<0>, B: Type@<0>](rows: List[A], matrix: (A, B) -> Int, j: B) -> (
    column_sq(rows, matrix, j) ~= finite.sum(rows, i => integer.square(matrix(i, j)))
) {
    refl(column_sq(rows, matrix, j))
}

## Expresses the squared Frobenius norm as the sum of the column sums of squares.
pub fn frobenius_formula[A: Type@<0>, B: Type@<0>](rows: List[A], cols: List[B], matrix: (A, B) -> Int) -> (
    frobenius_sq(rows, cols, matrix) ~= finite.sum(cols, j => column_sq(rows, matrix, j))
) {
    refl(finite.sum(cols, weights(rows, matrix)))
}

## Swaps the row and column arguments of an integer matrix.
pub open fn transpose[A: Type@<0>, B: Type@<0>](matrix: (A, B) -> Int) -> (B, A) -> Int {
    (j, i) => matrix(i, j)
}

## Transposing the matrix and swapping the index lists preserves the sum of squares.
pub fn transpose_sq[A: Type@<0>, B: Type@<0>](rows: List[A], cols: List[B], matrix: (A, B) -> Int) -> (
    frobenius_sq(rows, cols, matrix) ~= frobenius_sq(cols, rows, transpose(matrix))
) {
    measure.exchange(cols, rows, (j, i) => integer.square(matrix(i, j)))
}

## Selecting columns by an embedding cannot increase the sum of squares. The row list may repeat.
pub fn restrict_cols[A: Type@<0>, B: Type@<0>, C: Type@<0>](
    rows: List[A], ys: finite.Enumeration[B], cols: finite.Enumeration[C],
    select: finite.Embedding[B, C], matrix: (A, C) -> Int
) -> measure.at_most(
    frobenius_sq(rows, ys.rows, (i, y) => matrix(i, select.at(y))), frobenius_sq(rows, cols.rows, matrix)
) {
    measure.sum_injective(ys, cols, select, weights(rows, matrix))
}

## Selecting rows by an embedding cannot increase the sum of squares. The column list may repeat.
pub fn restrict_rows[A: Type@<0>, B: Type@<0>, C: Type@<0>](
    xs: finite.Enumeration[A], rows: finite.Enumeration[B], cols: List[C],
    select: finite.Embedding[A, B], matrix: (B, C) -> Int
) -> measure.at_most(
    frobenius_sq(xs.rows, cols, (x, j) => matrix(select.at(x), j)), frobenius_sq(rows.rows, cols, matrix)
) {
    let sub = (x: A, j: C) => matrix(select.at(x), j);
    let bound = restrict_cols(cols, xs, rows, select, transpose(matrix));
    let sub_flip = frobenius_sq(cols, xs.rows, transpose(sub));
    Id.map(n => n <= frobenius_sq(rows.rows, cols, matrix), transpose_sq(xs.rows, cols, sub)) >>
        Id.map(n => sub_flip <= n, transpose_sq(rows.rows, cols, matrix)) >> bound
}

## Splits the sum of squares by column tag, counting one block per occurrence in `tags`.
pub fn col_blocks[T: Type@<0>, A: Type@<0>, B: Type@<0>](
    tags: List[T], rows: List[A], cols: List[B], matrix: (A, finite.Pair[T, B]) -> Int
) -> (
    frobenius_sq(rows, finite.pairs(tags, cols), matrix) ~=
        finite.sum(tags, t => frobenius_sq(rows, cols, (i, j) => matrix(i, finite.pair(t, j))))
) {
    measure.sum_pairs(tags, cols, weights(rows, matrix))
}

## Splits the sum of squares by row tag, counting one block per occurrence in `tags`.
pub fn row_blocks[T: Type@<0>, A: Type@<0>, B: Type@<0>](
    tags: List[T], rows: List[A], cols: List[B], matrix: (finite.Pair[T, A], B) -> Int
) -> (
    frobenius_sq(finite.pairs(tags, rows), cols, matrix) ~=
        finite.sum(tags, t => frobenius_sq(rows, cols, (i, j) => matrix(finite.pair(t, i), j)))
) {
    let m = transpose(matrix);
    let block = (t: T) => (i: A, j: B) => matrix(finite.pair(t, i), j);
    let parts = col_blocks(tags, cols, rows, m);
    let flip = finite.same_sum(tags, t => frobenius_sq(cols, rows, transpose(block(t))),
        t => frobenius_sq(rows, cols, block(t)), t => Id.reverse(transpose_sq(rows, cols, block(t))));
    transpose_sq(finite.pairs(tags, rows), cols, matrix) >> parts >> flip
}

fn masked_square(hit: Bool, z: Int) -> (
    integer.square(if hit { z } else { 0 }) ~= (if hit { integer.square(z) } else { finite.zero })
) {
    match hit { Bool.True {} => refl(integer.square(z)), Bool.False {} => refl(finite.zero) }
}

## Replacing each row by copies indexed by `extra` preserves the sum of squares if `keep`
## retains exactly one occurrence per row and the other copies are zero.
pub fn pad_rows[A: Type@<0>, B: Type@<0>, C: Type@<0>](
    rows: List[A], extra: List[B], cols: List[C], keep: (A, B) -> Bool, matrix: (A, C) -> Int,
    once: (i: A) -> (finite.count(extra, k => keep(i, k)) ~= finite.one)
) -> (
    frobenius_sq(finite.pairs(rows, extra), cols,
        (p, j) => if keep(p.fst, p.snd) { matrix(p.fst, j) } else { 0 }) ~= frobenius_sq(rows, cols, matrix)
) {
    let padded = (p: finite.Pair[A, B], j: C) => if keep(p.fst, p.snd) { matrix(p.fst, j) } else { 0 };
    let all = finite.pairs(rows, extra);
    finite.same_sum(cols, weights(all, padded), weights(rows, matrix), j => {
        let f = squared(padded, j);
        let value = squared(matrix, j);
        let row = (i: A) => finite.subtotal(extra, k => f(finite.pair(i, k)));
        let eq = finite.same_sum(rows, row, value, i => {
            let test = (k: B) => keep(i, k);
            let w = value(i);
            let mask = finite.same_sum(extra, k => f(finite.pair(i, k)),
                k => if test(k) { w } else { finite.zero }, k => masked_square(test(k), matrix(i, j)));
            mask >> Id.reverse(measure.weigh(extra, test, w)) >>
                Id.map(n => w * n, once(i)) >> measure.zero_left(w)
        });
        measure.sum_pairs(rows, extra, f) >> eq
    })
}

## If a column has zero sum of squares, its entry in row `i` is zero.
## The test must match exactly once and identify that row.
pub fn zero_entry[A: Type@<0>, B: Type@<0>](
    rows: List[A], matrix: (A, B) -> Int, j: B, zero: measure.is_zero(column_sq(rows, matrix, j)) ~= true,
    i: A, p: A -> Bool, once: finite.count(rows, p) ~= finite.one, only: (x: A) -> (p(x) ~= true) -> (x ~= i)
) -> (matrix(i, j) ~= 0) {
    let weight = squared(matrix, j);
    let bound = measure.term_bound(rows, weight, i, p, once, only);
    let limited = Id.transport[Nat, column_sq(rows, matrix, j), finite.sum(rows, weight)](
        n => measure.at_most(n, finite.zero), column_formula(rows, matrix, j), zero);
    let tiny = measure.trans(weight(i), finite.sum(rows, weight), finite.zero, bound, limited);
    integer.square_zero(matrix(i, j), measure.below_zero(weight(i), tiny))
}

## Counts columns that vanish on all listed rows. With no rows, every listed column counts.
pub fn zero_columns[A: Type@<0>, B: Type@<0>](rows: List[A], cols: List[B], matrix: (A, B) -> Int) -> Nat {
    finite.count(cols, j => measure.is_zero(column_sq(rows, matrix, j)))
}

## The number of listed columns is at most the zero-column count plus the sum of squares, since each
## nonzero integer column contributes at least one.
pub fn column_bound[A: Type@<0>, B: Type@<0>](rows: List[A], cols: List[B], matrix: (A, B) -> Int) -> measure.at_most(
    finite.size(cols), zero_columns(rows, cols, matrix) + frobenius_sq(rows, cols, matrix)
) {
    let weight = weights(rows, matrix);
    Id.transport[Nat, finite.sum(cols, weight), frobenius_sq(rows, cols, matrix)](
        e => measure.at_most(finite.size(cols), zero_columns(rows, cols, matrix) + e),
        Id.reverse(frobenius_formula(rows, cols, matrix)), measure.zero_budget(cols, weight))
}

## Builds an integer matrix with entry one where `p` holds and zero elsewhere.
pub open fn indicator[A: Type@<0>, B: Type@<0>](p: (A, B) -> Bool) -> (A, B) -> Int {
    (i, j) => integer.bit(p(i, j))
}

fn indicator_column[A: Type@<0>, B: Type@<0>](rows: List[A], p: (A, B) -> Bool, j: B) -> (
    column_sq(rows, indicator(p), j) ~= finite.count(rows, i => p(i, j))
) {
    let weight = squared(indicator(p), j);
    let lit = (i: A) => if p(i, j) { finite.one } else { finite.zero };
    column_formula(rows, indicator(p), j) >>
        finite.same_sum(rows, weight, lit, i => integer.square_bit(p(i, j))) >>
        finite.sum_indicator(rows, i => p(i, j))
}

## If each column has exactly one match over the listed rows, the indicator matrix has sum of squares
## equal to the number of listed columns. No row condition is needed.
pub fn one_per_column[A: Type@<0>, B: Type@<0>](
    rows: List[A], cols: List[B], p: (A, B) -> Bool,
    once: (j: B) -> (finite.count(rows, i => p(i, j)) ~= finite.one)
) -> (frobenius_sq(rows, cols, indicator(p)) ~= finite.size(cols)) {
    match cols {
        List.Empty {} => refl(finite.zero),
        List.Item { value: let j, rest: let tail } => {
            let rest = frobenius_sq(rows, tail, indicator(p));
            Id.map(n => rest + n, indicator_column(rows, p, j) >> once(j)) >>
                Id.map(finite.next, one_per_column(rows, tail, p, once))
        }
    }
}

## Uses `row.pack` and `col.pack` to look up the original entry at each new pair of indices.
pub fn relabel[A: Type@<0>, B: Type@<0>, C: Type@<0>, D: Type@<0>](
    row: finite.Iso[A, C], col: finite.Iso[B, D], matrix: (C, D) -> Int
) -> (A, B) -> Int {
    (i, j) => matrix(row.pack(i), col.pack(j))
}

## Changing both axes by isomorphisms preserves the sum of squares. The four enumerations may be chosen
## independently, with decidable equality on the new axes.
pub fn reindex_sq[A: Type@<0>, B: Type@<0>, C: Type@<0>, D: Type@<0>](
    da: equality.Decidable[A], db: equality.Decidable[B],
    row: finite.Iso[A, C], col: finite.Iso[B, D],
    xs: finite.Enumeration[A], ys: finite.Enumeration[B],
    rows: finite.Enumeration[C], cols: finite.Enumeration[D], matrix: (C, D) -> Int
) -> (
    frobenius_sq(xs.rows, ys.rows, relabel(row, col, matrix)) ~=
        frobenius_sq(rows.rows, cols.rows, matrix)
) {
    let renamed = relabel(row, col, matrix);
    let column = (j: B) => {
        let k = col.pack(j);
        column_formula(xs.rows, renamed, j) >>
            reindex.sum_iso(da, row, xs, rows, squared(matrix, k)) >>
            Id.reverse(column_formula(rows.rows, matrix, k))
    };
    frobenius_formula(xs.rows, ys.rows, renamed) >>
        finite.same_sum(ys.rows, weights(xs.rows, renamed), j => column_sq(rows.rows, matrix, col.pack(j)), column) >>
        reindex.sum_iso(db, col, ys, cols, weights(rows.rows, matrix)) >>
        Id.reverse(frobenius_formula(rows.rows, cols.rows, matrix))
}

fn test_signed_off_diagonal_energy() -> Bool {
    let noise = (i: Bool, j: Bool) => if i { if j { 0 } else { 2 } } else { if j { -3 } else { 0 } };
    Int.of_nat(frobenius_sq(finite.bits.rows, finite.bits.rows, noise)) == 13
}

fn original(i: Bool, _: Unit) -> Int { if i { -2 } else { 3 } }

fn padded(p: finite.Pair[Bool, Bool], j: Unit) -> Int {
    if p.snd { original(p.fst, j) } else { 0 }
}

fn padding_example() -> (
    frobenius_sq(finite.pairs(finite.bits.rows, finite.bits.rows), finite.unit.rows, padded) ~=
        frobenius_sq(finite.bits.rows, finite.unit.rows, original)
) {
    pad_rows(finite.bits.rows, finite.bits.rows, finite.unit.rows, (_, k) => k, original, _ => refl(finite.one))
}

fn test_padded_rows() -> Bool {
    let bits = finite.bits.rows;
    let rows = finite.pairs(bits, bits);
    let cols = finite.unit.rows;
    if Int.of_nat(frobenius_sq(rows, cols, padded)) == 13 {
        Int.of_nat(frobenius_sq(cols, rows, transpose(padded))) == 13
    } else { false }
}

fn test_row_blocks() -> Bool {
    let m = (p: finite.Pair[Bool, Unit], j: Bool) => if p.fst { if j { -3 } else { 2 } } else { 1 };
    let tags = finite.bits.rows;
    let rows = finite.unit.rows;
    let cols = finite.bits.rows;
    let total = frobenius_sq(finite.pairs(tags, rows), cols, m);
    let by_block = finite.sum(tags, t => frobenius_sq(rows, cols, (i, j) => m(finite.pair(t, i), j)));
    if Int.of_nat(total) == 15 { by_block == total } else { false }
}

fn test_empty_axes() -> Bool {
    let m = (_: Bool, _: Unit) => -3;
    let cols = finite.unit.rows;
    if zero_columns([], cols, m) == finite.one { frobenius_sq(finite.bits.rows, [], m) == finite.zero } else { false }
}

fn test_rectangular_columns() -> Bool {
    let m = (_: Unit, j: Bool) => if j { -2 } else { 0 };
    let rows = finite.unit.rows;
    let cols = finite.bits.rows;
    if zero_columns(rows, cols, m) == finite.one { Int.of_nat(frobenius_sq(rows, cols, m)) == 4 } else { false }
}
