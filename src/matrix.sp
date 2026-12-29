@doc.module("Sums of squares and zero-column bounds for rectangular integer matrices.")

import equality;
import finite;
import integer;
import measure;
import reindex;

infixr:30 ">>" = Id.compose;

# 内层用直接递归，避免在旧版编译器中让两次 sum 共用回调。
fn accumulate[A: Type@<0>](xs: List[A], f: A -> Nat) -> Nat {
    match xs {
        List.Empty {} => finite.zero,
        List.Item { value: let x, rest: let tail } => accumulate(tail, f) + f(x)
    }
}

fn accumulate_sum[A: Type@<0>](xs: List[A], f: A -> Nat) -> (finite.sum(xs, f) ~= accumulate(xs, f)) {
    List.induct[A](ys => finite.sum(ys, f) ~= accumulate(ys, f), refl(finite.zero),
        (x, _, ih) => Id.map(n => n + f(x), ih), xs)
}

fn squared[A: Type@<0>, B: Type@<0>](matrix: (A, B) -> Int, j: B) -> A -> Nat {
    i => integer.square(matrix(i, j))
}

## Sums the squares in column `j` over the listed rows, counting repeated rows each time.
pub fn column_sq[A: Type@<0>, B: Type@<0>](rows: List[A], matrix: (A, B) -> Int, j: B) -> Nat {
    accumulate(rows, squared(matrix, j))
}

fn weights[A: Type@<0>, B: Type@<0>](rows: List[A], matrix: (A, B) -> Int) -> B -> Nat {
    j => column_sq(rows, matrix, j)
}

## Returns the sum of squared entries, not its square root. Row and column types may differ.
## Repeated indices count once per occurrence.
pub fn frobenius_sq[A: Type@<0>, B: Type@<0>](rows: List[A], cols: List[B], matrix: (A, B) -> Int) -> Nat {
    accumulate(cols, weights(rows, matrix))
}

## Expresses a column's sum of squares as a `finite.sum` over its row indices.
pub fn column_formula[A: Type@<0>, B: Type@<0>](rows: List[A], matrix: (A, B) -> Int, j: B) -> (
    column_sq(rows, matrix, j) ~= finite.sum(rows, i => integer.square(matrix(i, j)))
) {
    Id.reverse(accumulate_sum(rows, squared(matrix, j)))
}

## Expresses the squared Frobenius norm as the sum of the column sums of squares.
pub fn frobenius_formula[A: Type@<0>, B: Type@<0>](rows: List[A], cols: List[B], matrix: (A, B) -> Int) -> (
    frobenius_sq(rows, cols, matrix) ~= finite.sum(cols, j => column_sq(rows, matrix, j))
) {
    Id.reverse(accumulate_sum(cols, weights(rows, matrix)))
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
