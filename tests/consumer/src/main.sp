import finite;
import halving;
import integer;
import matrix;
import measure;
import selection;
import vector;

fn entry(_: Unit, j: Bool) -> Int { if j { -3 } else { 2 } }

fn row_bound() -> measure.at_most(
    finite.size(finite.bits.rows),
    matrix.zero_columns(finite.unit.rows, finite.bits.rows, entry) +
        matrix.frobenius_sq(finite.unit.rows, finite.bits.rows, entry)
) {
    matrix.column_bound(finite.unit.rows, finite.bits.rows, entry)
}

static last = finite.Embedding[Unit, Bool] {
    at: _ => true,
    test: (_, j) => j,
    hit: _ => refl(true),
    only: (_, _) => h => h,
    injective: (x, y) => _ => match x { Unit {} => match y { Unit {} => refl(()) } }
};

fn selected_bound() -> measure.at_most(
    matrix.frobenius_sq(finite.unit.rows, finite.unit.rows, (i, k) => entry(i, last.at(k))),
    matrix.frobenius_sq(finite.unit.rows, finite.bits.rows, entry)
) {
    matrix.restrict_cols(finite.unit.rows, finite.unit, finite.bits, last, entry)
}

fn test_selected_column() -> Bool {
    let sub = (i: Unit, k: Unit) => entry(i, last.at(k));
    Int.of_nat(matrix.frobenius_sq(finite.unit.rows, finite.unit.rows, sub)) == 9
}

fn row(j: Bool) -> Int { entry((), j) }

fn test_row_norm() -> Bool {
    let norm = matrix.frobenius_sq(finite.unit.rows, finite.bits.rows, entry);
    if Int.of_nat(norm) == 13 { vector.dot(finite.bits.rows, row, row) == 13 } else { false }
}

fn test_low_bit() -> Bool {
    let odd = (j: Bool) => integer.odd(row(j));
    let value = selection.mix(finite.bits.rows, vector.binary, odd, odd);
    if value { integer.odd(vector.dot(finite.bits.rows, row, row)) } else { false }
}

fn test_halved_dot() -> Bool {
    let twice = (j: Bool) => halving.shift(row(j));
    halving.half(vector.dot(finite.bits.rows, row, twice)) == 13
}

fn main() -> Bool {
    if (test_row_norm(), test_low_bit()) { test_halved_dot() } else { false }
}
