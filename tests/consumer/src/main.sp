import algebra;
import decompositions;
import dimensions;
import equality;
import finite;
import fold;
import generators;
import halving;
import int_add;
import integer;
import matrices;
import matrix;
import measure;
import monoid;
import operators;
import reindex;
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

# 将点积的奇偶性证明传给另一条点积定理，检查证明回调也能跨包组合。
fn even_term(x: Int) -> (integer.odd(2 * x) ~= false) {
    let remove = Id.map(integer.odd, int_add.zero_right(2 * x));
    Id.compose(Id.reverse(remove), vector.parity(finite.unit.rows, _ => 2, _ => x))
}

fn halve_even_terms(v: Bool -> Int) -> (
    halving.shift(vector.dot(finite.bits.rows, row, j => halving.half(2 * v(j)))) ~=
        vector.dot(finite.bits.rows, row, j => 2 * v(j))
) {
    vector.halve(finite.bits.rows, row, j => 2 * v(j), j => even_term(v(j)))
}

fn test_halved_dot() -> Bool {
    let twice = (j: Bool) => halving.shift(row(j));
    halving.half(vector.dot(finite.bits.rows, row, twice)) == 13
}

static parity_sum = monoid.compose(integer.parity, fold.extend(int_add.addition, row));

fn parity_of_sum(xs: List[Bool]) -> (
    parity_sum.apply(xs) ~= fold.product(integer.xor_monoid, xs, j => integer.odd(row(j)))
) {
    fold.unique(j => integer.odd(row(j)), parity_sum,
        j => Id.map(integer.odd, fold.extend_single(int_add.addition, row, j)), xs)
}

fn test_parity_sum() -> Bool {
    if parity_sum.apply([true, true, false]) { false } else { parity_sum.apply([true, false]) }
}

fn flip(b: Bool) -> Bool { if b { false } else { true } }

fn flip_twice(b: Bool) -> (flip(flip(b)) ~= b) {
    Bool.induct(x => flip(flip(x)) ~= x, refl(false), refl(true), b)
}

static switch = finite.Iso[Bool, Bool] { pack: flip, open: flip, restore: flip_twice, total: flip_twice };
static backward = reindex.enumerate(equality.bits, [true, false], j =>
    match j { Bool.True {} => refl(finite.one), Bool.False {} => refl(finite.one) });

fn sum_order(weight: Bool -> Nat) -> (
    finite.sum(backward.rows, weight) ~= finite.sum(finite.bits.rows, weight)
) {
    reindex.sum(equality.bits, backward, finite.bits, weight)
}

fn dot_order(v: Bool -> Int) -> (
    vector.dot(backward.rows, row, v) ~= vector.dot(finite.bits.rows, row, v)
) {
    vector.dot_reindex(equality.bits, backward, finite.bits, row, v)
}

fn norm_order(m: (Unit, Bool) -> Int) -> (
    matrix.frobenius_sq(finite.unit.rows, finite.bits.rows, matrix.relabel(finite.identity[Unit](), switch, m)) ~=
        matrix.frobenius_sq(finite.unit.rows, finite.bits.rows, m)
) {
    matrix.reindex_sq(equality.unit, equality.bits, finite.identity[Unit](), switch,
        finite.unit, finite.bits, finite.unit, finite.bits, m)
}

fn reorder_repeats(v: Bool -> Int) -> (
    fold.product(int_add.addition, [true, false, true], v) ~= fold.product(int_add.addition, [true, true, false], v)
) {
    reindex.same_counts(int_add.addition, int_add.comm, equality.bits, finite.bits,
        [true, false, true], [true, true, false], v,
        j => match j { Bool.True {} => refl(finite.next(finite.one)), Bool.False {} => refl(finite.one) })
}

fn test_relabel() -> Bool {
    let flipped = matrix.relabel(finite.identity[Unit](), switch, entry);
    let v = (j: Bool) => if j { 5 } else { -4 };
    if (flipped((), false) == -3, flipped((), true) == 2, vector.dot(backward.rows, row, v) == -23) {
        Int.of_nat(matrix.frobenius_sq(finite.unit.rows, finite.bits.rows, flipped)) == 13
    } else { false }
}

fn main() -> Bool {
    # Nested conditions cause alpha.2 to normalize entire matrix computations during type checking.
    let results = [
        test_row_norm(), test_low_bit(), test_halved_dot(), test_parity_sum(), test_relabel(),
        algebra.test_signs(), algebra.test_casts(), operators.test_shear(), operators.test_from_columns(),
        operators.test_binary_plane(), matrices.test_composition_order(), matrices.test_basis_change(),
        matrices.test_cube_trace(), matrices.test_trace(), matrices.test_characteristic_two(),
        dimensions.test_binary_pivot(), dimensions.test_zero_divisor(), dimensions.test_annihilated(),
        generators.test_diagonal(), generators.test_two_expressions(), generators.test_projection(), generators.test_doubled(),
        generators.test_lifted_basis(), generators.test_two_preimages(), generators.test_restricted_basis(),
        generators.test_linear_lift(), generators.test_complementary_projections(),
        decompositions.test_two_splits(), decompositions.test_axis_basis(),
        generators.test_even_strip(), generators.test_image_split(), generators.test_split_basis()
    ];
    List.fold_right[Bool, Bool]((ok, rest) => if ok { rest } else { false }, true, results)
}
