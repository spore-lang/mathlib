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
import integer_order;
import matrices;
import matrix;
import measure;
import monoid;
import nested;
import operators;
import products;
import reindex;
import sampling;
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
    let rows = finite.unit.rows;
    if Int.of_nat(matrix.frobenius_sq(rows, finite.unit.rows, sub)) == 9 {
        Int.of_nat(matrix.frobenius_sq(rows, [(), ()], sub)) == 18
    } else { false }
}

fn sum_by_column[A: Type@<0>, B: Type@<0>](xs: List[A], ys: List[B], f: finite.Pair[A, B] -> Nat) -> (
    finite.sum(finite.pairs(xs, ys), f) ~= finite.sum(ys, y => finite.sum(xs, x => f(finite.pair(x, y))))
) {
    Id.compose(measure.sum_pairs(xs, ys, f), measure.exchange(xs, ys, (x, y) => f(finite.pair(x, y))))
}

fn row(j: Bool) -> Int { entry((), j) }

fn test_row_norm() -> Bool {
    let norm = matrix.frobenius_sq(finite.unit.rows, finite.bits.rows, entry);
    if Int.of_nat(norm) == 13 { vector.dot(finite.bits.rows, row, row) == 13 } else { false }
}

fn indicator_entries(p: (Bool, Bool) -> Bool) -> (
    finite.image(finite.product(finite.bits, finite.bits).rows, k => matrix.indicator(p)(k.fst, k.snd)) ~=
        [integer.bit(p(false, false)), integer.bit(p(false, true)), integer.bit(p(true, false)), integer.bit(p(true, true))]
) {
    let a = matrix.indicator(p);
    refl([a(false, false), a(false, true), a(true, false), a(true, true)])
}

fn test_selected_square() -> Bool {
    let value = selection.mix(finite.bits.rows, selection.numbers, j => integer.square(row(j)), j => j);
    Int.of_nat(value) == 9
}

# 用整数奇偶性的两条定理构造减半所需的证据。
fn restore_negated_double(x: Int) -> (
    halving.shift(halving.half(Int.negate(x + x))) ~= Int.negate(x + x)
) {
    let twice = x + x;
    halving.restore(Int.negate(twice), Id.compose(integer.opposite(twice), integer.double(x)))
}

fn test_low_bit() -> Bool {
    let odd = (j: Bool) => integer.odd(row(j));
    let value = selection.mix(finite.bits.rows, vector.binary, odd, odd);
    if value { integer.odd(vector.dot(finite.bits.rows, row, row)) } else { false }
}

# 将点积的奇偶性证明传给另一条点积定理，检查证明回调也能跨包组合。
fn even_term(x: Int) -> (integer.odd(2 * x) ~= false) {
    let remove = Id.map(integer.odd, int_add.zero_right(2 * x));
    let parity = vector.parity(finite.unit.rows, _ => 2, _ => x);
    let even = Id.map(b => if b { integer.odd(x) } else { false }, integer.double(1));
    Id.compose(Id.reverse(remove), Id.compose(parity, even))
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

# 有序的三个整数可以跨过零。两段距离都非负，平方才保持次序。
fn squared_span(a: Int, b: Int, c: Int, ab: when (a <= b), bc: when (b <= c)) ->
    when ((b - a) * (b - a) <= (c - a) * (c - a)) {
    let nonnegative = integer_order.subtract_nonnegative(b, a, ab);
    let bound = integer_order.subtract_bound(b, c, a, a, bc, integer_order.reflexive(a));
    integer_order.square_bound(b - a, c - a, nonnegative, bound)
}

fn compare_squares(a: Int, b: Int, _: when (a <= b)) -> Bool { a <= b }

fn test_squared_span() -> Bool {
    compare_squares(9, 25, squared_span(-2, 1, 3, (), ()))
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

fn second_occurrence[I: Type@<0>](x: I) -> (
    fold.use_all((_: I) => Nat, fold.prove_all([x, x], _ => Nat, (_, h) => finite.size(h.before)),
        finite.later(x, finite.here(x, List[I].Empty {}))) ~= finite.one
) {
    refl(finite.one)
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
    # A list keeps later tests out of the dependent branches of earlier ones.
    let results = [
        sampling.test_reconstruction(),
        test_row_norm(), test_selected_column(), test_selected_square(), test_low_bit(), test_halved_dot(),
        test_parity_sum(), test_relabel(), test_squared_span(),
        nested.test_repeated_rows(), nested.test_row_order(), nested.test_combination_of_combinations(),
        algebra.test_signs(), algebra.test_casts(), operators.test_shear(), operators.test_from_columns(),
        operators.test_binary_plane(), matrices.test_composition_order(), matrices.test_basis_change(),
        matrices.test_cube_trace(), matrices.test_trace(), matrices.test_characteristic_two(),
        dimensions.test_binary_pivot(), dimensions.test_zero_divisor(), dimensions.test_annihilated(),
        generators.test_diagonal(), generators.test_two_expressions(), generators.test_projection(), generators.test_doubled(),
        generators.test_lifted_basis(), generators.test_two_preimages(), generators.test_restricted_basis(),
        generators.test_linear_lift(), generators.test_complementary_projections(),
        decompositions.test_two_splits(), decompositions.test_axis_basis(),
        generators.test_even_strip(), generators.test_image_split(), generators.test_split_basis(),
        generators.test_product_witnesses(), generators.test_even_kernel(), generators.test_kernel_witnesses(),
        products.test_two_planes(), decompositions.test_wedge()
    ];
    List.fold_right[Bool, Bool]((ok, rest) => if ok { rest } else { false }, true, results)
}
