import equality;
import finite;
import fold;
import monoid;
import ring;
import semimodule;
import semiring;

fn sum_rows[A: Type@<0>, B: Type@<0>](xs: List[A], ys: List[B], f: (A, B) -> Nat) -> Nat {
    finite.sum(xs, x => finite.sum(ys, y => f(x, y)))
}

fn product_rows[A: Type@<0>, B: Type@<0>, M: Type@<0>](m: monoid.Monoid[M], xs: List[A], ys: List[B], f: (A, B) -> M) -> M {
    fold.product(m, xs, x => fold.product(m, ys, y => f(x, y)))
}

fn combine_rows[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], xs: List[I], a: I -> R, b: (I, I) -> R, v: I -> m.V
) -> m.V {
    semimodule.combine(m, xs, a, i => semimodule.combine(m, xs, j => b(i, j), v))
}

fn grid[A: Type@<0>, B: Type@<0>](xs: List[A], ys: List[B]) -> List[List[finite.Pair[A, B]]] {
    finite.image(xs, x => finite.image(ys, y => finite.pair(x, y)))
}

fn single_hit_rows[A: Type@<0>, B: Type@<0>](xs: List[A], ys: List[B], p: (A, B) -> Bool) -> Nat {
    finite.count(xs, x => finite.count(ys, y => p(x, y)) == finite.one)
}

pub fn test_repeated_rows() -> Bool {
    let xs = [false, true, false];
    let ys = [true, false, true];
    let diagonal = equality.bits.same;
    let hits = sum_rows(xs, ys, (i, j) => if diagonal(i, j) { finite.one } else { finite.zero });
    if Int.of_nat(hits) == 4 { Int.of_nat(single_hit_rows(xs, ys, diagonal)) == 2 } else { false }
}

pub fn test_row_order() -> Bool {
    let xs = finite.bits.rows;
    let ys = [true, false];
    let cells = grid(xs, ys);
    let rows = equality.lists(equality.lists(equality.product(equality.bits, equality.bits)));
    let word = product_rows(monoid.lists[Bool](), xs, ys, (i, j) => [i, j]);
    if rows.same(cells, [[finite.pair(false, true), finite.pair(false, false)],
        [finite.pair(true, true), finite.pair(true, false)]]) {
            equality.lists(equality.bits).same(word, [false, true, false, false, true, true, true, false])
        } else { false }
}

pub fn test_combination_of_combinations() -> Bool {
    let a = (i: Bool) => if i { -1 } else { 2 };
    let b = (i: Bool, j: Bool) => if i { if j { 4 } else { -2 } } else { if j { 3 } else { 1 } };
    let v = (j: Bool) => if j { 5 } else { -1 };
    combine_rows(semimodule.regular(ring.integers.base), finite.bits.rows, a, b, v) == 6
}
