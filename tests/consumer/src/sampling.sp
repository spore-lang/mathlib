import equality;
import finite;
import integer;
import matmul;
import measure;
import ring;
import skeleton;

# A matrix with two representative rows. A row label can be any integer.
# Two columns distinguish the representatives, the other columns are arbitrary.
static s = ring.integers.base;
fn row(i: Bool) -> Int { if i { 1 } else { 0 } }
fn col(j: Bool) -> finite.Pair[Bool, Bool] { finite.pair(false, j) }
fn key(x: Int) -> Bool { x == 1 }

fn key_row(i: Bool) -> (key(row(i)) ~= i) {
    match i { Bool.True {} => refl(true), Bool.False {} => refl(false) }
}

fn table(extra: (Bool, Bool) -> Int) -> (Int, finite.Pair[Bool, Bool]) -> Int {
    (x, y) => if y.fst { extra(key(x), y.snd) } else { matmul.identity(s, equality.bits)(key(x), y.snd) }
}

fn block(extra: (Bool, Bool) -> Int, i: Bool, j: Bool) -> (
    table(extra)(row(i), col(j)) ~= matmul.identity(s, equality.bits)(i, j)
) {
    Id.map(k => matmul.identity(s, equality.bits)(k, j), key_row(i))
}

fn reconstructed(extra: (Bool, Bool) -> Int) -> (Int, finite.Pair[Bool, Bool]) -> Int {
    let a = table(extra);
    matmul.mul[Int, Bool, finite.Pair[Bool, Bool], Int](s, finite.bits.rows,
        (x, j) => a(x, col(j)), (i, y) => a(row(i), y))
}

fn exact(extra: (Bool, Bool) -> Int, x: Int, y: finite.Pair[Bool, Bool]) -> (
    reconstructed(extra)(x, y) ~= table(extra)(x, y)
) {
    let a = table(extra);
    let b = (i: Bool, v: finite.Pair[Bool, Bool]) => a(row(i), v);
    skeleton.reconstruct(s, equality.bits, finite.bits, a, row, col, (i, j) => block(extra, i, j), x,
        i => matmul.identity(s, equality.bits)(key(x), i),
        v => Id.compose(matmul.identity_mul(s, equality.bits, finite.bits, b, key(x), v),
            Id.map(i => if v.fst { extra(i, v.snd) } else { matmul.identity(s, equality.bits)(i, v.snd) }, key_row(key(x)))), y)
}

fn shortest[J: Type@<0>](
    extra: (Bool, Bool) -> Int, ys: List[J], left: (Int, J) -> Int, right: (J, finite.Pair[Bool, Bool]) -> Int,
    same: (x: Int, y: finite.Pair[Bool, Bool]) -> (matmul.mul(s, ys, left, right)(x, y) ~= table(extra)(x, y))
) -> measure.at_most(finite.next(finite.one), finite.size(ys)) {
    skeleton.factor_bound(ring.integers, ring.int_comm, integer.one_ne_zero, equality.bits, finite.bits,
        table(extra), row, col, (i, j) => block(extra, i, j), ys, left, right, same)
}

pub fn test_reconstruction() -> Bool {
    let a = reconstructed((i, j) => if i { if j { 17 } else { 3 } } else { -4 });
    if a(19, finite.pair(true, true)) == -4 {
        if a(1, finite.pair(true, false)) == 3 { a(1, col(true)) == 1 } else { false }
    } else { false }
}
