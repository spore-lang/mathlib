import finite;
import words;
import network;
import linear;

# 第二卷 · 不要把“每行恰好一次”留给使用者。
pub fn all_words(n: Nat) -> finite.Enumeration[words.Word(n)] {
    Nat.induct(m => finite.Enumeration[words.Word(m)], finite.unit,
        (_, prev) => finite.product(prev, finite.bits), n)
}

pub fn labels[n: Nat](b: words.Sized[n]) -> finite.Enumeration[b.table.key.A] {
    finite.pull(b.code, all_words(n))
}

fn complete(
    s: linear.Window, e: finite.Enumeration[s.keys.A], j: s.keys.A
) -> (linear.frequency(s, e.rows, j) ~= finite.one) {
    e.once(j, i => s.keys.same(i, j), s.keys.diagonal(j), i => s.keys.reflects(i, j))
}

pub fn recover[n: Nat](
    b: words.Sized[n], k: linear.Scalars, weight: b.table.key.A -> k.K, j: b.table.key.A
) -> (
    linear.linear_combination(linear.product_rows(b.table), k, labels(b).rows, weight, b.table.col(j)) ~=
        weight(j)
) {
    linear.read_back(linear.product_rows(b.table), k, labels(b).rows,
        i => complete(linear.product_rows(b.table), labels(b), i), weight, j)
}

pub fn independent[n: Nat](
    b: words.Sized[n], k: linear.Scalars, weight: b.table.key.A -> k.K,
    vanishes: (c: b.table.Col) ->
        (linear.linear_combination(linear.product_rows(b.table), k, labels(b).rows, weight, c) ~= k.zero),
    j: b.table.key.A
) -> (weight(j) ~= k.zero) {
    linear.independent(linear.product_rows(b.table), k, labels(b).rows,
        i => complete(linear.product_rows(b.table), labels(b), i), weight, vanishes, j)
}

# 例子沿用第一卷的网络：X、Y、Z 的切口容量分别为 3、3、2 位。
static sample = words.build(network.mixed, network.at_z);
static two_bits = all_words(network.two);
fn weight(w: words.Word(network.two)) -> Nat {
    let hi = if w.fst.snd { network.two } else { network.zero };
    if w.snd { network.next(hi) } else { hi }
}

fn read(w: words.Word(network.two)) -> Nat {
    let key = sample.code.open(w);
    linear.linear_combination(linear.product_rows(sample.table), linear.numbers, labels(sample).rows,
        i => weight(sample.code.pack(i)), sample.table.col(key))
}

fn test_all_columns() -> Bool {
    if List.length(two_bits.rows) == 4 {
        List.every(two_bits.rows, w => read(w) == weight(w))
    } else { false }
}
fn test_zero_bits() -> Bool { List.length(all_words(network.zero).rows) == 1 }
fn test_empty_product() -> Bool {
    List.length(finite.product(finite.bits, finite.empty).rows) == 0
}

fn size(side: network.Point -> Bool) -> Int {
    List.length(labels(words.build(network.mixed, side)).rows)
}

fn entry(a: Bool, b: Bool) -> Int {
    Int.of_nat(read(finite.pair(finite.pair((), a), b)))
}

static main = (
    (size(network.at_x), size(network.at_y), size(network.at_z)),
    (entry(false, false), entry(false, true), entry(true, false), entry(true, true))
);
