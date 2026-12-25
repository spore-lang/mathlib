# 01 · 一个共享下标是一件东西，不是每对使用者之间各拉一根线。
# anchor 确保支撑非空。rest 中重复出现同一个点，不应重复收费。
pub type Share[V: Type@<0>] {
    pub field anchor: V;
    pub field rest: List[V];
    pub field bits: Nat;
}

fn opposite(x: Bool, y: Bool) -> Bool {
    if x { if y { false } else { true } } else { y }
}

pub fn crosses[V: Type@<0>](s: Share[V], side: V -> Bool) -> Bool {
    List.induct[V](_ => Bool, false,
        (p, _, found) => if opposite(side(s.anchor), side(p)) { true } else { found }, s.rest)
}

pub static zero = Nat.Zero {};
pub fn next(n: Nat) -> Nat { Nat.Succ { previous: n } }

pub fn toll[V: Type@<0>](s: Share[V], side: V -> Bool) -> Nat {
    if crosses(s, side) { s.bits } else { zero }
}

fn sum[A: Type@<0>](xs: List[A], value: A -> Nat) -> Nat {
    List.induct[A](_ => Nat, zero, (x, _, tail) => value(x) + tail, xs)
}

pub fn capacity[V: Type@<0>](net: List[Share[V]], side: V -> Bool) -> Nat {
    List.induct[Share[V]](_ => Nat, zero, (s, _, rest) => toll(s, side) + rest, net)
}

# 清单中每个切口计一次。重复切口代表整数权重。
pub fn cost[V: Type@<0>](net: List[Share[V]], cuts: List[V -> Bool]) -> Nat {
    List.induct[Share[V]](_ => Nat, zero, (s, _, rest) => sum(cuts, side => toll(s, side)) + rest, net)
}

# 改变切口方向不会改变费用。
fn flip(b: Bool) -> Bool { if b { false } else { true } }
fn complement(x: Bool, y: Bool) -> (opposite(flip(x), flip(y)) ~= opposite(x, y)) {
    match x {
        Bool.True {} => match y { Bool.True {} => refl(false), Bool.False {} => refl(true) },
        Bool.False {} => match y { Bool.True {} => refl(true), Bool.False {} => refl(false) }
    }
}

fn reverse_cut[V: Type@<0>](
    s: Share[V], side: V -> Bool
) -> (crosses(s, x => flip(side(x))) ~= crosses(s, side)) {
    let meet = (xs: List[V], cut: V -> Bool) =>
        crosses(Share[V] { anchor: s.anchor, rest: xs, bits: s.bits }, cut);
    List.induct[V](
        xs => meet(xs, p => flip(side(p))) ~= meet(xs, side),
        refl(false),
        (x, tail, ih) => Id.compose(
            Id.map(b => if b { true } else { meet(tail, p => flip(side(p))) },
                complement(side(s.anchor), side(x))),
            Id.map(found => if opposite(side(s.anchor), side(x)) { true } else { found }, ih)),
        s.rest)
}

# 加法换序的四个引理。
infixr:30 ">>" = Id.compose;

pub fn assoc(a: Nat, b: Nat, c: Nat) -> ((a + b) + c ~= a + (b + c)) {
    Nat.induct(k => (a + b) + k ~= a + (b + k), refl(a + b),
        (_, ih) => Id.map(next, ih), c)
}

pub fn zero_left(a: Nat) -> (zero + a ~= a) {
    Nat.induct(k => zero + k ~= k, refl(zero), (_, ih) => Id.map(next, ih), a)
}

pub fn next_left(a: Nat, b: Nat) -> (next(a) + b ~= next(a + b)) {
    Nat.induct(k => next(a) + k ~= next(a + k), refl(next(a)),
        (_, ih) => Id.map(next, ih), b)
}

pub fn swap(a: Nat, b: Nat) -> (a + b ~= b + a) {
    Nat.induct(k => a + k ~= k + a, Id.reverse(zero_left(a)),
        (k, ih) => Id.map(next, ih) >> Id.reverse(next_left(k, a)), b)
}

pub fn regroup(a: Nat, b: Nat, c: Nat, d: Nat) -> ((a + b) + (c + d) ~= (a + c) + (b + d)) {
    let middle = Id.reverse(assoc(b, c, d)) >> Id.map(x => x + d, swap(b, c)) >> assoc(c, b, d);
    assoc(a, b, c + d) >> Id.map(x => a + x, middle) >> Id.reverse(assoc(a, c, b + d))
}

fn empty_sum[A: Type@<0>](xs: List[A]) -> (sum(xs, _ => zero) ~= zero) {
    List.induct[A](ys => sum(ys, _ => zero) ~= zero, refl(zero),
        (_, tail, ih) => zero_left(sum(tail, _ => zero)) >> ih, xs)
}

fn sum_pair[A: Type@<0>](
    xs: List[A], f: A -> Nat, g: A -> Nat
) -> (sum(xs, f) + sum(xs, g) ~= sum(xs, x => f(x) + g(x))) {
    List.induct[A](ys => sum(ys, f) + sum(ys, g) ~= sum(ys, x => f(x) + g(x)),
        refl(zero),
        (x, tail, ih) => regroup(f(x), sum(tail, f), g(x), sum(tail, g)) >>
            Id.map(n => (f(x) + g(x)) + n, ih), xs)
}

fn same_sum[A: Type@<0>](
    xs: List[A], f: A -> Nat, g: A -> Nat, same: (x: A) -> (f(x) ~= g(x))
) -> (sum(xs, f) ~= sum(xs, g)) {
    List.induct[A](ys => sum(ys, f) ~= sum(ys, g), refl(zero),
        (x, tail, ih) => Id.map(n => n + sum(tail, f), same(x)) >>
            Id.map(n => g(x) + n, ih), xs)
}

# 行是共享下标，列是切口。按行算几何费用，按列算切口容量。
pub fn double_count[V: Type@<0>](
    net: List[Share[V]], cuts: List[V -> Bool]
) -> (cost(net, cuts) ~= sum(cuts, side => capacity(net, side))) {
    List.induct[Share[V]](
        ns => cost(ns, cuts) ~= sum(cuts, side => capacity(ns, side)),
        Id.reverse(empty_sum(cuts)),
        (s, tail, ih) => {
            let row = (side: V -> Bool) => toll(s, side);
            let rest = (side: V -> Bool) => capacity(tail, side);
            let joined = Id.map(n => sum(cuts, row) + n, ih) >> sum_pair(cuts, row, rest);
            let all = List[Share[V]].Item { value: s, rest: tail };
            let change = same_sum(cuts, side => row(side) + rest(side), side => capacity(all, side),
                side => refl(row(side) + rest(side)));
            joined >> change
        }, net)
}

# 独立共享相乘，对应把下标列表接起来。这里不是把张量的系数相加。
fn product_cost[V: Type@<0>](
    a: List[Share[V]], b: List[Share[V]], cuts: List[V -> Bool]
) -> (cost(List.append(a, b), cuts) ~= cost(a, cuts) + cost(b, cuts)) {
    List.induct[Share[V]](
        xs => cost(List.append(xs, b), cuts) ~= cost(xs, cuts) + cost(b, cuts),
        Id.reverse(zero_left(cost(b, cuts))),
        (s, tail, ih) => {
            let price = sum(cuts, side => toll(s, side));
            Id.map(n => price + n, ih) >> Id.reverse(assoc(price, cost(tail, cuts), cost(b, cuts)))
        }, a)
}

pub fn copies[V: Type@<0>](net: List[Share[V]], n: Nat) -> List[Share[V]] {
    Nat.induct(_ => List[Share[V]], List[Share[V]].Empty {},
        (_, earlier) => List.append(earlier, net), n)
}

fn power_cost[V: Type@<0>](
    net: List[Share[V]], cuts: List[V -> Bool], n: Nat
) -> (cost(copies(net, n), cuts) ~= cost(net, cuts) * n) {
    Nat.induct(k => cost(copies(net, k), cuts) ~= cost(net, cuts) * k, refl(zero),
        (k, ih) => product_cost(copies(net, k), net, cuts) >>
            Id.map(m => m + cost(net, cuts), ih), n)
}

# 若每一个切口都有余量，表中所有切口的余量之和就是两份账单的差。
fn cost_gap[V: Type@<0>](
    target: List[Share[V]], source: List[Share[V]], cuts: List[V -> Bool],
    spare: (V -> Bool) -> Nat,
    fits: (side: V -> Bool) -> (capacity(target, side) + spare(side) ~= capacity(source, side))
) -> (cost(target, cuts) + sum(cuts, spare) ~= cost(source, cuts)) {
    let need = (side: V -> Bool) => capacity(target, side);
    let have = (side: V -> Bool) => capacity(source, side);
    let start = Id.map(n => n + sum(cuts, spare), double_count(target, cuts));
    let combine = sum_pair(cuts, need, spare);
    let account = same_sum(cuts, side => need(side) + spare(side), have, fits);
    start >> combine >> account >> Id.reverse(double_count(source, cuts))
}

pub type Point {
    cases {
        case X;
        case Y;
        case Z;
    }
}
pub static x = Point.X {};
pub static y = Point.Y {};
pub static z = Point.Z {};
pub fn at_x(p: Point) -> Bool { match p { Point.X {} => true, _ => false } }
pub fn at_y(p: Point) -> Bool { match p { Point.Y {} => true, _ => false } }
pub fn at_z(p: Point) -> Bool { match p { Point.Z {} => true, _ => false } }
pub static triangle: List[Point -> Bool] = [at_x, at_y, at_z];

fn single(n: Nat) -> Share[Point] { Share[Point] { anchor: x, rest: [], bits: n } }
pub fn wire(n: Nat) -> Share[Point] { Share[Point] { anchor: x, rest: [y], bits: n } }
pub fn shared(n: Nat) -> Share[Point] { Share[Point] { anchor: x, rest: [y, z], bits: n } }

# 这三条等式不是定义权重，而是用三种切法把权重算出来。
fn point_cost(n: Nat) -> (cost[Point]([single(n)], triangle) ~= zero) { refl(zero) }
fn wire_cost(n: Nat) -> (cost[Point]([wire(n)], triangle) ~= n + n) { refl(n + n) }
fn shared_cost(n: Nat) -> (cost[Point]([shared(n)], triangle) ~= (n + n) + n) {
    Id.reverse(assoc(n, n, n))
}

pub static one = next(zero);
pub static two = next(one);
pub static mixed: List[Share[Point]] = [wire(one), shared(two), single(two)];

fn test_not_three_wires() -> Bool {
    capacity(mixed, at_z) == two
}
fn test_repeated_site() -> Bool {
    let repeated = Share[Point] { anchor: x, rest: [y, y, x], bits: one };
    cost[Point]([repeated], triangle) == two
}
# 三角形边长 XY=3、XZ=4、YZ=5。三类切口的计数是 2、4、6。
fn test_scalene() -> Bool {
    let cuts: List[Point -> Bool] = [
        at_x, at_x, at_y, at_y, at_y, at_y,
        at_z, at_z, at_z, at_z, at_z, at_z
    ];
    if Int.of_nat(cost[Point]([wire(one)], cuts)) == 6 {
        Int.of_nat(cost[Point]([shared(one)], cuts)) == 12
    } else { false }
}
fn test_empty_cut() -> Bool { capacity(mixed, _ => true) == zero }
fn test_three_copies() -> Bool {
    Int.of_nat(cost(copies(mixed, next(two)), triangle)) == 24
}

static main = (
    Int.of_nat(capacity(mixed, at_x)), Int.of_nat(capacity(mixed, at_y)),
    Int.of_nat(capacity(mixed, at_z)), Int.of_nat(cost(mixed, triangle))
);
