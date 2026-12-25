import finite;
import blocks;
import cuts;

# 06 · 从单位块读回原来的行系数。行用标签编号，列可以比标签多。
pub type Window {
    pub field keys: blocks.Symbols;
    pub field Col: Type@<0>;
    pub field entry: (keys.A, Col) -> Bool;
    pub field pick: keys.A -> Col;
    pub field identity: (i: keys.A, j: keys.A) -> (entry(i, pick(j)) ~= keys.same(i, j));
}

pub fn product_rows(t: blocks.Block) -> Window {
    Window {
        keys: t.key,
        Col: t.Col,
        entry: (i, c) => t.entry(t.row(i), c),
        pick: t.col,
        identity: (i, j) => blocks.identity(t, i, j)
    }
}

fn select(
    s: cuts.Alphabet, t: cuts.Tensor[s], c: cuts.Cut, pick: cuts.Index[s] -> cuts.Column[s],
    block: cuts.identity_block(s, t, c, pick)
) -> Window {
    Window {
        keys: blocks.Symbols {
            A: cuts.Index[s],
            same: (i, j) => cuts.delta(s, i, j),
            diagonal: i => cuts.self_equal(s, i),
            reflects: (i, j) => cuts.identified(s, i, j)
        },
        Col: cuts.Column[s],
        entry: (i, col) => cuts.flatten(s, t, c, i, col),
        pick: pick,
        identity: block
    }
}

fn shared(s: cuts.Alphabet, c: cuts.Cut) -> Window {
    select(s, cuts.diagonal(s), c, i => cuts.twins(s, i), cuts.diagonal_block(s, c))
}

fn wires(s: cuts.Alphabet, c: cuts.Cut) -> Window {
    select(s, cuts.three_wires(s), c, i => cuts.probe(s, i), cuts.wire_block(s, c))
}

# 0/1 表无需一般乘法：遇到 1 累加，遇到 0 跳过。只用到一条加法定律。
pub type Scalars {
    pub field K: Type@<0>;
    pub field zero: K;
    pub field add: (K, K) -> K;
    pub field right_zero: (x: K) -> (add(x, zero) ~= x);
}

static none = Nat.Zero {};
fn next(n: Nat) -> Nat { Nat.Succ { previous: n } }
static once = next(none);

pub fn frequency(s: Window, rows: List[s.keys.A], j: s.keys.A) -> Nat {
    finite.count(rows, i => s.keys.same(i, j))
}

fn copies(k: Scalars, n: Nat, x: k.K) -> k.K {
    Nat.induct(_ => k.K, k.zero, (_, tail) => k.add(x, tail), n)
}

pub fn linear_combination(
    s: Window, k: Scalars,
    rows: List[s.keys.A], weight: s.keys.A -> k.K, col: s.Col
) -> k.K {
    List.induct[s.keys.A](_ => k.K, k.zero, (i, _, rest) =>
        if s.entry(i, col) { k.add(weight(i), rest) } else { rest }, rows)
}

fn count_step(
    s: Window, k: Scalars, weight: s.keys.A -> k.K, i: s.keys.A, j: s.keys.A,
    n: Nat, lit: Bool, known: s.keys.same(i, j) ~= lit
) -> (
    (if lit { k.add(weight(i), copies(k, n, weight(j))) } else { copies(k, n, weight(j)) }) ~=
        copies(k, if lit { next(n) } else { n }, weight(j))
) {
    match lit {
        Bool.False {} => refl(copies(k, n, weight(j))),
        Bool.True {} => {
            let same = s.keys.reflects(i, j)(known);
            Id.map(x => k.add(weight(x), copies(k, n, weight(j))), same)
        }
    }
}

infixr:30 ">>" = Id.compose;

# 允许暂时漏掉或重复枚举行。更强的命题才能用在递归的尾列表上。
fn read_count(
    s: Window, k: Scalars,
    rows: List[s.keys.A], weight: s.keys.A -> k.K, j: s.keys.A
) -> (
    linear_combination(s, k, rows, weight, s.pick(j)) ~= copies(k, frequency(s, rows, j), weight(j))
) {
    let value = (xs: List[s.keys.A]) => linear_combination(s, k, xs, weight, s.pick(j));
    List.induct[s.keys.A](
        xs => value(xs) ~= copies(k, frequency(s, xs, j), weight(j)),
        refl(k.zero),
        (i, tail, ih) => {
            let n = frequency(s, tail, j);
            let lit = s.keys.same(i, j);
            let update = (b: Bool) => if b { k.add(weight(i), value(tail)) } else { value(tail) };
            let rewrite = Id.map(update, s.identity(i, j));
            let rest = Id.map(x => if lit { k.add(weight(i), x) } else { x }, ih);
            rewrite >> rest >> count_step(s, k, weight, i, j, n, lit, refl(lit))
        }, rows)
}

# 同一个恢复式同时适用于乘积里的代表行，以及 Y、U 的每种展平。
pub fn read_back(
    s: Window, k: Scalars,
    rows: List[s.keys.A], complete: (i: s.keys.A) -> (frequency(s, rows, i) ~= once),
    weight: s.keys.A -> k.K, j: s.keys.A
) -> (linear_combination(s, k, rows, weight, s.pick(j)) ~= weight(j)) {
    let count = read_count(s, k, rows, weight, j);
    let unique = Id.map(n => copies(k, n, weight(j)), complete(j));
    count >> unique >> k.right_zero(weight(j))
}

# 若行的线性组合处处为零，看第 s.pick(j) 列就知道第 j 个系数为零。
pub fn independent(
    s: Window, k: Scalars,
    rows: List[s.keys.A], complete: (i: s.keys.A) -> (frequency(s, rows, i) ~= once),
    weight: s.keys.A -> k.K,
    vanishes: (col: s.Col) -> (linear_combination(s, k, rows, weight, col) ~= k.zero),
    j: s.keys.A
) -> (weight(j) ~= k.zero) {
    Id.reverse(read_back(s, k, rows, complete, weight, j)) >> vanishes(s.pick(j))
}

pub static numbers = Scalars { K: Nat, zero: none, add: Nat.plus, right_zero: n => refl(n) };
static three = cuts.three;
static star = cuts.star(three);
static a = cuts.tag(three, false);
static b = cuts.tag(three, true);
static all: List[cuts.Index[three]] = [star, a, b];

fn weight(i: cuts.Index[three]) -> Nat {
    match i {
        cuts.Index.Star {} => once,
        cuts.Index.Tag { value: let p } => if p { next(next(once)) } else { next(once) }
    }
}

fn complete_tag(
    c: cuts.Cut, p: Bool
) -> (frequency(wires(three, c), all, cuts.tag(three, p)) ~= once) {
    match p { Bool.False {} => refl(once), Bool.True {} => refl(once) }
}

fn complete_three(c: cuts.Cut, i: cuts.Index[three]) -> (frequency(wires(three, c), all, i) ~= once) {
    match i {
        cuts.Index.Star {} => refl(once),
        cuts.Index.Tag { value: let p } => complete_tag(c, p)
    }
}

fn recover(c: cuts.Cut, rows: List[cuts.Index[three]], i: cuts.Index[three]) -> Nat {
    let t = wires(three, c);
    linear_combination(t, numbers, rows, weight, t.pick(i))
}

fn recover_three(c: cuts.Cut, i: cuts.Index[three]) -> (recover(c, all, i) ~= weight(i)) {
    read_back(wires(three, c), numbers, all, j => complete_three(c, j), weight, i)
}

fn test_all_three_cuts() -> Bool {
    List.every[cuts.Index[three]](all, i =>
        if (recover(cuts.Cut.X {}, all, i) == weight(i), recover(cuts.Cut.Y {}, all, i) == weight(i)) {
            recover(cuts.Cut.Z {}, all, i) == weight(i)
        } else { false })
}

static repeated: List[cuts.Index[three]] = [star, a, a];

fn test_diagonal() -> Bool {
    let t = shared(three, cuts.Cut.Y {});
    linear_combination(t, numbers, all, weight, t.pick(b)) == weight(b)
}

fn test_product_rows() -> Bool {
    let t = product_rows(blocks.product(blocks.internal(false, false), blocks.across(blocks.bit)));
    let i = finite.pair((), false);
    let j = finite.pair((), true);
    let coeff = (k: finite.Pair[Unit, Bool]) => if k.snd { next(once) } else { once };
    linear_combination(t, numbers, [i, j], coeff, t.pick(j)) == next(once)
}

fn test_repeated_row() -> Bool { Int.of_nat(recover(cuts.Cut.X {}, repeated, a)) == 4 }
fn test_missing_row() -> Bool { recover(cuts.Cut.X {}, repeated, b) == none }

fn show(rows: List[cuts.Index[three]]) -> (: Int, : Int, : Int) {
    let entry = (i: cuts.Index[three]) => Int.of_nat(recover(cuts.Cut.X {}, rows, i));
    (entry(star), entry(a), entry(b))
}
static main = (show(all), show(repeated));
