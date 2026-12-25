import finite;
import blocks;
import network;

# 03 · 把“共有 r 个跨线标签”加强成可运行的无损编解码。
# 空字只有一种。多一个比特，就在末尾添一个 Bool。
pub fn Word(n: Nat) -> Type@<0> {
    Nat.induct(_ => Type@<0>, Unit, (_, earlier) => finite.Pair[earlier, Bool], n)
}

fn extend(
    a: Nat, m: Nat, prev: finite.Iso[finite.Pair[Word(a), Word(m)], Word(a + m)]
) -> finite.Iso[finite.Pair[Word(a), Word(network.next(m))], Word(a + network.next(m))] {
    finite.Iso[finite.Pair[Word(a), Word(network.next(m))], Word(a + network.next(m))] {
        pack: uv => finite.pair(prev.pack(finite.pair(uv.fst, uv.snd.fst)), uv.snd.snd),
        open: w => {
            let parts = prev.open(w.fst);
            finite.pair(parts.fst, finite.pair(parts.snd, w.snd))
        },
        restore: uv => Id.map(
            (p: finite.Pair[Word(a), Word(m)]) => finite.pair(p.fst, finite.pair(p.snd, uv.snd.snd)),
            prev.restore(finite.pair(uv.fst, uv.snd.fst))),
        total: w => Id.map(x => finite.pair(x, w.snd), prev.total(w.fst))
    }
}

fn append(a: Nat, b: Nat) -> finite.Iso[finite.Pair[Word(a), Word(b)], Word(a + b)] {
    Nat.induct(
        m => finite.Iso[finite.Pair[Word(a), Word(m)], Word(a + m)],
        finite.Iso[finite.Pair[Word(a), Unit], Word(a)] {
            pack: uv => uv.fst,
            open: u => finite.pair(u, ()),
            restore: uv => finite.pair_equal(finite.pair(uv.fst, ()), uv,
                refl(uv.fst), blocks.unit_equal((), uv.snd)),
            total: u => refl(u)
        },
        (m, prev) => extend(a, m, prev), b)
}

infixr:30 ">>" = Id.compose;

pub type Sized[n: Nat] {
    pub field table: blocks.Block;
    pub field code: finite.Iso[table.key.A, Word(n)];
}

fn combine[A: Type@<0>, B: Type@<0>, m: Nat, n: Nat](
    l: finite.Iso[A, Word(m)], r: finite.Iso[B, Word(n)]
) -> finite.Iso[finite.Pair[A, B], Word(m + n)] {
    let join = append(m, n);
    let encode = (p: finite.Pair[A, B]) => finite.pair(l.pack(p.fst), r.pack(p.snd));
    let decode = (p: finite.Pair[Word(m), Word(n)]) => finite.pair(l.open(p.fst), r.open(p.snd));
    finite.Iso[finite.Pair[A, B], Word(m + n)] {
        pack: p => join.pack(encode(p)),
        open: w => decode(join.open(w)),
        restore: p => Id.map(decode, join.restore(encode(p))) >>
            finite.pair_equal(decode(encode(p)), p, l.restore(p.fst), r.restore(p.snd)),
        total: w => {
            let p = join.open(w);
            let same = finite.pair_equal(encode(decode(p)), p, l.total(p.fst), r.total(p.snd));
            Id.map(join.pack, same) >> join.total(w)
        }
    }
}

fn multiply[m: Nat, n: Nat](l: Sized[m], r: Sized[n]) -> Sized[m + n] {
    Sized[m + n] {
        table: blocks.product(l.table, r.table),
        code: combine[l.table.key.A, r.table.key.A, m, n](l.code, r.code)
    }
}

fn local[R: Type@<0>, C: Type@<0>](r: R, c: C) -> Sized[network.zero] {
    Sized[network.zero] {
        table: blocks.internal(r, c),
        code: finite.Iso[Unit, Unit] { pack: x => x, open: x => x, restore: x => refl(x), total: x => refl(x) }
    }
}

static bit = Sized[network.one] {
    table: blocks.across(blocks.bit),
    code: finite.Iso[Bool, Word(network.one)] {
        pack: x => finite.pair((), x),
        open: p => p.snd,
        restore: x => refl(x),
        total: p => finite.pair_equal(finite.pair((), p.snd), p, blocks.unit_equal((), p.fst), refl(p.snd))
    }
};

fn crossing(n: Nat) -> Sized[n] {
    Nat.induct(k => Sized[k], local((), ()), (_, prev) => multiply(prev, bit), n)
}

fn blank(n: Nat) -> Word(n) {
    Nat.induct(k => Word(k), (), (_, earlier) => finite.pair(earlier, false), n)
}

# 内部下标仍占行或列，只是不占跨线标签。没有在这里删除重复行。
fn factor(n: Nat, crosses: Bool, left: Bool) -> Sized[if crosses { n } else { network.zero }] {
    match crosses {
        Bool.True {} => crossing(n),
        Bool.False {} => if left { local(blank(n), ()) } else { local((), blank(n)) }
    }
}

pub fn build[V: Type@<0>](
    net: List[network.Share[V]], side: V -> Bool
) -> Sized[network.capacity(net, side)] {
    List.induct[network.Share[V]](
        xs => Sized[network.capacity(xs, side)],
        local((), ()),
        (s, tail, previous) => {
            let part = factor(s.bits, network.crosses(s, side), side(s.anchor));
            multiply[network.toll(s, side), network.capacity(tail, side)](part, previous)
        }, net)
}

# 任何给定的 n 位字，先解码，再用标签定位到一行、一列，那里一定读到 1。
fn hit[n: Nat](
    b: Sized[n], w: Word(n)
) -> (b.table.entry(b.table.row(b.code.open(w)), b.table.col(b.code.open(w))) ~= true) {
    let k = b.code.open(w);
    blocks.identity(b.table, k, k) >> b.table.key.diagonal(k)
}

fn decode_injective[n: Nat](b: Sized[n], u: Word(n), v: Word(n),
    same: b.code.open(u) ~= b.code.open(v)
) -> (u ~= v) {
    Id.reverse(b.code.total(u)) >> Id.map(b.code.pack, same) >> b.code.total(v)
}

fn only_if[n: Nat](b: Sized[n], u: Word(n), v: Word(n),
    lit: b.table.entry(b.table.row(b.code.open(u)), b.table.col(b.code.open(v))) ~= true
) -> (u ~= v) {
    let a = b.code.open(u);
    let c = b.code.open(v);
    let equal = Id.reverse(blocks.identity(b.table, a, c)) >> lit;
    decode_injective(b, u, v, b.table.key.reflects(a, c)(equal))
}

# 把 Z 单独切出：XY 的一位是内部的，XYZ 的两位应当留下四种标签。
static sample = build(network.mixed, network.at_z);
fn word(x: Bool, y: Bool) -> Word(network.two) { finite.pair(finite.pair((), x), y) }
fn cell(u: Word(network.two), v: Word(network.two)) -> Bool {
    let key = sample.code.open;
    sample.table.entry(sample.table.row(key(u)), sample.table.col(key(v)))
}

static a = word(false, false);
static b = word(false, true);
static c = word(true, false);
static d = word(true, true);

fn test_repack() -> Bool {
    let w = sample.code.pack(sample.code.open(b));
    if w.fst.snd { false } else { w.snd }
}
fn test_distinct_words() -> Bool { if cell(b, c) { false } else { true } }
fn test_last_word() -> Bool { cell(d, d) }

fn row(u: Word(network.two)) -> (: Int, : Int, : Int, : Int) {
    let entry = (v: Word(network.two)) => if cell(u, v) { 1 } else { 0 };
    (entry(a), entry(b), entry(c), entry(d))
}

static main = (row(a), row(b), row(c), row(d));
