import blocks;

# 05 · 三种切法，两个张量。同一行号，该去哪一列读出它的系数？
# 把论文里的 1 叫作 star，2..d 叫作 tag(a)。A 至少有一个元素。
pub type Alphabet {
    pub field A: Type@<0>;
    pub field first: A;
    pub field equal: (A, A) -> Bool;
    pub field diagonal: (i: A) -> (equal(i, i) ~= true);
    pub field flip: (i: A, j: A) -> (equal(i, j) ~= equal(j, i));
    pub field reflects: (i: A, j: A) -> (equal(i, j) ~= true) -> (i ~= j);
}

pub type Index[s: Alphabet] {
    cases {
        case Star;
        case Tag { pub field value: s.A; }
    }
}

pub fn star(s: Alphabet) -> Index[s] { Index[s].Star {} }
pub fn tag(s: Alphabet, i: s.A) -> Index[s] { Index[s].Tag { value: i } }

pub fn delta(s: Alphabet, i: Index[s], j: Index[s]) -> Bool {
    match (i, j) {
        (Index.Star {}, Index.Star {}) => true,
        (Index.Tag { value: let a }, Index.Tag { value: let b }) => s.equal(a, b),
        _ => false
    }
}

pub static Tensor: [s: Alphabet] -> Type@<0> = [s] => (Index[s], Index[s], Index[s]) -> Bool;

fn both(p: Bool, q: Bool) -> Bool { if p { q } else { false } }

pub fn diagonal(s: Alphabet) -> Tensor[s] {
    (x, y, z) => both(delta(s, x, y), delta(s, y, z))
}

# U 的三个加项的支撑不相交：恰好有一个 star，另两个位置共享非星号标签。
pub fn three_wires(s: Alphabet) -> Tensor[s] {
    (x, y, z) => match (x, y, z) {
        (Index.Star {}, Index.Tag { value: let a }, Index.Tag { value: let b }) => s.equal(a, b),
        (Index.Tag { value: let a }, Index.Star {}, Index.Tag { value: let b }) => s.equal(a, b),
        (Index.Tag { value: let a }, Index.Tag { value: let b }, Index.Star {}) => s.equal(a, b),
        _ => false
    }
}

pub type Column[s: Alphabet] {
    pub field left: Index[s];
    pub field right: Index[s];
}

pub type Cut {
    cases {
        case X;
        case Y;
        case Z;
    }
}

pub fn flatten(s: Alphabet, t: Tensor[s], cut: Cut, row: Index[s], col: Column[s]) -> Bool {
    match cut {
        Cut.X {} => t(row, col.left, col.right),
        Cut.Y {} => t(col.left, row, col.right),
        Cut.Z {} => t(col.left, col.right, row)
    }
}

# 星号行去 (first, first) 列读。普通行 j 去 (star, j) 列读。
pub fn probe(s: Alphabet, j: Index[s]) -> Column[s] {
    match j {
        Index.Star {} => Column[s] { left: tag(s, s.first), right: tag(s, s.first) },
        Index.Tag { value: let a } => Column[s] { left: star(s), right: tag(s, a) }
    }
}

# P(i,j) 由四格真值表给出：星/星、星/普通、普通/星、普通/普通。
fn by_pair(s: Alphabet, P: (Index[s], Index[s]) -> Type,
    ss: P(star(s), star(s)),
    st: (b: s.A) -> P(star(s), tag(s, b)),
    ts: (a: s.A) -> P(tag(s, a), star(s)),
    tt: (a: s.A, b: s.A) -> P(tag(s, a), tag(s, b)),
    i: Index[s], j: Index[s]
) -> P(i, j) {
    match i {
        Index.Star {} => match j {
            Index.Star {} => ss,
            Index.Tag { value: let b } => st(b)
        },
        Index.Tag { value: let a } => match j {
            Index.Star {} => ts(a),
            Index.Tag { value: let b } => tt(a, b)
        }
    }
}

pub fn identity_block(s: Alphabet, t: Tensor[s], c: Cut, pick: Index[s] -> Column[s]) -> Type {
    (i: Index[s], j: Index[s]) -> (flatten(s, t, c, i, pick(j)) ~= delta(s, i, j))
}

pub fn wire_block(s: Alphabet, c: Cut) -> identity_block(s, three_wires(s), c, j => probe(s, j)) {
    let entry = (k: Cut, i: Index[s], j: Index[s]) =>
        flatten(s, three_wires(s), k, i, probe(s, j)) ~= delta(s, i, j);
    match c {
        Cut.X {} => (i, j) => by_pair(s, (x, y) => entry(Cut.X {}, x, y), s.diagonal(s.first),
            _ => refl(false), _ => refl(false), (a, b) => refl(s.equal(a, b)), i, j),
        Cut.Y {} => (i, j) => by_pair(s, (x, y) => entry(Cut.Y {}, x, y), s.diagonal(s.first),
            _ => refl(false), _ => refl(false), (a, b) => refl(s.equal(a, b)), i, j),
        Cut.Z {} => (i, j) => by_pair(s, (x, y) => entry(Cut.Z {}, x, y), s.diagonal(s.first),
            _ => refl(false), _ => refl(false), (a, b) => s.flip(b, a), i, j)
    }
}

pub fn self_equal(s: Alphabet, i: Index[s]) -> (delta(s, i, i) ~= true) {
    match i {
        Index.Star {} => refl(true),
        Index.Tag { value: let a } => s.diagonal(a)
    }
}

fn exchange(s: Alphabet, i: Index[s], j: Index[s]) -> (delta(s, j, i) ~= delta(s, i, j)) {
    by_pair(s, (x, y) => delta(s, y, x) ~= delta(s, x, y),
        refl(true), _ => refl(false), _ => refl(false), (a, b) => s.flip(b, a), i, j)
}

fn keep(p: Bool) -> (both(p, true) ~= p) {
    match p { Bool.True {} => refl(true), Bool.False {} => refl(false) }
}
fn repeat(p: Bool) -> (both(p, p) ~= p) {
    match p { Bool.True {} => refl(true), Bool.False {} => refl(false) }
}

pub fn twins(s: Alphabet, j: Index[s]) -> Column[s] {
    Column[s] { left: j, right: j }
}

# 对角张量挑 (j, j) 列。三种切法分别得到 (i,j,j)、(j,i,j)、(j,j,i)。
pub fn diagonal_block(s: Alphabet, c: Cut) -> identity_block(s, diagonal(s), c, j => twins(s, j)) {
    match c {
        Cut.X {} => (i, j) => Id.compose(
            Id.map(b => both(delta(s, i, j), b), self_equal(s, j)),
            keep(delta(s, i, j))),
        Cut.Y {} => (i, j) => Id.compose(
            Id.map(b => both(b, delta(s, i, j)), exchange(s, i, j)),
            repeat(delta(s, i, j))),
        Cut.Z {} => (i, j) => Id.compose(
            Id.map(b => both(b, delta(s, j, i)), self_equal(s, j)),
            exchange(s, i, j))
    }
}

fn absurd[T: Type@<0>](p: false ~= true) -> T {
    let impossible = Id.transport[Bool, false, true](b => if b { Empty } else { Unit }, p, ());
    match impossible {}
}

pub fn identified(s: Alphabet, i: Index[s], j: Index[s]) -> (delta(s, i, j) ~= true) -> (i ~= j) {
    by_pair(s, (x, y) => (delta(s, x, y) ~= true) -> (x ~= y),
        _ => refl(star(s)), _ => p => absurd(p), _ => p => absurd(p),
        (a, b) => p => Id.map(t => tag(s, t), s.reflects(a, b)(p)), i, j)
}

# 选出来的列确实互不相同，不能把同一列重复计数。
fn distinct_columns(
    s: Alphabet, t: Tensor[s], c: Cut, pick: Index[s] -> Column[s],
    block: identity_block(s, t, c, pick), i: Index[s], j: Index[s],
    same: pick(i) ~= pick(j)
) -> (i ~= j) {
    let row = (col: Column[s]) => flatten(s, t, c, i, col);
    let on_diagonal = Id.compose(block(i, i), self_equal(s, i));
    let at_j = Id.compose(Id.reverse(Id.map(row, same)), on_diagonal);
    identified(s, i, j)(Id.compose(Id.reverse(block(i, j)), at_j))
}

# 同一组切秩并不决定张量。在三个星号的位置，Y 与 U 的系数不同。
fn different(s: Alphabet, same: diagonal(s) ~= three_wires(s)) -> Empty {
    let at_star = (t: Tensor[s]) => t(star(s), star(s), star(s));
    let impossible: true ~= false = Id.map(at_star, same);
    absurd[Empty](Id.reverse(impossible))
}

# 若 Y 取三个下标的对角，U 取三条线相加，后者何处需要“相加”？
# side 指被固定为星号的点，其余两点才接一根线。
fn anchored(s: Alphabet, pin: Index[s], a: Index[s], b: Index[s]) -> Bool {
    match pin {
        Index.Star {} => match (a, b) {
            (Index.Tag { value: let i }, Index.Tag { value: let j }) => s.equal(i, j),
            _ => false
        },
        Index.Tag { ... } => false
    }
}

fn link(s: Alphabet, side: Cut) -> Tensor[s] {
    (x, y, z) => match side {
        Cut.X {} => anchored(s, x, y, z),
        Cut.Y {} => anchored(s, y, x, z),
        Cut.Z {} => anchored(s, z, x, y)
    }
}

fn bit(b: Bool) -> Int { if b { 1 } else { 0 } }

fn left_one(b: Bool) -> (bit(b) ~= bit(b) + 0 + 0) {
    match b { Bool.True {} => refl(1), Bool.False {} => refl(0) }
}
fn middle_one(b: Bool) -> (bit(b) ~= 0 + bit(b) + 0) {
    match b { Bool.True {} => refl(1), Bool.False {} => refl(0) }
}
fn right_one(b: Bool) -> (bit(b) ~= 0 + 0 + bit(b)) {
    match b { Bool.True {} => refl(1), Bool.False {} => refl(0) }
}

# 真的做整数加法，而不是用“或”掩盖支撑相交的可能。
fn decomposition(
    s: Alphabet, x: Index[s], y: Index[s], z: Index[s]
) -> (
    bit(three_wires(s)(x, y, z)) ~= bit(link(s, Cut.X {})(x, y, z)) +
        bit(link(s, Cut.Y {})(x, y, z)) + bit(link(s, Cut.Z {})(x, y, z))
) {
    match x {
        Index.Star {} => match y {
            Index.Star {} => match z {
                Index.Star {} => refl(0),
                Index.Tag { ... } => refl(0)
            },
            Index.Tag { value: let i } => match z {
                Index.Star {} => refl(0),
                Index.Tag { value: let j } => left_one(s.equal(i, j))
            }
        },
        Index.Tag { value: let i } => match y {
            Index.Star {} => match z {
                Index.Star {} => refl(0),
                Index.Tag { value: let j } => middle_one(s.equal(i, j))
            },
            Index.Tag { value: let j } => match z {
                Index.Star {} => right_one(s.equal(i, j)),
                Index.Tag { ... } => refl(0)
            }
        }
    }
}

# 每个加项都有一个坏切口。切出被固定的那个点，普通标签行就全为零。
fn zero_row(
    s: Alphabet, side: Cut, col: Column[s]
) -> (flatten(s, link(s, side), side, tag(s, s.first), col) ~= false) {
    match side {
        Cut.X {} => refl(false),
        Cut.Y {} => refl(false),
        Cut.Z {} => refl(false)
    }
}

fn missing_block(
    s: Alphabet, side: Cut, pick: Index[s] -> Column[s],
    alleged: identity_block(s, link(s, side), side, pick)
) -> Empty {
    let i = tag(s, s.first);
    let zero = zero_row(s, side, pick(i));
    let one = Id.compose(alleged(i, i), self_equal(s, i));
    absurd[Empty](Id.compose(Id.reverse(zero), one))
}

# d = 3。两个普通标签分别用 false 和 true 编码。
pub static three = Alphabet {
    A: Bool,
    first: false,
    equal: blocks.bit.same,
    diagonal: blocks.bit.diagonal,
    reflects: blocks.bit.reflects,
    flip: (a, b) => match a {
        Bool.True {} => match b { Bool.True {} => refl(true), Bool.False {} => refl(false) },
        Bool.False {} => match b { Bool.True {} => refl(false), Bool.False {} => refl(true) }
    }
};

fn display(t: Tensor[three], c: Cut, pick: Index[three] -> Column[three]) -> (: Int, : Int, : Int) {
    let row = (i: Index[three]) => {
        let entry = (j: Index[three]) => bit(flatten(three, t, c, i, pick(j)));
        100 * entry(star(three)) + 10 * entry(tag(three, false)) + entry(tag(three, true))
    };
    (row(star(three)), row(tag(three, false)), row(tag(three, true)))
}

fn test_wrong_probe() -> Bool {
    let a = tag(three, false);
    if flatten(three, three_wires(three), Cut.X {}, a, twins(three, a)) { false } else { true }
}
fn test_missing_row() -> Bool {
    let a = tag(three, false);
    let column = probe(three, a);
    if flatten(three, link(three, Cut.Z {}), Cut.Z {}, a, column) { false } else {
        flatten(three, three_wires(three), Cut.Z {}, a, column)
    }
}

static main = (
    display(diagonal(three), Cut.X {}, j => twins(three, j)),
    display(three_wires(three), Cut.X {}, j => twins(three, j)),
    display(three_wires(three), Cut.X {}, j => probe(three, j))
);
