import finite;

# 02 · 删去一侧内部已经自相矛盾的行列，再给每个合法行列贴一个“跨线标签”。
pub type Symbols {
    pub field A: Type@<0>;
    pub field same: (A, A) -> Bool;
    pub field diagonal: (a: A) -> (same(a, a) ~= true);
    pub field reflects: (a: A, b: A) -> (same(a, b) ~= true) -> (a ~= b);
}

pub type Block {
    pub field Row: Type@<0>;
    pub field Col: Type@<0>;
    pub field key: Symbols;
    pub field entry: (Row, Col) -> Bool;
    pub field left: Row -> key.A;
    pub field right: Col -> key.A;
    pub field row: key.A -> Row;
    pub field col: key.A -> Col;
    pub field rule: (i: Row, j: Col) -> (entry(i, j) ~= key.same(left(i), right(j)));
    pub field read_row: (k: key.A) -> (left(row(k)) ~= k);
    pub field read_col: (k: key.A) -> (right(col(k)) ~= k);
}

infixr:30 ">>" = Id.compose;

# 上界证据：跨线标签相同的行逐项相同，内部下标只产生重复。
fn repeat_row(
    t: Block, i: t.Row, j: t.Row, same: t.left(i) ~= t.left(j), c: t.Col
) -> (t.entry(i, c) ~= t.entry(j, c)) {
    t.rule(i, c) >> Id.map(k => t.key.same(k, t.right(c)), same) >> Id.reverse(t.rule(j, c))
}

# 下界证据：每个标签各挑一行一列，就在原矩阵里找到单位块。
pub fn identity(t: Block, a: t.key.A, b: t.key.A) -> (t.entry(t.row(a), t.col(b)) ~= t.key.same(a, b)) {
    t.rule(t.row(a), t.col(b)) >>
        Id.map(x => t.key.same(x, t.right(t.col(b))), t.read_row(a)) >>
        Id.map(y => t.key.same(a, y), t.read_col(b))
}

# 一个跨切口的共享下标：两边必须选同一个值。
pub fn across(s: Symbols) -> Block {
    Block {
        Row: s.A, Col: s.A, key: s,
        entry: s.same,
        left: x => x, right: x => x,
        row: x => x, col: x => x,
        rule: (i, j) => refl(s.same(i, j)),
        read_row: x => refl(x), read_col: x => refl(x)
    }
}

pub fn unit_equal(a: Unit, b: Unit) -> (a ~= b) {
    Unit.induct(x => x ~= b, Unit.induct(y => () ~= y, refl(()), b), a)
}

pub static trivial = Symbols {
    A: Unit,
    same: (_, _) => true,
    diagonal: _ => refl(true),
    reflects: (a, b) => _ => unit_equal(a, b)
};

# 留在两侧内部的下标彼此独立。只在一侧时，另一侧取 Unit。
pub fn internal[R: Type@<0>, C: Type@<0>](r: R, c: C) -> Block {
    Block {
        Row: R, Col: C, key: trivial,
        entry: (_, _) => true,
        left: _ => (), right: _ => (),
        row: _ => r, col: _ => c,
        rule: (_, _) => refl(true),
        read_row: x => unit_equal((), x), read_col: x => unit_equal((), x)
    }
}

fn both(a: Bool, b: Bool) -> Bool { if a { b } else { false } }
fn first_true(a: Bool, b: Bool, p: both(a, b) ~= true) -> (a ~= true) {
    match a { Bool.True {} => refl(true), Bool.False {} => p }
}
fn second_true(a: Bool, b: Bool, p: both(a, b) ~= true) -> (b ~= true) {
    match a {
        Bool.True {} => p,
        Bool.False {} => Id.transport[Bool, false, true](x => if x { b ~= true } else { Unit }, p, ())
    }
}

pub fn pair_symbols(s: Symbols, t: Symbols) -> Symbols {
    Symbols {
        A: finite.Pair[s.A, t.A],
        same: (u, v) => both(s.same(u.fst, v.fst), t.same(u.snd, v.snd)),
        diagonal: u => Id.map(x => both(x, t.same(u.snd, u.snd)), s.diagonal(u.fst)) >>
            t.diagonal(u.snd),
        reflects: (u, v) => p => {
            let a = s.same(u.fst, v.fst);
            let b = t.same(u.snd, v.snd);
            finite.pair_equal(u, v,
                s.reflects(u.fst, v.fst)(first_true(a, b, p)),
                t.reflects(u.snd, v.snd)(second_true(a, b, p)))
        }
    }
}

# Kronecker 积：先把两张表的行配对、列配对，再把对应的 0/1 系数相乘。
pub fn product(s: Block, t: Block) -> Block {
    Block {
        Row: finite.Pair[s.Row, t.Row],
        Col: finite.Pair[s.Col, t.Col],
        key: pair_symbols(s.key, t.key),
        entry: (i, j) => both(s.entry(i.fst, j.fst), t.entry(i.snd, j.snd)),
        left: i => finite.pair(s.left(i.fst), t.left(i.snd)),
        right: j => finite.pair(s.right(j.fst), t.right(j.snd)),
        row: k => finite.pair(s.row(k.fst), t.row(k.snd)),
        col: k => finite.pair(s.col(k.fst), t.col(k.snd)),
        rule: (i, j) =>
            Id.map(x => both(x, t.entry(i.snd, j.snd)), s.rule(i.fst, j.fst)) >>
            Id.map(y => both(s.key.same(s.left(i.fst), s.right(j.fst)), y), t.rule(i.snd, j.snd)),
        read_row: k => finite.pair_equal(
            finite.pair(s.left(s.row(k.fst)), t.left(t.row(k.snd))), k, s.read_row(k.fst), t.read_row(k.snd)),
        read_col: k => finite.pair_equal(
            finite.pair(s.right(s.col(k.fst)), t.right(t.col(k.snd))), k, s.read_col(k.fst), t.read_col(k.snd))
    }
}

# 空积为一个 1。每添一项都要同时交出分类规则和选行、选列的证明。
fn flatten(factors: List[Block]) -> Block {
    List.induct[Block](_ => Block, internal((), ()), (factor, _, tail) => product(factor, tail), factors)
}

# 单比特实例。左侧和右侧各留一个内部下标，外加一条穿越切口的比特线。
fn equals(a: Bool, b: Bool) -> Bool {
    if a { b } else { if b { false } else { true } }
}

pub static bit = Symbols {
    A: Bool,
    same: equals,
    diagonal: a => match a { Bool.True {} => refl(true), Bool.False {} => refl(true) },
    reflects: (a, b) => match a {
        Bool.True {} => match b {
            Bool.True {} => _ => refl(true),
            Bool.False {} => p => Id.reverse(p)
        },
        Bool.False {} => match b {
            Bool.True {} => p => p,
            Bool.False {} => _ => refl(false)
        }
    }
};

static sample = product(internal(false, false), across(bit));

fn digit(b: Bool) -> Int { if b { 1 } else { 0 } }

fn view(i: Bool, k: Bool) -> (: Int, : Int, : Int, : Int) {
    let row = finite.pair(i, k);
    let entry = (j: Bool, l: Bool) => digit(sample.entry(row, finite.pair(j, l)));
    (entry(false, false), entry(false, true), entry(true, false), entry(true, true))
}

fn test_identical_keys() -> Bool {
    sample.entry(finite.pair(true, false), finite.pair(false, false))
}
fn test_internal_agreement_is_not_enough() -> Bool {
    if sample.entry(finite.pair(false, true), finite.pair(false, false)) { false } else { true }
}
fn test_product_empty() -> Bool { flatten([]).entry((), ()) }

static main = (view(false, false), view(false, true), view(true, false), view(true, true));
