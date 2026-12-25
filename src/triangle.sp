import network;

# 04 · 单位等边三角形。XY、YZ、ZX 各有多少条一比特的线？
# 三条切口的容量分别为 a+b、c+a、b+c。计两次，可以全程使用自然数。
type Triangle {
    pub field a: Nat;
    pub field b: Nat;
    pub field c: Nat;
}

fn wires(t: Triangle) -> List[network.Share[network.Point]] {
    [
        network.wire(t.a),
        network.Share[network.Point] { anchor: network.y, rest: [network.z], bits: t.b },
        network.Share[network.Point] { anchor: network.z, rest: [network.x], bits: t.c }
    ]
}

# 三个容量公式都从端点算出，不要求读者手填每条线跨过哪些切口。
fn y_cut(t: Triangle) -> (network.capacity(wires(t), network.at_y) ~= t.a + t.b) {
    refl(t.a + t.b)
}
fn x_cut(t: Triangle) -> (network.capacity(wires(t), network.at_x) ~= t.c + t.a) {
    Id.compose(Id.map(c => t.a + c, network.zero_left(t.c)), network.swap(t.a, t.c))
}
fn z_cut(t: Triangle) -> (network.capacity(wires(t), network.at_z) ~= t.b + t.c) {
    network.zero_left(t.b + t.c)
}

fn length(t: Triangle) -> Nat { t.a + t.b + t.c }
fn twice(n: Nat) -> Nat { n + n }
fn thrice(n: Nat) -> Nat { n + n + n }

# Covers[n, m] 是一个可以读出剩余容量的 n ≤ m 证明。
type Covers[n: Nat, m: Nat] {
    pub field spare: Nat;
    pub erased field balance: n + spare ~= m;
}

# 共用上章的加法引理。
infixr:30 ">>" = Id.compose;
static zero = network.zero;
static next = network.next;
static assoc = network.assoc;
static next_left = network.next_left;
static regroup = network.regroup;

fn combine[a: Nat, b: Nat, m: Nat, n: Nat](
    left: Covers[a, m], right: Covers[b, n]
) -> Covers[a + b, m + n] {
    Covers[a + b, m + n] {
        spare: left.spare + right.spare,
        balance: regroup(a, b, left.spare, right.spare) >>
            Id.map(x => x + (b + right.spare), left.balance) >>
            Id.map(y => m + y, right.balance)
    }
}

# 每根线两端各有一条切口，所以被数了两次。
fn count_twice(t: Triangle) -> ((t.a + t.b) + (t.c + t.a) + (t.b + t.c) ~= twice(length(t))) {
    let total = length(t);
    Id.map(x => x + (t.b + t.c), Id.reverse(assoc(t.a + t.b, t.c, t.a))) >>
        assoc(total, t.a, t.b + t.c) >>
        Id.map(x => total + x, Id.reverse(assoc(t.a, t.b, t.c)))
}

# 把第一章的网络费用与本章的优化目标对齐。
fn wire_bill(t: Triangle) -> (network.cost(wires(t), network.triangle) ~= twice(length(t))) {
    let x = t.c + t.a;
    let y = t.a + t.b;
    let z = t.b + t.c;
    let tail = network.capacity(wires(t), network.at_y) + network.capacity(wires(t), network.at_z);
    let first = network.double_count(wires(t), network.triangle);
    let last = Id.map(v => y + v, z_cut(t));
    let entries = Id.map(v => v + tail, x_cut(t)) >> Id.map(v => x + v, last);
    let reorder = Id.reverse(assoc(x, y, z)) >> Id.map(v => v + z, network.swap(x, y));
    first >> entries >> reorder >> count_twice(t)
}

# 来自三个切口的必要条件。注意：输入是同一个线网，并非三个不同的求和项。
fn triangle_bound(t: Triangle, n: Nat,
    at_y: Covers[n, t.a + t.b],
    at_x: Covers[n, t.c + t.a],
    at_z: Covers[n, t.b + t.c]
) -> Covers[thrice(n), twice(length(t))] {
    let all = combine(combine(at_y, at_x), at_z);
    Covers[thrice(n), twice(length(t))] {
        spare: all.spare,
        balance: all.balance >> count_twice(t)
    }
}

# 只解决三个切口同时可行的整数优化，不把可行当作张量可构造。
type Fit[n: Nat] {
    pub field net: Triangle;
    pub field y: Covers[n, net.a + net.b];
    pub field x: Covers[n, net.c + net.a];
    pub field z: Covers[n, net.b + net.c];
}

fn budget[n: Nat](f: Fit[n]) -> Covers[thrice(n), twice(length(f.net))] {
    triangle_bound(f.net, n, f.y, f.x, f.z)
}

static one = network.one;
fn exact(n: Nat) -> Covers[n, n] {
    Covers[n, n] { spare: zero, balance: refl(n) }
}

# 偶数 2k：三边都是 k，三个切口都恰好够用。
fn even(k: Nat) -> Fit[twice(k)] {
    let full = exact(twice(k));
    Fit[twice(k)] {
        net: Triangle { a: k, b: k, c: k },
        y: full, x: full, z: full
    }
}

# 奇数 2k+1：只加长两条边。两个切口恰好够用，另一个多出 1。
fn odd(k: Nat) -> Fit[next(twice(k))] {
    let n = next(twice(k));
    Fit[next(twice(k))] {
        net: Triangle { a: next(k), b: next(k), c: k },
        y: Covers[n, next(k) + next(k)] {
            spare: one, balance: Id.map(next, Id.reverse(next_left(k, k)))
        },
        x: exact(n),
        z: Covers[n, next(k) + k] { spare: zero, balance: Id.reverse(next_left(k, k)) }
    }
}

fn pred(n: Nat) -> Nat {
    match n { Nat.Zero {} => zero, Nat.Succ { previous: let k } => k }
}

fn is_zero(n: Nat) -> Bool {
    match n { Nat.Zero {} => true, Nat.Succ { ... } => false }
}

fn double_step(a: Nat, slack: Nat) -> (twice(next(a)) + slack ~= next(next(twice(a) + slack))) {
    let t = twice(a);
    Id.map(p => next(p) + slack, next_left(a, a)) >>
        next_left(next(t), slack) >> Id.map(next, next_left(t, slack))
}

# 若 2a 加上非负余量等于 2b+1，则 a ≤ b。每次同时减去两边的 2。
fn round_down(a: Nat, b: Nat, slack: Nat,
    p: twice(a) + slack ~= next(twice(b))
) -> (Nat.le(a, b) ~= true) {
    match a {
        Nat.Zero {} => refl(true),
        Nat.Succ { previous: let m } => {
            let step = Id.reverse(double_step(m, slack)) >> p;
            match b {
                Nat.Zero {} => Id.map(x => is_zero(pred(x)), step),
                Nat.Succ { previous: let n } => {
                    let right = Id.map(next, double_step(n, zero));
                    let smaller = Id.map(x => pred(pred(x)), step >> right);
                    round_down(m, n, slack, smaller)
                }
            }
        }
    }
}

type Best[n: Nat] {
    pub field plan: Fit[n];
    pub erased field minimal: (other: Fit[n]) -> (Nat.le(length(plan.net), length(other.net)) ~= true);
}

# 只要总余量至多 1，就没有更短的整数解。
fn optimal[n: Nat](plan: Fit[n], pad: Nat, erased tight: budget(plan).spare + pad ~= one) -> Best[n] {
    Best[n] {
        plan: plan,
        minimal: other => {
            let a = length(plan.net);
            let b = length(other.net);
            let extra = budget(other).spare;
            let to_limit = Id.map(x => x + pad, Id.reverse(budget(plan).balance)) >>
                assoc(thrice(n), budget(plan).spare, pad) >> Id.map(x => thrice(n) + x, tight);
            let compare = Id.reverse(assoc(twice(a), pad, extra)) >>
                Id.map(x => x + extra, to_limit) >> next_left(thrice(n), extra) >>
                Id.map(next, budget(other).balance);
            round_down(a, b, pad + extra, compare)
        }
    }
}

fn best_even(k: Nat) -> Best[twice(k)] { optimal(even(k), one, refl(one)) }
fn best_odd(k: Nat) -> Best[next(twice(k))] { optimal(odd(k), zero, refl(one)) }

# 对输入的 n 构造商和余数，不要求调用者先证明 n 的奇偶性。
type Split[n: Nat] {
    cases {
        case Even { pub field k: Nat; pub field size: twice(k) ~= n; }
        case Odd { pub field k: Nat; pub field size: next(twice(k)) ~= n; }
    }
}

fn split(n: Nat) -> Split[n] {
    Nat.induct(m => Split[m], Split[zero].Even { k: zero, size: refl(zero) },
        (m, previous) => match previous {
            Split.Even { k: let k, size: let p } =>
                Split[next(m)].Odd { k: k, size: Id.map(next, p) },
            Split.Odd { k: let k, size: let p } => Split[next(m)].Even {
                k: next(k), size: double_step(k, zero) >> Id.map(next, p)
            }
        }, n)
}

fn cheapest(n: Nat) -> Best[n] {
    match split(n) {
        Split.Even { k: let k, size: let p } =>
            Id.transport[Nat, twice(k), n](m => Best[m], p, best_even(k)),
        Split.Odd { k: let k, size: let p } =>
            Id.transport[Nat, next(twice(k)), n](m => Best[m], p, best_odd(k))
    }
}

fn show(n: Nat) -> (: Int, : Int, : Int, : Int, : Int) {
    let t = cheapest(n).plan.net;
    (Int.of_nat(n), Int.of_nat(t.a), Int.of_nat(t.b), Int.of_nat(t.c), Int.of_nat(length(t)))
}

static two = next(one);
static five = next(twice(two));

fn test_empty() -> Bool { length(cheapest(zero).plan.net) == zero }
fn test_first_bit() -> Bool { length(cheapest(one).plan.net) == two }
fn test_odd_slack() -> Bool { budget(cheapest(five).plan).spare == one }
fn test_even_slack() -> Bool { budget(cheapest(next(five)).plan).spare == zero }

static main = (show(zero), show(one), show(two), show(five), show(next(five)));
