import finite;
import monoid;

infixr:30 ">>" = Id.compose;

# 按清单顺序累加，既不交换也不重排。只有 read_back 用到右零律。
pub type Scalars {
    pub field K: Type@<0>;
    pub field zero: K;
    pub field add: (K, K) -> K;
    pub field right_zero: (x: K) -> (add(x, zero) ~= x);
}

## 只保留读回单个系数所需的右单位律，条件累加本身不要求交换律。
pub fn from_monoid[A: Type@<0>](m: monoid.Monoid[A]) -> Scalars {
    Scalars { K: A, zero: m.unit, add: m.join, right_zero: m.right }
}

pub static numbers = Scalars { K: Nat, zero: finite.zero, add: Nat.plus, right_zero: n => refl(n) };

pub fn copies(k: Scalars, n: Nat, x: k.K) -> k.K {
    Nat.induct(_ => k.K, k.zero, (_, tail) => k.add(x, tail), n)
}

pub fn mix[A: Type@<0>](
    xs: List[A], k: Scalars, v: A -> k.K, lit: A -> Bool
) -> k.K {
    List.induct[A](_ => k.K, k.zero, (x, _, tail) => if lit(x) { k.add(v(x), tail) } else { tail }, xs)
}

pub fn same_mix[A: Type@<0>](
    xs: List[A], k: Scalars, v: A -> k.K, f: A -> Bool, g: A -> Bool,
    equal: (x: A) -> (f(x) ~= g(x))
) -> (mix(xs, k, v, f) ~= mix(xs, k, v, g)) {
    List.induct[A](ys => mix(ys, k, v, f) ~= mix(ys, k, v, g), refl(k.zero),
        (x, tail, ih) =>
            Id.map(bit => if bit { k.add(v(x), mix(tail, k, v, f)) } else { mix(tail, k, v, f) }, equal(x)) >>
            Id.map(y => if g(x) { k.add(v(x), y) } else { y }, ih), xs)
}

fn count_step[A: Type@<0>](
    k: Scalars, v: A -> k.K, i: A, j: A, n: Nat, lit: Bool, only: (lit ~= true) -> (i ~= j)
) -> (
    (if lit { k.add(v(i), copies(k, n, v(j))) } else { copies(k, n, v(j)) }) ~=
        copies(k, if lit { finite.next(n) } else { n }, v(j))
) {
    match lit {
        Bool.False {} => refl(copies(k, n, v(j))),
        Bool.True {} => Id.map(x => k.add(v(x), copies(k, n, v(j))), only(refl(true)))
    }
}

# 谓词只命中 j，不要求 j 真的出现，也不要求清单无重复。
pub fn read_count[A: Type@<0>](
    xs: List[A], k: Scalars, v: A -> k.K, p: A -> Bool, j: A, only: (i: A) -> (p(i) ~= true) -> (i ~= j)
) -> (mix(xs, k, v, p) ~= copies(k, finite.count(xs, p), v(j))) {
    List.induct[A](ys => mix(ys, k, v, p) ~= copies(k, finite.count(ys, p), v(j)), refl(k.zero),
        (i, tail, ih) => Id.map(x => if p(i) { k.add(v(i), x) } else { x }, ih) >>
            count_step(k, v, i, j, finite.count(tail, p), p(i), only(i)), xs)
}

pub fn read_back[A: Type@<0>](
    xs: List[A], k: Scalars, v: A -> k.K, p: A -> Bool, j: A,
    only: (i: A) -> (p(i) ~= true) -> (i ~= j), once: finite.count(xs, p) ~= finite.one
) -> (mix(xs, k, v, p) ~= v(j)) {
    read_count(xs, k, v, p, j, only) >>
        Id.map(n => copies(k, n, v(j)), once) >> k.right_zero(v(j))
}

fn test_repeated_selection() -> Bool {
    let xs = [true, false, true];
    let n = mix(xs, numbers, _ => finite.next(finite.one), x => x);
    Int.of_nat(n) == 4
}

fn test_empty_selection() -> Bool {
    mix(finite.bits.rows, numbers, _ => finite.one, _ => false) == finite.zero
}
