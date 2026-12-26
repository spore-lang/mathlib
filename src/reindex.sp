import equality;
import finite;
import fold;
import measure;
import monoid;
import selection;

infixr:30 ">>" = Id.compose;

fn iff(p: Bool, q: Bool, forward: (p ~= true) -> (q ~= true), reverse: (q ~= true) -> (p ~= true)) -> (p ~= q) {
    match p {
        Bool.True {} => Id.reverse(forward(refl(true))),
        Bool.False {} => match q {
            Bool.True {} => reverse(refl(true)),
            Bool.False {} => refl(false)
        }
    }
}

## 构造枚举时，只需验证每个值在相等测试下出现一次，无需逐个处理任意谓词。
pub fn enumerate[A: Type@<0>](
    d: equality.Decidable[A], xs: List[A],
    once: (j: A) -> (finite.count(xs, i => d.same(i, j)) ~= finite.one)
) -> finite.Enumeration[A] {
    finite.Enumeration[A] {
        rows: xs,
        once: (j, p, hit, only) => {
            let test = (i: A) => d.same(i, j);
            let same = (i: A) => iff(p(i), test(i),
                h => equality.of_equal(d, i, j, only(i)(h)),
                h => Id.map(p, d.reflects(i, j)(h)) >> hit);
            finite.same_count(xs, p, test, same) >> once(j)
        }
    }
}

## 单个值的贡献。未出现的值贡献单位元；不需要假设其他值出现了几次。
pub fn bucket[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], d: equality.Decidable[A], xs: List[A], f: A -> M, j: A
) -> M {
    let n = finite.count(xs, i => d.same(i, j));
    selection.copies(selection.from_monoid(m), n, f(j))
}

## 原清单可重复也可漏项。按值分组，把 f(j) 累加对应次数；keys 只用来列举分组。
pub fn histogram[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], commute: monoid.Commutative(m), d: equality.Decidable[A],
    keys: finite.Enumeration[A], xs: List[A], f: A -> M
) -> (fold.product(m, xs, f) ~= fold.product(m, keys.rows, j => bucket(m, d, xs, f, j))) {
    # 一行代表一次出现，一列代表一个可能值。横着读回原项，竖着读出出现次数。
    let entry = (i: A, j: A) => if d.same(i, j) { f(i) } else { m.unit };
    let row = (i: A) => fold.single(m, keys, _ => f(i), i, j => d.same(i, j),
        d.diagonal(i), j => h => Id.reverse(d.reflects(i, j)(h)));
    let k = selection.from_monoid(m);
    let grouped = (j: A) => bucket(m, d, xs, f, j);
    let col = (j: A) => {
        let hit = (i: A) => d.same(i, j);
        fold.select(m, xs, f, hit) >> selection.read_count(xs, k, f, hit, j, i => d.reflects(i, j))
    };
    Id.reverse(fold.rows(m, xs, keys.rows, entry, f, row)) >>
        fold.exchange(m, commute, xs, keys.rows, entry) >>
        fold.rows(m, keys.rows, xs, (j, i) => entry(i, j), grouped, col)
}

## 两份清单只要每个值出现的次数相同，顺序就不影响交换幺半群的积。
pub fn same_counts[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], commute: monoid.Commutative(m), d: equality.Decidable[A],
    keys: finite.Enumeration[A], xs: List[A], ys: List[A], f: A -> M,
    same: (j: A) -> (finite.count(xs, i => d.same(i, j)) ~= finite.count(ys, i => d.same(i, j)))
) -> (fold.product(m, xs, f) ~= fold.product(m, ys, f)) {
    let repeated = (j: A, n: Nat) => selection.copies(selection.from_monoid(m), n, f(j));
    let group = (zs: List[A]) => (j: A) => bucket(m, d, zs, f, j);
    histogram(m, commute, d, keys, xs, f) >>
        fold.congr(m, keys.rows, group(xs), group(ys), j => Id.map(n => repeated(j, n), same(j))) >>
        Id.reverse(histogram(m, commute, d, keys, ys, f))
}

## 同一类型的两份完整枚举，每个值都出现一次。
pub fn product[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], commute: monoid.Commutative(m), d: equality.Decidable[A],
    xs: finite.Enumeration[A], ys: finite.Enumeration[A], f: A -> M
) -> (fold.product(m, xs.rows, f) ~= fold.product(m, ys.rows, f)) {
    let once = (zs: finite.Enumeration[A], j: A) =>
        zs.once(j, i => d.same(i, j), d.diagonal(j), i => d.reflects(i, j));
    same_counts(m, commute, d, ys, xs.rows, ys.rows, f, j => once(xs, j) >> Id.reverse(once(ys, j)))
}

## 同构换元，允许两端的枚举由调用者独立给出。
pub fn product_iso[A: Type@<0>, B: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], commute: monoid.Commutative(m), d: equality.Decidable[A],
    e: finite.Iso[A, B], xs: finite.Enumeration[A], ys: finite.Enumeration[B], f: B -> M
) -> (fold.product(m, xs.rows, x => f(e.pack(x))) ~= fold.product(m, ys.rows, f)) {
    let term = (x: A) => f(e.pack(x));
    product(m, commute, d, xs, finite.pull(e, ys), term) >>
        fold.image(m, ys.rows, e.open, term) >>
        fold.congr(m, ys.rows, y => term(e.open(y)), f, y => Id.map(f, e.total(y)))
}

## finite.sum 计算 tail + f(x)，fold.product 则计算 f(x) + tail。
pub fn fold_sum[A: Type@<0>](xs: List[A], f: A -> Nat) -> (
    fold.product(measure.addition, xs, f) ~= finite.sum(xs, f)
) {
    List.induct[A](ys => fold.product(measure.addition, ys, f) ~= finite.sum(ys, f), refl(finite.zero),
        (x, tail, ih) => Id.map(t => f(x) + t, ih) >> measure.swap(f(x), finite.sum(tail, f)), xs)
}

pub fn sum[A: Type@<0>](
    d: equality.Decidable[A], xs: finite.Enumeration[A], ys: finite.Enumeration[A], f: A -> Nat
) -> (finite.sum(xs.rows, f) ~= finite.sum(ys.rows, f)) {
    Id.reverse(fold_sum(xs.rows, f)) >> product(measure.addition, measure.swap, d, xs, ys, f) >> fold_sum(ys.rows, f)
}

pub fn sum_iso[A: Type@<0>, B: Type@<0>](
    d: equality.Decidable[A], e: finite.Iso[A, B], xs: finite.Enumeration[A], ys: finite.Enumeration[B], f: B -> Nat
) -> (finite.sum(xs.rows, x => f(e.pack(x))) ~= finite.sum(ys.rows, f)) {
    Id.reverse(fold_sum(xs.rows, x => f(e.pack(x)))) >>
        product_iso(measure.addition, measure.swap, d, e, xs, ys, f) >> fold_sum(ys.rows, f)
}

pub fn count[A: Type@<0>](
    d: equality.Decidable[A], xs: finite.Enumeration[A], ys: finite.Enumeration[A], p: A -> Bool
) -> (finite.count(xs.rows, p) ~= finite.count(ys.rows, p)) {
    Id.reverse(finite.sum_indicator(xs.rows, p)) >>
        sum(d, xs, ys, x => if p(x) { finite.one } else { finite.zero }) >>
        finite.sum_indicator(ys.rows, p)
}

pub fn size[A: Type@<0>](
    d: equality.Decidable[A], xs: finite.Enumeration[A], ys: finite.Enumeration[A]
) -> (finite.size(xs.rows) ~= finite.size(ys.rows)) {
    count(d, xs, ys, _ => true)
}

pub fn size_iso[A: Type@<0>, B: Type@<0>](
    d: equality.Decidable[A], e: finite.Iso[A, B], xs: finite.Enumeration[A], ys: finite.Enumeration[B]
) -> (finite.size(xs.rows) ~= finite.size(ys.rows)) {
    size(d, xs, finite.pull(e, ys)) >> finite.pull_size(e, ys)
}

fn test_swapped_pairs() -> Bool {
    let both = finite.product(finite.bits, finite.bits);
    let other = finite.pull(finite.swap[Bool, Bool](), both);
    let weight = (p: finite.Pair[Bool, Bool]) => if p.fst { finite.one } else {
        if p.snd { finite.next(finite.one) } else { finite.zero }
    };
    let a = fold.product(measure.addition, both.rows, weight);
    let b = finite.sum(other.rows, weight);
    if Int.of_nat(a) == 4 { a == b } else { false }
}

fn test_histogram() -> Bool {
    let xs = [true, true];
    let weight = (b: Bool) => if b { finite.next(finite.one) } else { finite.one };
    let grouped = (b: Bool) => bucket(measure.addition, equality.bits, xs, weight, b);
    let total = fold.product(measure.addition, finite.bits.rows, grouped);
    if (Int.of_nat(total) == 4, grouped(false) == finite.zero) { total == finite.sum(xs, weight) } else { false }
}
