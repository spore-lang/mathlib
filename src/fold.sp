import equality;
import finite;
import monoid;
import selection;

infixr:30 ">>" = Id.compose;

## 保留输入顺序和重复次数。空清单返回单位元。
pub fn product[A: Type@<0>, M: Type@<0>](m: monoid.Monoid[M], xs: List[A], f: A -> M) -> M {
    List.induct[A](_ => M, m.unit, (x, _, rest) => m.join(f(x), rest), xs)
}

pub fn congr[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], f: A -> M, g: A -> M, same: (x: A) -> (f(x) ~= g(x))
) -> (product(m, xs, f) ~= product(m, xs, g)) {
    List.induct[A](ys => product(m, ys, f) ~= product(m, ys, g), refl(m.unit),
        (x, tail, ih) => Id.map(t => m.join(f(x), t), ih) >>
            Id.map(v => m.join(v, product(m, tail, g)), same(x)), xs)
}

pub fn unit[A: Type@<0>, M: Type@<0>](m: monoid.Monoid[M], xs: List[A]) -> (
    product(m, xs, _ => m.unit) ~= m.unit
) {
    List.induct[A](ys => product(m, ys, _ => m.unit) ~= m.unit, refl(m.unit),
        (_, _, ih) => Id.map(t => m.join(m.unit, t), ih) >> m.left(m.unit), xs)
}

## 前后两段可以分开求积，不要求交换律。
pub fn append[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], ys: List[A], f: A -> M
) -> (product(m, List.append(xs, ys), f) ~= m.join(product(m, xs, f), product(m, ys, f))) {
    let right = product(m, ys, f);
    List.induct[A](zs => product(m, List.append(zs, ys), f) ~= m.join(product(m, zs, f), right),
        Id.reverse(m.left(right)),
        (x, tail, ih) => Id.map(t => m.join(f(x), t), ih) >>
            Id.reverse(m.assoc(f(x), product(m, tail, f), right)), xs)
}

pub fn image[A: Type@<0>, B: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], f: A -> B, g: B -> M
) -> (product(m, finite.image(xs, f), g) ~= product(m, xs, x => g(f(x)))) {
    List.induct[A](ys => product(m, finite.image(ys, f), g) ~= product(m, ys, x => g(f(x))),
        refl(m.unit), (x, _, ih) => Id.map(t => m.join(g(f(x)), t), ih), xs)
}

## 同态把整段的积送到各项的像的积，包括空清单。
pub fn map[
    A: Type@<0>, M: Type@<0>, N: Type@<0>, m: monoid.Monoid[M], n: monoid.Monoid[N]
](h: monoid.Hom[M, N, m, n], xs: List[A], f: A -> M) -> (
    h.apply(product(m, xs, f)) ~= product(n, xs, x => h.apply(f(x)))
) {
    List.induct[A](ys => h.apply(product(m, ys, f)) ~= product(n, ys, x => h.apply(f(x))), h.unit,
        (x, tail, ih) => h.join(f(x), product(m, tail, f)) >>
            Id.map(t => n.join(h.apply(f(x)), t), ih), xs)
}

## 给定每个单元素的像，沿清单顺序唯一地延拓到拼接幺半群。
pub fn extend[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], f: A -> M
) -> monoid.Hom[List[A], M, monoid.lists[A](), m] {
    monoid.Hom[List[A], M, monoid.lists[A](), m] {
        apply: xs => product(m, xs, f),
        unit: refl(m.unit),
        join: (xs, ys) => append(m, xs, ys, f)
    }
}

pub fn extend_single[A: Type@<0>, M: Type@<0>](m: monoid.Monoid[M], f: A -> M, x: A) -> (
    extend(m, f).apply([x]) ~= f(x)
) {
    m.right(f(x))
}

## 只要求单元素上的取值相同，得到每个输入上的等式，不假设函数外延性。
pub fn unique[A: Type@<0>, M: Type@<0>, m: monoid.Monoid[M]](
    f: A -> M, h: monoid.Hom[List[A], M, monoid.lists[A](), m],
    agrees: (x: A) -> (h.apply([x]) ~= f(x)), xs: List[A]
) -> (h.apply(xs) ~= extend(m, f).apply(xs)) {
    List.induct[A](ys => h.apply(ys) ~= product(m, ys, f), h.unit,
        (x, tail, ih) => h.join([x], tail) >>
            Id.map(v => m.join(v, h.apply(tail)), agrees(x)) >>
            Id.map(t => m.join(f(x), t), ih), xs)
}

## 逐项相乘与先分别求积再相乘等价，前提是可以交换中间两项。
pub fn pointwise[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], commute: monoid.Commutative(m), xs: List[A], f: A -> M, g: A -> M
) -> (m.join(product(m, xs, f), product(m, xs, g)) ~= product(m, xs, x => m.join(f(x), g(x)))) {
    List.induct[A](ys => m.join(product(m, ys, f), product(m, ys, g)) ~= product(m, ys, x => m.join(f(x), g(x))),
        m.left(m.unit),
        (x, tail, ih) => monoid.interchange(m, commute, f(x), product(m, tail, f), g(x), product(m, tail, g)) >>
            Id.map(t => m.join(m.join(f(x), g(x)), t), ih), xs)
}

# alpha.2 会把两层 product 的回调混为递归。fold_right 展开后与 product 相同。
fn inner[A: Type@<0>, M: Type@<0>](m: monoid.Monoid[M], xs: List[A], f: A -> M) -> M {
    List.fold_right[A, M]((x, rest) => m.join(f(x), rest), m.unit, xs)
}

## 先按行求积，再把各行的值按顺序相乘。行列都可以为空或含重复项。
pub fn rectangle[A: Type@<0>, B: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], ys: List[B], f: (A, B) -> M
) -> M {
    product(m, xs, x => inner(m, ys, y => f(x, y)))
}

## 交换两层折叠会改变元素次序，因此需要交换律。
pub fn exchange[A: Type@<0>, B: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], commute: monoid.Commutative(m), xs: List[A], ys: List[B], f: (A, B) -> M
) -> (
    rectangle(m, xs, ys, f) ~= rectangle(m, ys, xs, (y, x) => f(x, y))
) {
    let row = (x: A) => inner(m, ys, y => f(x, y));
    List.induct[A](zs => rectangle(m, zs, ys, f) ~= rectangle(m, ys, zs, (y, x) => f(x, y)),
        Id.reverse(unit(m, ys)),
        (x, tail, ih) => Id.map(t => m.join(row(x), t), ih) >>
            pointwise(m, commute, ys, y => f(x, y), y => inner(m, tail, z => f(z, y))), xs)
}

## 逐行证明结果即可替换整个矩形的行，无需函数外延性。
pub fn rows[A: Type@<0>, B: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], ys: List[B], f: (A, B) -> M, g: A -> M,
    same: (x: A) -> (product(m, ys, y => f(x, y)) ~= g(x))
) -> (rectangle(m, xs, ys, f) ~= product(m, xs, g)) {
    congr(m, xs, x => inner(m, ys, y => f(x, y)), g, same)
}

fn skip[M: Type@<0>](m: monoid.Monoid[M], hit: Bool, x: M, t: M) -> (
    m.join(if hit { x } else { m.unit }, t) ~= (if hit { m.join(x, t) } else { t })
) {
    match hit { Bool.True {} => refl(m.join(x, t)), Bool.False {} => m.left(t) }
}

# 单独归纳，避免 alpha.2 混合从不同证明传给 congr 的回调。
## 允许逐项证明取值；不要求输入本身写成 if 表达式。
pub fn select_eq[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], term: A -> M, f: A -> M, hit: A -> Bool,
    same: (x: A) -> (term(x) ~= (if hit(x) { f(x) } else { m.unit }))
) -> (product(m, xs, term) ~= selection.mix(xs, selection.from_monoid(m), f, hit)) {
    let picked = (ys: List[A]) => selection.mix(ys, selection.from_monoid(m), f, hit);
    List.induct[A](ys => product(m, ys, term) ~= picked(ys), refl(m.unit),
        (x, tail, ih) => Id.map(t => m.join(term(x), t), ih) >>
            Id.map(a => m.join(a, picked(tail)), same(x)) >> skip(m, hit(x), f(x), picked(tail)), xs)
}

## 把没有选中的项换成单位元，恰好得到按条件累加的结果。
pub fn select[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], f: A -> M, hit: A -> Bool
) -> (product(m, xs, x => if hit(x) { f(x) } else { m.unit }) ~= selection.mix(xs, selection.from_monoid(m), f, hit)) {
    let term = (x: A) => if hit(x) { f(x) } else { m.unit };
    select_eq(m, xs, term, f, hit, x => refl(term(x)))
}

## 谓词只认出目标项时，直接从积中取回该项；不要求其他下标可比较。
pub fn single[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: finite.Enumeration[A], f: A -> M, j: A, p: A -> Bool,
    hit: p(j) ~= true, only: (i: A) -> (p(i) ~= true) -> (i ~= j)
) -> (product(m, xs.rows, i => if p(i) { f(i) } else { m.unit }) ~= f(j)) {
    select(m, xs.rows, f, p) >>
        selection.read_back(xs.rows, selection.from_monoid(m), f, p, j, only, xs.once(j, p, hit, only))
}

fn test_substitution_order() -> Bool {
    let m = monoid.lists[Bool]();
    let first = extend(m, (b: Bool) => if b { [true, false] } else { [] });
    let second = extend(m, (b: Bool) => if b { [false] } else { [true, true] });
    let result = monoid.compose(second, first).apply([false, true]);
    equality.lists(equality.bits).same(result, [false, true, true])
}

fn test_row_order() -> Bool {
    let cell = (i: Bool, j: Bool) => [if i { j } else { false }];
    let xs = rectangle(monoid.lists[Bool](), [true, false], [false, true], cell);
    equality.lists(equality.bits).same(xs, [false, true, false, false])
}

fn test_empty_axis() -> Bool {
    let m = monoid.lists[Bool]();
    let eq = equality.lists(equality.bits).same;
    let cell = (i: Bool, j: Bool) => [i, j];
    if eq(rectangle(m, [false, true], [], cell), []) { eq(rectangle(m, [], [false, true], cell), []) } else { false }
}
