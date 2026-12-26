infixr:30 ">>" = Id.compose;

## 结合律只允许换括号，不允许交换两个因子。
pub type Monoid[A: Type@<0>] {
    pub field unit: A;
    pub field join: (A, A) -> A;
    pub field left: (x: A) -> (join(unit, x) ~= x);
    pub field right: (x: A) -> (join(x, unit) ~= x);
    pub field assoc: (x: A, y: A, z: A) -> (join(join(x, y), z) ~= join(x, join(y, z)));
}

pub fn Commutative[A: Type@<0>](m: Monoid[A]) -> Type {
    (x: A, y: A) -> (m.join(x, y) ~= m.join(y, x))
}

## 交换中间两项。两张同形清单逐项合并时使用这条等式。
pub fn interchange[A: Type@<0>](
    m: Monoid[A], commute: Commutative(m), a: A, b: A, c: A, d: A
) -> (m.join(m.join(a, b), m.join(c, d)) ~= m.join(m.join(a, c), m.join(b, d))) {
    let inner = Id.reverse(m.assoc(b, c, d)) >>
        Id.map(x => m.join(x, d), commute(b, c)) >> m.assoc(c, b, d);
    m.assoc(a, b, m.join(c, d)) >> Id.map(x => m.join(a, x), inner) >>
        Id.reverse(m.assoc(a, c, m.join(b, d)))
}

## 保持单位元和二元运算的映射。第一条定律决定空积的像。
pub type Hom[A: Type@<0>, B: Type@<0>, m: Monoid[A], n: Monoid[B]] {
    pub field apply: A -> B;
    pub field unit: apply(m.unit) ~= n.unit;
    pub field join: (x: A, y: A) -> (apply(m.join(x, y)) ~= n.join(apply(x), apply(y)));
}

pub fn identity[A: Type@<0>](m: Monoid[A]) -> Hom[A, A, m, m] {
    Hom[A, A, m, m] {
        apply: x => x, unit: refl(m.unit), join: (x, y) => refl(m.join(x, y))
    }
}

pub fn compose[
    A: Type@<0>, B: Type@<0>, C: Type@<0>, m: Monoid[A], n: Monoid[B], p: Monoid[C]
](g: Hom[B, C, n, p], f: Hom[A, B, m, n]) -> Hom[A, C, m, p] {
    Hom[A, C, m, p] {
        apply: x => g.apply(f.apply(x)),
        unit: Id.map(g.apply, f.unit) >> g.unit,
        join: (x, y) => Id.map(g.apply, f.join(x, y)) >> g.join(f.apply(x), f.apply(y))
    }
}

## 群结构：在已有幺半群上给出每个元素的左逆。右逆律可以推得。
pub type Inverses[A: Type@<0>, m: Monoid[A]] {
    pub field inv: A -> A;
    pub field left: (x: A) -> (m.join(inv(x), x) ~= m.unit);
}

fn undo[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A, y: A) -> (
    m.join(g.inv(x), m.join(x, y)) ~= y
) {
    Id.reverse(m.assoc(g.inv(x), x, y)) >> Id.map(t => m.join(t, y), g.left(x)) >> m.left(y)
}

pub fn cancel_left[A: Type@<0>, m: Monoid[A]](
    g: Inverses[A, m], x: A, y: A, z: A, same: m.join(x, y) ~= m.join(x, z)
) -> (y ~= z) {
    Id.reverse(undo(g, x, y)) >> Id.map(t => m.join(g.inv(x), t), same) >> undo(g, x, z)
}

pub fn right_inverse[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A) -> (m.join(x, g.inv(x)) ~= m.unit) {
    cancel_left(g, g.inv(x), m.join(x, g.inv(x)), m.unit, undo(g, x, g.inv(x)) >> Id.reverse(m.right(g.inv(x))))
}

pub fn cancel_right[A: Type@<0>, m: Monoid[A]](
    g: Inverses[A, m], x: A, y: A, z: A, same: m.join(y, x) ~= m.join(z, x)
) -> (y ~= z) {
    let remove = (a: A) => m.assoc(a, x, g.inv(x)) >>
        Id.map(t => m.join(a, t), right_inverse(g, x)) >> m.right(a);
    Id.reverse(remove(y)) >> Id.map(t => m.join(t, g.inv(x)), same) >> remove(z)
}

## 右逆等于已知的左逆。
pub fn inverse_unique[A: Type@<0>, m: Monoid[A]](
    g: Inverses[A, m], x: A, y: A, right: m.join(x, y) ~= m.unit
) -> (y ~= g.inv(x)) {
    cancel_left(g, x, y, g.inv(x), right >> Id.reverse(right_inverse(g, x)))
}

pub fn inverse_inverse[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A) -> (g.inv(g.inv(x)) ~= x) {
    Id.reverse(inverse_unique(g, g.inv(x), x, g.left(x)))
}

pub fn map_inverse[A: Type@<0>, B: Type@<0>, m: Monoid[A], n: Monoid[B]](
    f: Hom[A, B, m, n], g: Inverses[A, m], h: Inverses[B, n], x: A
) -> (f.apply(g.inv(x)) ~= h.inv(f.apply(x))) {
    let right = Id.reverse(f.join(x, g.inv(x))) >> Id.map(f.apply, right_inverse(g, x)) >> f.unit;
    inverse_unique(h, f.apply(x), f.apply(g.inv(x)), right)
}

fn cons[A: Type@<0>](x: A, xs: List[A]) -> List[A] { List[A].Item { value: x, rest: xs } }

fn append_empty[A: Type@<0>](xs: List[A]) -> (List.append(xs, []) ~= xs) {
    List.induct[A](ys => List.append(ys, []) ~= ys, refl(List[A].Empty {}),
        (x, _, ih) => Id.map(t => cons(x, t), ih), xs)
}

fn append_assoc[A: Type@<0>](xs: List[A], ys: List[A], zs: List[A]) -> (
    List.append(List.append(xs, ys), zs) ~= List.append(xs, List.append(ys, zs))
) {
    List.induct[A](ws => List.append(List.append(ws, ys), zs) ~= List.append(ws, List.append(ys, zs)),
        refl(List.append(ys, zs)), (x, _, ih) => Id.map(t => cons(x, t), ih), xs)
}

## 从左到右拼接。与加法不同，交换两段通常会改变结果。
pub fn lists[A: Type@<0>]() -> Monoid[List[A]] {
    Monoid[List[A]] {
        unit: [], join: List.append[A], left: xs => refl(xs),
        right: xs => append_empty(xs), assoc: (xs, ys, zs) => append_assoc(xs, ys, zs)
    }
}

fn test_order() -> Bool {
    let m = lists[Bool]();
    let xs = m.join([false], [true]);
    match xs {
        List.Item { value: Bool.False {}, rest: List.Item { value: Bool.True {}, rest: List.Empty {} } } => true,
        _ => false
    }
}
