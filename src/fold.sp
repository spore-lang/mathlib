@doc.module("Ordered products in a monoid. Only laws that rearrange factors require commutativity.")

import equality;
import finite;
import monoid;
import selection;

infixr:30 ">>" = Id.compose;

## Combines the values of `f` in list order, counting every occurrence. The empty product is `m.unit`.
pub open fn product[A: Type@<0>, M: Type@<0>](m: monoid.Monoid[M], xs: List[A], f: A -> M) -> M {
    List.induct[A](_ => M, m.unit, (x, _, rest) => m.join(f(x), rest), xs)
}

fn cons[I: Type@<0>](x: I, tail: List[I]) -> List[I] { List[I].Item { value: x, rest: tail } }

## Evidence for each entry of `xs`, stored as a nested pair in list order.
## The empty list requires only `Unit`. Repeated values can have different witnesses.
pub open fn All[I: Type@<0>](xs: List[I], p: I -> Type@<0>) -> Type@<0> {
    List.induct[I](_ => Type@<0>, Unit, (i, _, rest) => finite.Pair[p(i), rest], xs)
}

# Keep this traversal separate from closed_tail: a pivot witness can itself
# use closed, which otherwise gives a false callback cycle on alpha.2.
open fn prove_tail[I: Type@<0>](
    xs: List[I], p: I -> Type@<0>, member: (i: I, h: finite.Member[I, xs, i]) -> p(i),
    before: List[I], ys: List[I], split: xs ~= List.append(before, ys)
) -> All(ys, p) {
    match ys {
        List.Empty {} => (),
        List.Item { value: let i, rest: let tail } => {
            let at = finite.Member[I, xs, i] { before: before, after: tail, split: split };
            let suffix = split >> Id.reverse(monoid.lists[I]().assoc(before, [i], tail));
            finite.pair(member(i, at), prove_tail(xs, p, member, List.append(before, [i]), tail, suffix))
        }
    }
}

## Builds evidence for the entire list from a witness at each occurrence.
pub open fn prove_all[I: Type@<0>](
    xs: List[I], p: I -> Type@<0>, member: (i: I, h: finite.Member[I, xs, i]) -> p(i)
) -> All(xs, p) {
    prove_tail(xs, p, member, List[I].Empty {}, xs, refl(xs))
}

open fn fetch[I: Type@<0>](
    p: I -> Type@<0>, before: List[I], x: I, after: List[I], all: All(List.append(before, cons(x, after)), p)
) -> p(x) {
    match before {
        List.Empty {} => {
            let head: finite.Pair[p(x), All(after, p)] = all;
            head.fst
        },
        List.Item { value: let y, rest: let ys } => {
            let data: finite.Pair[p(y), All(List.append(ys, cons(x, after)), p)] = all;
            fetch(p, ys, x, after, data.snd)
        }
    }
}

open fn move[I: Type@<0>, xs: List[I], ys: List[I]](
    p: I -> Type@<0>, eq: xs ~= ys, data: All(xs, p)
) -> All(ys, p) { Id.transport(zs => All(zs, p), eq, data) }

## Looks up the witness at precisely the occurrence specified by `h`, without comparing values.
pub open fn use_all[I: Type@<0>, xs: List[I], x: I](p: I -> Type@<0>, all: All(xs, p), h: finite.Member[I, xs, x]) -> p(x) {
    fetch(p, h.before, x, h.after, move[I, xs, List.append(h.before, cons(x, h.after))](p, h.split, all))
}

fn table[I: Type@<0>](xs: List[I], p: I -> Type@<0>, choose: (i: I) -> p(i)) -> All(xs, p) {
    List.induct[I](ys => All(ys, p), (), (i, _, rest) => finite.pair(choose(i), rest), xs)
}

fn lookup[I: Type@<0>](
    xs: finite.Enumeration[I], d: equality.Decidable[I], p: I -> Type@<0>, data: All(xs.rows, p)
) -> (i: I) -> p(i) {
    i => use_all(p, data, equality.member(d, xs, i))
}

## Stores one witness per index of a complete enumeration, in list order.
## Lookup uses decidable equality to find the entry without calling `choose` again.
pub fn tabulate[I: Type@<0>](
    xs: finite.Enumeration[I], d: equality.Decidable[I], p: I -> Type@<0>, choose: (i: I) -> p(i)
) -> (i: I) -> p(i) {
    lookup(xs, d, p, table(xs.rows, p, choose))
}

fn table_step[I: Type@<0>](
    p: I -> Type@<0>, choose: (i: I) -> p(i), i: I, xs: List[I], ys: List[I]
) -> (table(List.append(cons(i, xs), ys), p, choose) ~=
    finite.pair(choose(i), table(List.append(xs, ys), p, choose))) {
        refl(finite.pair(choose(i), table(List.append(xs, ys), p, choose)))
    }

fn fetch_table[I: Type@<0>](
    p: I -> Type@<0>, choose: (i: I) -> p(i), before: List[I], x: I, after: List[I]
) -> (fetch(p, before, x, after, table(List.append(before, cons(x, after)), p, choose)) ~= choose(x)) {
    List.induct[I](
        ys => fetch(p, ys, x, after, table(List.append(ys, cons(x, after)), p, choose)) ~= choose(x),
        refl(choose(x)), (i, ys, ih) =>
            Id.map(t => fetch(p, cons(i, ys), x, after, t), table_step(p, choose, i, ys, cons(x, after))) >>
            ih, before)
}

## Lookup returns the chosen witness itself, even when the type at an index has several inhabitants.
pub fn tabulate_at[I: Type@<0>](
    xs: finite.Enumeration[I], d: equality.Decidable[I], p: I -> Type@<0>, choose: (i: I) -> p(i), x: I
) -> (tabulate(xs, d, p, choose)(x) ~= choose(x)) {
    let h = equality.member(d, xs, x);
    let ys = List.append(h.before, cons(x, h.after));
    let same = Id.induct[List[I], xs.rows, ys](
        [zs] => e => move(p, e, table(xs.rows, p, choose)) ~= table(zs, p, choose),
        refl(table(xs.rows, p, choose)), h.split);
    Id.map(t => fetch(p, h.before, x, h.after, t), same) >> fetch_table(p, choose, h.before, x, h.after)
}

# Keep the membership callback fixed while the prefix grows. Passing a new callback
# into each recursive call causes a spurious purity cycle on Spore alpha.2.
fn closed_tail[I: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], contains: M -> Type@<0>, unit: contains(m.unit),
    join: (x: M, y: M, hx: contains(x), hy: contains(y)) -> contains(m.join(x, y)),
    xs: List[I], f: I -> M, member: (i: I, h: finite.Member[I, xs, i]) -> contains(f(i)),
    before: List[I], ys: List[I], split: xs ~= List.append(before, ys)
) -> contains(product(m, ys, f)) {
    match ys {
        List.Empty {} => unit,
        List.Item { value: let i, rest: let tail } => {
            let found = finite.Member[I, xs, i] { before: before, after: tail, split: split };
            let suffix = split >> Id.reverse(monoid.lists[I]().assoc(before, [i], tail));
            let rest = closed_tail(m, contains, unit, join, xs, f, member, List.append(before, [i]), tail, suffix);
            join(f(i), product(m, tail, f), member(i, found), rest)
        }
    }
}

## A predicate containing the identity and closed under multiplication holds for the whole product
## if it holds for each listed factor. Only occurrences in `xs` need evidence.
pub fn closed[I: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], contains: M -> Type@<0>, unit: contains(m.unit),
    join: (x: M, y: M, hx: contains(x), hy: contains(y)) -> contains(m.join(x, y)),
    xs: List[I], f: I -> M, member: (i: I, h: finite.Member[I, xs, i]) -> contains(f(i))
) -> contains(product(m, xs, f)) {
    closed_tail(m, contains, unit, join, xs, f, member, List[I].Empty {}, xs, refl(xs))
}

## Replaces the factors of an ordered product using pointwise equalities.
pub fn congr[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], f: A -> M, g: A -> M, same: (x: A) -> (f(x) ~= g(x))
) -> (product(m, xs, f) ~= product(m, xs, g)) {
    List.induct[A](ys => product(m, ys, f) ~= product(m, ys, g), refl(m.unit),
        (x, tail, ih) => Id.map(t => m.join(f(x), t), ih) >>
            Id.map(v => m.join(v, product(m, tail, g)), same(x)), xs)
}

fn no_hit(b: Bool, n: Nat, none: (if b { finite.next(n) } else { n }) ~= finite.zero) -> (b ~= false) {
    match b {
        Bool.False {} => refl(false),
        Bool.True {} => Id.reverse(Id.map(k => k <= finite.zero, none))
    }
}

## Factors may differ wherever `p` holds if the list contains no such entries.
pub fn congr_off[I: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[I], f: I -> M, g: I -> M, p: I -> Bool, none: finite.count(xs, p) ~= finite.zero,
    same: (i: I, miss: p(i) ~= false) -> (f(i) ~= g(i))
) -> (product(m, xs, f) ~= product(m, xs, g)) {
    match xs {
        List.Empty {} => refl(m.unit),
        List.Item { value: let i, rest: let tail } => {
            let n = finite.count(tail, p);
            let miss = no_hit(p(i), n, none);
            let rest = Id.reverse(Id.map(b => if b { finite.next(n) } else { n }, miss)) >> none;
            Id.map(t => m.join(f(i), t), congr_off(m, tail, f, g, p, rest, same)) >>
                Id.map(t => m.join(t, product(m, tail, g)), same(i, miss))
        }
    }
}

## A product of identity elements is the identity, regardless of list length.
pub fn unit[A: Type@<0>, M: Type@<0>](m: monoid.Monoid[M], xs: List[A]) -> (
    product(m, xs, _ => m.unit) ~= m.unit
) {
    List.induct[A](ys => product(m, ys, _ => m.unit) ~= m.unit, refl(m.unit),
        (_, _, ih) => Id.map(t => m.join(m.unit, t), ih) >> m.left(m.unit), xs)
}

## Splits a product at a list concatenation without reordering factors or assuming commutativity.
pub fn append[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], ys: List[A], f: A -> M
) -> (product(m, List.append(xs, ys), f) ~= m.join(product(m, xs, f), product(m, ys, f))) {
    let right = product(m, ys, f);
    List.induct[A](zs => product(m, List.append(zs, ys), f) ~= m.join(product(m, zs, f), right),
        Id.reverse(m.left(right)),
        (x, tail, ih) => Id.map(t => m.join(f(x), t), ih) >>
            Id.reverse(m.assoc(f(x), product(m, tail, f), right)), xs)
}

## Drops one witnessed occurrence whose factor is the identity. No reordering is involved.
pub fn erase_unit[A: Type@<0>, M: Type@<0>, xs: List[A], x: A](
    m: monoid.Monoid[M], h: finite.Member[A, xs, x], f: A -> M, unit: f(x) ~= m.unit
) -> (product(m, xs, f) ~= product(m, finite.erase(h), f)) {
    let tail = List[A].Item { value: x, rest: h.after };
    let rest = product(m, h.after, f);
    Id.map(ys => product(m, ys, f), h.split) >> append(m, h.before, tail, f) >>
        Id.map(t => m.join(product(m, h.before, f), t), Id.map(y => m.join(y, rest), unit) >> m.left(rest)) >>
        Id.reverse(append(m, h.before, h.after, f))
}

## Taking the product of `g` over the image under `f` amounts to using `g(f(x))` on the original list.
pub fn image[A: Type@<0>, B: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], f: A -> B, g: B -> M
) -> (product(m, finite.image(xs, f), g) ~= product(m, xs, x => g(f(x)))) {
    List.induct[A](ys => product(m, finite.image(ys, f), g) ~= product(m, ys, x => g(f(x))),
        refl(m.unit), (x, _, ih) => Id.map(t => m.join(g(f(x)), t), ih), xs)
}

## Splits an ordered product over a disjoint union into the left product followed by the right.
## Neither commutativity nor an equality test on the indices is needed.
pub fn either[A: Type@<0>, B: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: finite.Enumeration[A], ys: finite.Enumeration[B], f: Either[A, B] -> M
) -> (product(m, finite.either(xs, ys).rows, f) ~=
    m.join(product(m, xs.rows, x => f(finite.left[A, B](x))), product(m, ys.rows, y => f(finite.right[A, B](y))))) {
        let l = finite.left[A, B];
        let r = finite.right[A, B];
        let a = finite.image(xs.rows, l);
        let b = finite.image(ys.rows, r);
        append(m, a, b, f) >> Id.map(t => m.join(t, product(m, b, f)), image(m, xs.rows, l, f)) >>
            Id.map(t => m.join(product(m, xs.rows, x => f(l(x))), t), image(m, ys.rows, r, f))
    }

## A monoid homomorphism preserves ordered products, including the empty product.
pub fn map[
    A: Type@<0>, M: Type@<0>, N: Type@<0>, m: monoid.Monoid[M], n: monoid.Monoid[N]
](h: monoid.Hom[M, N, m, n], xs: List[A], f: A -> M) -> (
    h.apply(product(m, xs, f)) ~= product(n, xs, x => h.apply(f(x)))
) {
    List.induct[A](ys => h.apply(product(m, ys, f)) ~= product(n, ys, x => h.apply(f(x))), h.unit,
        (x, tail, ih) => h.join(f(x), product(m, tail, f)) >>
            Id.map(t => n.join(h.apply(f(x)), t), ih), xs)
}

## Extends `f` to a homomorphism from list concatenation to `m` by multiplying the images in order.
pub open fn extend[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], f: A -> M
) -> monoid.Hom[List[A], M, monoid.lists[A](), m] {
    monoid.Hom[List[A], M, monoid.lists[A](), m] {
        apply: xs => product(m, xs, f),
        unit: refl(m.unit),
        join: (xs, ys) => append(m, xs, ys, f)
    }
}

## The extension applied to `[x]` returns `f(x)`.
pub fn extend_single[A: Type@<0>, M: Type@<0>](m: monoid.Monoid[M], f: A -> M, x: A) -> (
    extend(m, f).apply([x]) ~= f(x)
) {
    m.right(f(x))
}

## A homomorphism agreeing with `f` on singletons agrees with `extend` on each list.
## This pointwise uniqueness does not require function extensionality.
pub fn unique[A: Type@<0>, M: Type@<0>, m: monoid.Monoid[M]](
    f: A -> M, h: monoid.Hom[List[A], M, monoid.lists[A](), m],
    agrees: (x: A) -> (h.apply([x]) ~= f(x)), xs: List[A]
) -> (h.apply(xs) ~= extend(m, f).apply(xs)) {
    List.induct[A](ys => h.apply(ys) ~= product(m, ys, f), h.unit,
        (x, tail, ih) => h.join([x], tail) >>
            Id.map(v => m.join(v, h.apply(tail)), agrees(x)) >>
            Id.map(t => m.join(f(x), t), ih), xs)
}

## In a commutative monoid, two products over the same list can be multiplied
## by first multiplying corresponding factors, then taking a single product.
pub fn pointwise[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], commute: monoid.Commutative(m), xs: List[A], f: A -> M, g: A -> M
) -> (m.join(product(m, xs, f), product(m, xs, g)) ~= product(m, xs, x => m.join(f(x), g(x)))) {
    List.induct[A](ys => m.join(product(m, ys, f), product(m, ys, g)) ~= product(m, ys, x => m.join(f(x), g(x))),
        m.left(m.unit),
        (x, tail, ih) => monoid.interchange(m, commute, f(x), product(m, tail, f), g(x), product(m, tail, g)) >>
            Id.map(t => m.join(m.join(f(x), g(x)), t), ih), xs)
}

# Keep this induction separate from product and List.append's fold_right.
# On alpha.2 their callbacks can otherwise form a false cycle through finite.product.
open fn inner[A: Type@<0>, M: Type@<0>](m: monoid.Monoid[M], xs: List[A], f: A -> M) -> M {
    List.induct[A](_ => M, m.unit, (x, _, rest) => m.join(f(x), rest), xs)
}

## Takes each row product over `ys`, then combines the rows in `xs` order.
## Either list may be empty or contain repeats.
pub open fn rectangle[A: Type@<0>, B: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], ys: List[B], f: (A, B) -> M
) -> M {
    product(m, xs, x => inner(m, ys, y => f(x, y)))
}

## Switching from row order to column order preserves a commutative product.
## No equality test on indices is needed.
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

## Replaces each row product by `g(x)` given a proof for every row `x`.
## It suffices to compare row values, not the functions that compute them.
pub fn rows[A: Type@<0>, B: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], ys: List[B], f: (A, B) -> M, g: A -> M,
    same: (x: A) -> (product(m, ys, y => f(x, y)) ~= g(x))
) -> (rectangle(m, xs, ys, f) ~= product(m, xs, g)) {
    # A row proof can itself use congr. Calling it again here creates a false cycle on alpha.2.
    List.induct[A](zs => rectangle(m, zs, ys, f) ~= product(m, zs, g), refl(m.unit),
        (x, tail, ih) => Id.map(t => m.join(inner(m, ys, y => f(x, y)), t), ih) >>
            Id.map(v => m.join(v, product(m, tail, g)), same(x)), xs)
}

fn skip[M: Type@<0>](m: monoid.Monoid[M], hit: Bool, x: M, t: M) -> (
    m.join(if hit { x } else { m.unit }, t) ~= (if hit { m.join(x, t) } else { t })
) {
    match hit { Bool.True {} => refl(m.join(x, t)), Bool.False {} => m.left(t) }
}

# 单独归纳，避免 alpha.2 混合从不同证明传给 congr 的回调。
## Rewrites a product as `selection.mix` when `term` gives the selected value on a hit
## and the identity on a miss. A pointwise proof suffices, even for terms not written as a conditional.
pub fn select_eq[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], term: A -> M, f: A -> M, hit: A -> Bool,
    same: (x: A) -> (term(x) ~= (if hit(x) { f(x) } else { m.unit }))
) -> (product(m, xs, term) ~= selection.mix(xs, selection.from_monoid(m), f, hit)) {
    let picked = (ys: List[A]) => selection.mix(ys, selection.from_monoid(m), f, hit);
    List.induct[A](ys => product(m, ys, term) ~= picked(ys), refl(m.unit),
        (x, tail, ih) => Id.map(t => m.join(term(x), t), ih) >>
            Id.map(a => m.join(a, picked(tail)), same(x)) >> skip(m, hit(x), f(x), picked(tail)), xs)
}

## Replacing unselected factors by the identity has the same effect as skipping them in `selection.mix`.
pub fn select[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: List[A], f: A -> M, hit: A -> Bool
) -> (product(m, xs, x => if hit(x) { f(x) } else { m.unit }) ~= selection.mix(xs, selection.from_monoid(m), f, hit)) {
    let term = (x: A) => if hit(x) { f(x) } else { m.unit };
    select_eq(m, xs, term, f, hit, x => refl(term(x)))
}

## If `p` singles out `j`, replacing all other factors by the identity gives `f(j)`.
## No equality test between arbitrary indices is needed.
pub fn single[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], xs: finite.Enumeration[A], f: A -> M, j: A, p: A -> Bool,
    hit: p(j) ~= true, only: (i: A) -> (p(i) ~= true) -> (i ~= j)
) -> (product(m, xs.rows, i => if p(i) { f(i) } else { m.unit }) ~= f(j)) {
    select(m, xs.rows, f, p) >>
        selection.read_back(xs.rows, selection.from_monoid(m), f, p, j, only, xs.once(j, p, hit, only))
}

fn test_either_order() -> Bool {
    let f = finite.concat[Unit, Bool, List[Bool]](_ => [true], b => [b]);
    match product(monoid.lists[Bool](), finite.either(finite.unit, finite.bits).rows, f) {
        List.Item { value: Bool.True {}, rest: List.Item { value: Bool.False {},
            rest: List.Item { value: Bool.True {}, rest: List.Empty {} } } } => true,
        _ => false
    }
}

fn test_tabulate() -> Bool {
    let xs = finite.bits;
    let at = tabulate(xs, equality.bits, i => finite.Member[Bool, xs.rows, i],
        i => equality.member(equality.bits, xs, i));
    if finite.size(at(true).before) == finite.one { finite.size(at(false).after) == finite.one } else { false }
}

fn test_repeated_witness() -> Bool {
    let xs = [true, false, true];
    let p = (_: Bool) => Nat;
    let positions = prove_all(xs, p, (_, h) => finite.size(h.before));
    let last = finite.later(true, finite.later(false, finite.here(true, List[Bool].Empty {})));
    if use_all(p, positions, finite.here(true, [false, true])) == finite.zero {
        use_all(p, positions, last) == finite.next(finite.one)
    } else { false }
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
