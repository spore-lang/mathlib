@doc.module("Regrouping finite products by multiplicity and changing indices along isomorphisms.")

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

## Builds a `finite.Enumeration` by checking one equality test per value.
## The caller need not prove the count separately for every identifying predicate.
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

## Combines one copy of `f(j)` for each occurrence of `j`. An absent value contributes the identity.
pub fn bucket[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], d: equality.Decidable[A], xs: List[A], f: A -> M, j: A
) -> M {
    let n = finite.count(xs, i => d.same(i, j));
    selection.copies(selection.from_monoid(m), n, f(j))
}

## Regroups a commutative product by value, using one `bucket` per entry of `keys`.
## Only `keys` must be a complete enumeration. The input `xs` may repeat or omit values.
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

## Given an enumeration and decidable equality, two lists with the same multiplicity
## for each value give equal commutative products. Equal lengths alone do not suffice.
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

## A commutative product is independent of the enumeration when equality on the index type is decidable.
pub fn product[A: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], commute: monoid.Commutative(m), d: equality.Decidable[A],
    xs: finite.Enumeration[A], ys: finite.Enumeration[A], f: A -> M
) -> (fold.product(m, xs.rows, f) ~= fold.product(m, ys.rows, f)) {
    let once = (zs: finite.Enumeration[A], j: A) =>
        zs.once(j, i => d.same(i, j), d.diagonal(j), i => d.reflects(i, j));
    same_counts(m, commute, d, ys, xs.rows, ys.rows, f, j => once(xs, j) >> Id.reverse(once(ys, j)))
}

## Changes indices along `e` in a commutative product. The two enumerations can be chosen independently.
pub fn product_iso[A: Type@<0>, B: Type@<0>, M: Type@<0>](
    m: monoid.Monoid[M], commute: monoid.Commutative(m), d: equality.Decidable[A],
    e: finite.Iso[A, B], xs: finite.Enumeration[A], ys: finite.Enumeration[B], f: B -> M
) -> (fold.product(m, xs.rows, x => f(e.pack(x))) ~= fold.product(m, ys.rows, f)) {
    let term = (x: A) => f(e.pack(x));
    product(m, commute, d, xs, finite.pull(e, ys), term) >>
        fold.image(m, ys.rows, e.open, term) >>
        fold.congr(m, ys.rows, y => term(e.open(y)), f, y => Id.map(f, e.total(y)))
}

## Relates `fold.product` for natural addition to `finite.sum`.
## The former adds the current term on the left, the latter on the right.
pub fn fold_sum[A: Type@<0>](xs: List[A], f: A -> Nat) -> (
    fold.product(measure.addition, xs, f) ~= finite.sum(xs, f)
) {
    List.induct[A](ys => fold.product(measure.addition, ys, f) ~= finite.sum(ys, f), refl(finite.zero),
        (x, tail, ih) => Id.map(t => f(x) + t, ih) >> measure.swap(f(x), finite.sum(tail, f)), xs)
}

## Natural-number weights have the same sum on any two enumerations of a type with decidable equality.
pub fn sum[A: Type@<0>](
    d: equality.Decidable[A], xs: finite.Enumeration[A], ys: finite.Enumeration[A], f: A -> Nat
) -> (finite.sum(xs.rows, f) ~= finite.sum(ys.rows, f)) {
    Id.reverse(fold_sum(xs.rows, f)) >> product(measure.addition, measure.swap, d, xs, ys, f) >> fold_sum(ys.rows, f)
}

## Sums a weight on the target enumeration by applying `e.pack` before weighing each source index.
pub fn sum_iso[A: Type@<0>, B: Type@<0>](
    d: equality.Decidable[A], e: finite.Iso[A, B], xs: finite.Enumeration[A], ys: finite.Enumeration[B], f: B -> Nat
) -> (finite.sum(xs.rows, x => f(e.pack(x))) ~= finite.sum(ys.rows, f)) {
    Id.reverse(fold_sum(xs.rows, x => f(e.pack(x)))) >>
        product_iso(measure.addition, measure.swap, d, e, xs, ys, f) >> fold_sum(ys.rows, f)
}

## A Boolean test has the same number of matches on any two enumerations with decidable index equality.
pub fn count[A: Type@<0>](
    d: equality.Decidable[A], xs: finite.Enumeration[A], ys: finite.Enumeration[A], p: A -> Bool
) -> (finite.count(xs.rows, p) ~= finite.count(ys.rows, p)) {
    Id.reverse(finite.sum_indicator(xs.rows, p)) >>
        sum(d, xs, ys, x => if p(x) { finite.one } else { finite.zero }) >>
        finite.sum_indicator(ys.rows, p)
}

## Any two enumerations of the same type with decidable equality have the same length.
pub fn size[A: Type@<0>](
    d: equality.Decidable[A], xs: finite.Enumeration[A], ys: finite.Enumeration[A]
) -> (finite.size(xs.rows) ~= finite.size(ys.rows)) {
    count(d, xs, ys, _ => true)
}

## Isomorphic types have equally long enumerations given decidable equality on the source type.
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
