@doc.module("Finite enumerations, membership witnesses, and natural-number sums over lists.")

infixr:30 ">>" = Id.compose;

## An ordered pair whose components may have different types.
pub type Pair[A: Type@<0>, B: Type@<0>] {
    ## The first component.
    pub field fst: A;
    ## The second component.
    pub field snd: B;
}

## Constructs the pair with first component `x` and second component `y`.
pub open fn pair[A: Type@<0>, B: Type@<0>](x: A, y: B) -> Pair[A, B] {
    Pair[A, B] { fst: x, snd: y }
}

## Proves two pairs equal from equalities of their corresponding components.
pub fn pair_equal[A: Type@<0>, B: Type@<0>](
    x: Pair[A, B], y: Pair[A, B], first: x.fst ~= y.fst, second: x.snd ~= y.snd
) -> (x ~= y) {
    Id.map(a => pair(a, x.snd), first) >> Id.map(b => pair(y.fst, b), second)
}

## A bijection between `A` and `B`, with explicit maps and proofs of both round trips.
pub type Iso[A: Type@<0>, B: Type@<0>] {
    ## Maps a value from `A` to `B`.
    pub field pack: A -> B;
    ## Maps a value from `B` back to `A`.
    pub field open: B -> A;
    ## Opening a packed value recovers the original input in `A`.
    pub field restore: (a: A) -> (open(pack(a)) ~= a);
    ## Packing an opened value recovers the original input in `B`.
    pub field total: (b: B) -> (pack(open(b)) ~= b);
}

## The isomorphism that leaves each value unchanged in both directions.
pub fn identity[A: Type@<0>]() -> Iso[A, A] {
    Iso[A, A] { pack: x => x, open: x => x, restore: x => refl(x), total: x => refl(x) }
}

## Reverses an isomorphism by exchanging its two maps and their round-trip proofs.
pub fn inverse[A: Type@<0>, B: Type@<0>](e: Iso[A, B]) -> Iso[B, A] {
    Iso[B, A] { pack: e.open, open: e.pack, restore: e.total, total: e.restore }
}

## Applies `f` first and `g` second. The inverse applies their inverses in reverse order.
pub fn compose[A: Type@<0>, B: Type@<0>, C: Type@<0>](g: Iso[B, C], f: Iso[A, B]) -> Iso[A, C] {
    Iso[A, C] {
        pack: x => g.pack(f.pack(x)),
        open: z => f.open(g.open(z)),
        restore: x => Id.map(f.open, g.restore(f.pack(x))) >> f.restore(x),
        total: z => Id.map(g.pack, f.total(g.open(z))) >> g.total(z)
    }
}

## Exchanges the components of a pair. Swapping again is the inverse.
pub fn swap[A: Type@<0>, B: Type@<0>]() -> Iso[Pair[A, B], Pair[B, A]] {
    Iso[Pair[A, B], Pair[B, A]] {
        pack: p => pair(p.snd, p.fst), open: p => pair(p.snd, p.fst),
        restore: p => refl(p), total: p => refl(p)
    }
}

## The natural number zero, used for empty counts and sums.
pub open static zero: Nat = Nat.Zero {};

## Returns the successor of `n`.
pub open fn next(n: Nat) -> Nat { Nat.Succ { previous: n } }

## The natural number one, used to express a unique match.
pub open static one = next(zero);

## Counts the occurrences in `xs` that satisfy `p`. Repeated matches count separately.
pub open fn count[A: Type@<0>](xs: List[A], p: A -> Bool) -> Nat {
    List.induct[A](_ => Nat, zero, (x, _, n) => if p(x) { next(n) } else { n }, xs)
}

## Every test that singles out a value must succeed exactly once on this list.
## No equality test is required. If one is available, see `reindex.enumerate`.
pub type Enumeration[A: Type@<0>] {
    ## The entries in enumeration order.
    pub field rows: List[A];
    ## If `p` accepts `j` and every accepted value equals `j`, then exactly one list entry passes.
    pub field once: (
        j: A, p: A -> Bool, hit: p(j) ~= true, only: (i: A) -> (p(i) ~= true) -> (i ~= j)
    ) -> (count(rows, p) ~= one);
}

## An injection with a test for each image point. Equality on all of `B` need not be decidable.
pub type Embedding[A: Type@<0>, B: Type@<0>] {
    ## The target index selected by each source index.
    pub field at: A -> B;
    ## Tests whether `y` is the image of `x`.
    pub field test: (A, B) -> Bool;
    ## The test accepts the selected index.
    pub field hit: (x: A) -> (test(x, at(x)) ~= true);
    ## Every index accepted for `x` equals `at(x)`.
    pub field only: (x: A, y: B) -> (test(x, y) ~= true) -> (y ~= at(x));
    ## Source indices that select the same target index are equal.
    pub field injective: (x: A, z: A) -> (at(x) ~= at(z)) -> (x ~= z);
}

## Enumerates `Empty` with the empty list.
pub open static empty = Enumeration[Empty] {
    rows: [],
    once: (j, _, _, _) => match j {}
};

## Enumerates `Unit` by listing `()` once.
pub open static unit = Enumeration[Unit] {
    rows: [()],
    once: (j, p, hit, _) => {
        let same = Unit.induct(x => () ~= x, refl(()), j);
        Id.map(b => if b { one } else { zero }, Id.map(p, same) >> hit)
    }
};

fn contradict[A: Type@<0>](bad: false ~= true) -> A {
    Id.transport[Bool, false, true](b => if b { A } else { Unit }, bad, ())
}

fn off(p: Bool, impossible: (p ~= true) -> (false ~= true)) -> (p ~= false) {
    match p {
        Bool.False {} => refl(false),
        Bool.True {} => contradict(impossible(refl(true)))
    }
}

## Enumerates the Boolean values in the order `[false, true]`.
pub open static bits = Enumeration[Bool] {
    rows: [false, true],
    once: (j, p, hit, only) => {
        let tally = (a: Bool, b: Bool) => {
            let n = if b { one } else { zero };
            if a { next(n) } else { n }
        };
        match j {
            Bool.False {} => {
                let miss = off(p(true), h => Id.reverse(only(true)(h)));
                Id.map(a => tally(a, p(true)), hit) >> Id.map(b => tally(true, b), miss)
            },
            Bool.True {} => {
                let miss = off(p(false), only(false));
                Id.map(a => tally(a, p(true)), miss) >> Id.map(b => tally(false, b), hit)
            }
        }
    }
};

## Applies `f` to each list entry in order. Equal images are not merged.
pub open fn image[A: Type@<0>, B: Type@<0>](xs: List[A], f: A -> B) -> List[B] {
    List.induct[A](_ => List[B], [], (x, _, tail) => List[B].Item { value: f(x), rest: tail }, xs)
}

fn count_image[A: Type@<0>, B: Type@<0>](
    xs: List[A], f: A -> B, p: B -> Bool
) -> (count(image(xs, f), p) ~= count(xs, x => p(f(x)))) {
    List.induct[A](ys => count(image(ys, f), p) ~= count(ys, x => p(f(x))), refl(zero),
        (x, _, ih) => Id.map(n => if p(f(x)) { next(n) } else { n }, ih), xs)
}

## Applies `e.open` to each entry of an enumeration of `B` to enumerate `A` in the same order.
## Both inverse laws ensure that each identifying test still succeeds exactly once.
pub open fn pull[A: Type@<0>, B: Type@<0>](e: Iso[A, B], ys: Enumeration[B]) -> Enumeration[A] {
    Enumeration[A] {
        rows: image(ys.rows, e.open),
        once: (j, p, hit, only) => {
            let test = (b: B) => p(e.open(b));
            let yes = Id.map(p, e.restore(j)) >> hit;
            let unique = (b: B) => (h: test(b) ~= true) =>
                Id.reverse(e.total(b)) >> Id.map(e.pack, only(e.open(b))(h));
            count_image(ys.rows, e.open, p) >> ys.once(e.pack(j), test, yes, unique)
        }
    }
}

# Nat.plus 对右参数递归。把当前项放在右边，便能直接化简“加零”和“加一”。
## Sums the natural-number weights `f(x)` over all occurrences of `x` in the list. The empty sum is zero.
pub open fn sum[A: Type@<0>](xs: List[A], f: A -> Nat) -> Nat {
    List.induct[A](_ => Nat, zero, (x, _, tail) => tail + f(x), xs)
}

# A wrapper around sum makes the induction step of measure.exchange ambiguous on alpha.3.
## The inner sum in a double sum. It reduces to the same expression as `sum`.
pub open fn subtotal[A: Type@<0>](xs: List[A], f: A -> Nat) -> Nat {
    List.induct[A](_ => Nat, zero, (x, _, tail) => tail + f(x), xs)
}

## Pointwise equal weights have equal sums over the same list.
pub fn same_sum[A: Type@<0>](
    xs: List[A], f: A -> Nat, g: A -> Nat, same: (x: A) -> (f(x) ~= g(x))
) -> (sum(xs, f) ~= sum(xs, g)) {
    match xs {
        List.Empty {} => refl(zero),
        List.Item { value: let x, rest: let tail } =>
            Id.map(n => n + f(x), same_sum(tail, f, g, same)) >> Id.map(n => sum(tail, g) + n, same(x))
    }
}

open fn indicator(b: Bool) -> Nat { if b { one } else { zero } }
fn add_bit(n: Nat, b: Bool) -> (n + indicator(b) ~= (if b { next(n) } else { n })) {
    match b { Bool.True {} => refl(next(n)), Bool.False {} => refl(n) }
}

## Summing one for a match and zero for a miss gives the number of matches.
pub fn sum_indicator[A: Type@<0>](xs: List[A], p: A -> Bool) -> (sum(xs, x => indicator(p(x))) ~= count(xs, p)) {
    List.induct[A](ys => sum(ys, x => indicator(p(x))) ~= count(ys, p), refl(zero),
        (x, tail, ih) => Id.map(n => n + indicator(p(x)), ih) >> add_bit(count(tail, p), p(x)), xs)
}

## Tests that agree on every input give the same count on the list.
pub fn same_count[A: Type@<0>](
    xs: List[A], p: A -> Bool, q: A -> Bool, same: (x: A) -> (p(x) ~= q(x))
) -> (count(xs, p) ~= count(xs, q)) {
    Id.reverse(sum_indicator(xs, p)) >>
        same_sum(xs, x => indicator(p(x)), x => indicator(q(x)), x => Id.map(indicator, same(x))) >>
        sum_indicator(xs, q)
}

fn take(b: Bool, n: Nat) -> Nat { if b { next(n) } else { n } }
fn commute(a: Nat, b: Nat, lit: Bool) -> (take(lit, a + b) ~= a + take(lit, b)) {
    match lit { Bool.True {} => refl(next(a + b)), Bool.False {} => refl(a + b) }
}

fn count_append[A: Type@<0>](
    xs: List[A], ys: List[A], p: A -> Bool
) -> (count(List.append(xs, ys), p) ~= count(ys, p) + count(xs, p)) {
    List.induct[A](zs => count(List.append(zs, ys), p) ~= count(ys, p) + count(zs, p),
        refl(count(ys, p)),
        (x, tail, ih) => {
            Id.map(n => take(p(x), n), ih) >> commute(count(ys, p), count(tail, p), p(x))
        }, xs)
}

## Lists all pairs in `xs` order, traversing `ys` in order for each occurrence in `xs`.
## Repeats in either list are preserved.
pub open fn pairs[A: Type@<0>, B: Type@<0>](xs: List[A], ys: List[B]) -> List[Pair[A, B]] {
    List.induct[A](_ => List[Pair[A, B]], [],
        (x, _, tail) => List.append(image(ys, y => pair(x, y)), tail), xs)
}

fn count_pairs[A: Type@<0>, B: Type@<0>](
    xs: List[A], ys: List[B], p: Pair[A, B] -> Bool
) -> (count(pairs(xs, ys), p) ~= sum(xs, x => count(ys, y => p(pair(x, y))))) {
    let row = (x: A) => count(ys, y => p(pair(x, y)));
    List.induct[A](zs => count(pairs(zs, ys), p) ~= sum(zs, row), refl(zero),
        (x, tail, ih) => {
            let f = (y: B) => pair(x, y);
            let cells = image(ys, f);
            count_append(cells, pairs(tail, ys), p) >>
                Id.map(n => n + count(cells, p), ih) >>
                Id.map(n => sum(tail, row) + n, count_image(ys, f, p))
        }, xs)
}

fn no_hits[A: Type@<0>](
    xs: List[A], p: A -> Bool, miss: (x: A) -> (p(x) ~= false)
) -> (count(xs, p) ~= zero) {
    List.induct[A](ys => count(ys, p) ~= zero, refl(zero),
        (x, tail, ih) => Id.map(b => take(b, count(tail, p)), miss(x)) >> ih, xs)
}

# 矩形中只有一格亮。只看目标所在列，就能认出唯一亮行。
fn row_count[A: Type@<0>, B: Type@<0>](
    ys: Enumeration[B], j: Pair[A, B], p: Pair[A, B] -> Bool,
    hit: p(j) ~= true, only: (i: Pair[A, B]) -> (p(i) ~= true) -> (i ~= j),
    x: A, lit: Bool, known: p(pair(x, j.snd)) ~= lit
) -> (count(ys.rows, y => p(pair(x, y))) ~= indicator(lit)) {
    let test = (y: B) => p(pair(x, y));
    match lit {
        Bool.True {} => ys.once(j.snd, test, known, y => h =>
            Id.map(i => i.snd, only(pair(x, y))(h))),
        Bool.False {} => no_hits(ys.rows, test, y => off(test(y), h => {
            let same = Id.map(i => i.fst, only(pair(x, y))(h));
            Id.reverse(known) >> Id.map(a => p(pair(a, j.snd)), same) >> hit
        }))
    }
}

## Enumerates all ordered pairs, traversing `ys` once for each entry of `xs`.
pub open fn product[A: Type@<0>, B: Type@<0>](
    xs: Enumeration[A], ys: Enumeration[B]
) -> Enumeration[Pair[A, B]] {
    Enumeration[Pair[A, B]] {
        rows: pairs(xs.rows, ys.rows),
        once: (j, p, hit, only) => {
            let lit = (x: A) => p(pair(x, j.snd));
            let tally = (x: A) => count(ys.rows, y => p(pair(x, y)));
            let rows = same_sum(xs.rows, tally, x => indicator(lit(x)),
                x => row_count(ys, j, p, hit, only, x, lit(x), refl(lit(x))));
            let unique = xs.once(j.fst, lit, hit, x => h =>
                Id.map(i => i.fst, only(pair(x, j.snd))(h)));
            count_pairs(xs.rows, ys.rows, p) >> rows >> sum_indicator(xs.rows, lit) >> unique
        }
    }
}

## Counts all entries of a list, including duplicates.
pub open fn size[A: Type@<0>](xs: List[A]) -> Nat { count(xs, _ => true) }

## Pulling an enumeration back along an isomorphism preserves its length.
pub fn pull_size[A: Type@<0>, B: Type@<0>](
    e: Iso[A, B], ys: Enumeration[B]
) -> (size(pull(e, ys).rows) ~= size(ys.rows)) {
    count_image(ys.rows, e.open, _ => true)
}

## Sums weights on a mapped list by applying the map inside the weight function instead.
pub fn sum_image[A: Type@<0>, B: Type@<0>](
    xs: List[A], f: A -> B, weight: B -> Nat
) -> (sum(image(xs, f), weight) ~= sum(xs, x => weight(f(x)))) {
    List.induct[A](ys => sum(image(ys, f), weight) ~= sum(ys, x => weight(f(x))), refl(zero),
        (x, _, ih) => Id.map(n => n + weight(f(x)), ih), xs)
}

## Rewrites a sum over the pulled-back enumeration as a sum over the original one using `e.open`.
pub fn sum_pull[A: Type@<0>, B: Type@<0>](
    e: Iso[A, B], ys: Enumeration[B], weight: A -> Nat
) -> (sum(pull(e, ys).rows, weight) ~= sum(ys.rows, y => weight(e.open(y)))) {
    sum_image(ys.rows, e.open, weight)
}

## A constant weight `n` contributes `n * size(xs)` over the whole list.
pub fn constant_sum[A: Type@<0>](xs: List[A], n: Nat) -> (sum(xs, _ => n) ~= n * size(xs)) {
    List.induct[A](ys => sum(ys, _ => n) ~= n * size(ys), refl(zero),
        (_, _, ih) => Id.map(k => k + n, ih), xs)
}

## Injects a left index into the disjoint union, even when both sides have the same type.
pub open fn left[A: Type@<0>, B: Type@<0>](x: A) -> Either[A, B] { Either[A, B].Left { value: x } }

## Injects a right index into the disjoint union.
pub open fn right[A: Type@<0>, B: Type@<0>](y: B) -> Either[A, B] { Either[A, B].Right { value: y } }

## Joins two families with a common target, keeping the two sets of indices disjoint.
pub open fn concat[A: Type@<0>, B: Type@<0>, C: Type@<0>](f: A -> C, g: B -> C) -> Either[A, B] -> C {
    i => match i {
        Either.Left { value: let x } => f(x),
        Either.Right { value: let y } => g(y)
    }
}

fn tally_either[A: Type@<0>, B: Type@<0>](
    xs: List[A], ys: List[B], p: Either[A, B] -> Bool
) -> (count(List.append(image(xs, left[A, B]), image(ys, right[A, B])), p) ~=
    count(ys, y => p(right[A, B](y))) + count(xs, x => p(left[A, B](x)))) {
        let l = image(xs, left[A, B]);
        let r = image(ys, right[A, B]);
        count_append(l, r, p) >> Id.map(n => n + count(l, p), count_image(ys, right[A, B], p)) >>
            Id.map(n => count(ys, y => p(right[A, B](y))) + n, count_image(xs, left[A, B], p))
    }

## Lists all left indices first, followed by all right indices. No equality test is required.
pub open fn either[A: Type@<0>, B: Type@<0>](xs: Enumeration[A], ys: Enumeration[B]) -> Enumeration[Either[A, B]] {
    let l = left[A, B];
    let r = right[A, B];
    let tag = concat[A, B, Bool](_ => false, _ => true);
    Enumeration[Either[A, B]] {
        rows: List.append(image(xs.rows, l), image(ys.rows, r)),
        once: (j, p, hit, only) => {
            let a = (x: A) => p(l(x));
            let b = (y: B) => p(r(y));
            let split = tally_either(xs.rows, ys.rows, p);
            match j {
                Either.Left { value: let x } => {
                    let miss = no_hits(ys.rows, b, y => off(b(y), h => Id.reverse(Id.map(tag, only(r(y))(h)))));
                    let found = xs.once(x, a, hit, i => h => Id.map(concat[A, B, A](t => t, _ => x), only(l(i))(h)));
                    split >> Id.map(n => n + count(xs.rows, a), miss) >> Id.map(n => zero + n, found)
                },
                Either.Right { value: let y } => {
                    let miss = no_hits(xs.rows, a, x => off(a(x), h => Id.map(tag, only(l(x))(h))));
                    let found = ys.once(y, b, hit, i => h => Id.map(concat[A, B, B](_ => y, t => t), only(r(i))(h)));
                    split >> Id.map(n => count(ys.rows, b) + n, miss) >> found
                }
            }
        }
    }
}

## Counts the right block plus the left block, matching the recursion of natural addition.
pub fn either_size[A: Type@<0>, B: Type@<0>](
    xs: Enumeration[A], ys: Enumeration[B]
) -> (size(either(xs, ys).rows) ~= size(ys.rows) + size(xs.rows)) {
    tally_either(xs.rows, ys.rows, _ => true)
}

## The product enumeration has `size(ys.rows) * size(xs.rows)` entries, even if one list is empty.
pub fn product_size[A: Type@<0>, B: Type@<0>](
    xs: Enumeration[A], ys: Enumeration[B]
) -> (size(product(xs, ys).rows) ~= size(ys.rows) * size(xs.rows)) {
    count_pairs(xs.rows, ys.rows, _ => true) >> constant_sum(xs.rows, size(ys.rows))
}

## Locates one occurrence of `item` in `xs` by its prefix and suffix.
## This needs neither decidable equality nor a proof that the occurrence is unique.
pub type Member[A: Type@<0>, xs: List[A], item: A] {
    ## The prefix before the chosen occurrence.
    pub field before: List[A];
    ## The suffix after the chosen occurrence.
    pub field after: List[A];
    ## Reconstructs the original list from the prefix, the chosen entry, and the suffix.
    pub field split: xs ~= List.append(before, List[A].Item { value: item, rest: after });
}

## Witnesses membership of the head of a nonempty list.
pub open fn here[A: Type@<0>](x: A, tail: List[A]) -> Member[A, List[A].Item { value: x, rest: tail }, x] {
    let xs = List[A].Item { value: x, rest: tail };
    Member[A, xs, x] { before: [], after: tail, split: refl(xs) }
}

## Preserves a membership witness when a new entry is prepended to the list.
pub open fn later[A: Type@<0>, tail: List[A], x: A](
    y: A, h: Member[A, tail, x]
) -> Member[A, List[A].Item { value: y, rest: tail }, x] {
    Member[A, List[A].Item { value: y, rest: tail }, x] {
        before: List[A].Item { value: y, rest: h.before },
        after: h.after,
        split: Id.map(xs => List[A].Item { value: y, rest: xs }, h.split)
    }
}

## Deletes the occurrence specified by a membership witness, leaving equal entries elsewhere intact.
pub open fn erase[A: Type@<0>, xs: List[A], x: A](h: Member[A, xs, x]) -> List[A] {
    List.append(h.before, h.after)
}

## Deleting a witnessed occurrence shortens the list by exactly one.
pub fn size_erase[A: Type@<0>, xs: List[A], x: A](h: Member[A, xs, x]) -> (size(xs) ~= next(size(erase(h)))) {
    let tail = List[A].Item { value: x, rest: h.after };
    Id.map(ys => size(ys), h.split) >>
        List.induct[A](ys => size(List.append(ys, tail)) ~= next(size(List.append(ys, h.after))),
            refl(next(size(h.after))), (_, _, ih) => Id.map(next, ih), h.before)
}

## An empty list contains no occurrence, regardless of whether its element type has decidable equality.
pub fn not_mem_empty[A: Type@<0>, x: A](h: Member[A, List[A].Empty {}, x]) -> Empty {
    contradict(Id.map(n => one <= n, size_erase(h)))
}

fn test_either() -> Bool {
    let xs = either(unit, unit);
    let side = concat[Unit, Unit, Bool](_ => false, _ => true);
    if count(xs.rows, side) == one { size(either(empty, bits).rows) == next(one) } else { false }
}

fn test_erase_occurrence() -> Bool {
    let h = later(true, later(false, here(true, [false])));
    let code = List.fold_right[Bool, Nat]((b, n) => if b { next(n + n) } else { n + n }, zero, erase(h));
    if size(erase(h)) == next(next(one)) { code == one } else { false }
}

fn test_product_sizes() -> Bool {
    if size(product(unit, bits).rows) == next(one) {
        size(product(empty, bits).rows) == zero
    } else { false }
}

fn test_count_product() -> Bool {
    let rows = product(bits, bits).rows;
    let lit = (p: Pair[Bool, Bool]) => if p.fst { true } else { p.snd };
    if count(rows, lit) == next(next(one)) {
        sum(rows, p => indicator(lit(p))) == count(rows, lit)
    } else { false }
}

fn test_image_preserves_multiplicity() -> Bool {
    let xs = image(bits.rows, _ => one);
    sum(xs, n => n) == next(one)
}

fn test_compose_inverse() -> Bool {
    let e = swap[Bool, Unit]();
    let round = compose(inverse(e), e);
    let x = pair(true, ());
    if e.pack(x).snd { round.open(x).fst } else { false }
}

fn test_pull_swaps_labels() -> Bool {
    let flip = (b: Bool) => if b { false } else { true };
    let twice = (b: Bool) => Bool.induct(x => flip(flip(x)) ~= x, refl(false), refl(true), b);
    let swap = Iso[Bool, Bool] { pack: flip, open: flip, restore: twice, total: twice };
    match pull(swap, bits).rows {
        List.Item { value: Bool.True {}, rest: List.Item { value: Bool.False {}, rest: List.Empty {} } } => true,
        _ => false
    }
}
